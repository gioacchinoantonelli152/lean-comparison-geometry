module

public import IntermediateCurvature.Splitting.FlowGram

/-!
# Directional potentials and their flows (QS assembly)

For `ũ : Fin k → M → ℝ` (the cut-off
splitting map) and a direction `w ∈ ℝᵏ`, the potential is `qsPot ũ w = Σₐ (wₐ/|w|) ũᵃ` and
`qsFlow ũ w` its gradient flow; `T_w = qsFlow ũ w |w|` moves by `w` in the `u`-coordinates.

* Hilbert–Schmidt triangle inequality: `sqrt_hsNormSq_sum_le`;
* linearity of the Hessian and Laplacian: `rhess_sum_const_mul`, `rlap_sum_const_mul`;
  `hessNormE_sum_le`: `|Hess (Σ cₐ fₐ)| ≤ Σ |cₐ| |Hess fₐ|`;
* `qsCoef`, `qsPot`, `qsVec`, `mul_qsPot_sub` (`|w| (w(y) - w(x)) = ⟪w, u(y) - u(x)⟫`);
* `qsFlow`, `isGradFlow_qsFlow`; `norm_rgrad_qsPot_le`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### The Hilbert–Schmidt triangle inequality -/

section HS

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem sqrt_hsNormSq_add_le (A B : V →L[ℝ] V) :
    √(hsNormSq (A + B)) ≤ √(hsNormSq A) + √(hsNormSq B) := by
  set b := stdOrthonormalBasis ℝ V
  have hA := hsNormSq_eq_sum A b
  have hB := hsNormSq_eq_sum B b
  have hAB := hsNormSq_eq_sum (A + B) b
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖A (b i)‖) (fun i ↦ ‖B (b i)‖)
  rw [← hA, ← hB] at hcs
  have hpt : ∀ i, ‖(A + B) (b i)‖ ^ 2 ≤
      ‖A (b i)‖ ^ 2 + 2 * (‖A (b i)‖ * ‖B (b i)‖) + ‖B (b i)‖ ^ 2 := fun i ↦ by
    rw [add_apply]
    have := norm_add_le (A (b i)) (B (b i))
    nlinarith [norm_nonneg (A (b i) + B (b i))]
  have h1 : hsNormSq (A + B) ≤ (√(hsNormSq A) + √(hsNormSq B)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (hsNormSq_nonneg A), Real.sq_sqrt (hsNormSq_nonneg B), hAB]
    calc ∑ i, ‖(A + B) (b i)‖ ^ 2
        ≤ ∑ i, (‖A (b i)‖ ^ 2 + 2 * (‖A (b i)‖ * ‖B (b i)‖) + ‖B (b i)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = hsNormSq A + 2 * ∑ i, ‖A (b i)‖ * ‖B (b i)‖ + hsNormSq B := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hA, hB]
      _ ≤ _ := by nlinarith
  calc √(hsNormSq (A + B)) ≤ √((√(hsNormSq A) + √(hsNormSq B)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_sq (by positivity)

theorem sqrt_hsNormSq_smul (c : ℝ) (A : V →L[ℝ] V) :
    √(hsNormSq (c • A)) = |c| * √(hsNormSq A) := by
  set b := stdOrthonormalBasis ℝ V
  have h : hsNormSq (c • A) = c ^ 2 * hsNormSq A := by
    rw [hsNormSq_eq_sum _ b, hsNormSq_eq_sum A b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem sqrt_hsNormSq_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (A : ι → V →L[ℝ] V) :
    √(hsNormSq (∑ i ∈ s, c i • A i)) ≤ ∑ i ∈ s, |c i| * √(hsNormSq (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [hsNormSq_eq_sum _ (stdOrthonormalBasis ℝ V)]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (sqrt_hsNormSq_add_le _ _).trans ?_
    rw [sqrt_hsNormSq_smul]
    linarith

end HS

/-! ### Linear combinations on a manifold -/

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M

/-- **Linearity of the Hessian** for smooth functions. -/
theorem rhess_sum_const_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) {f : ι → M → ℝ}
    (hf : ∀ i, CMDiff ∞ (f i)) (y : M) :
    rhess (𝔼 n) (fun z ↦ ∑ i ∈ s, c i * f i z) y = ∑ i ∈ s, c i • rhess (𝔼 n) (f i) y := by
  have hg : rgrad (E := 𝔼 n) (fun z ↦ ∑ i ∈ s, c i * f i z) =
      ∑ i ∈ s, (fun _ : M ↦ c i) • rgrad (E := 𝔼 n) (f i) := by
    funext z
    rw [(rgrad_sum_const_mul (n := n) s c fun i _ ↦ ((hf i) z).mdifferentiableAt (by simp)).1,
      Finset.sum_apply]
    rfl
  have hZ : ∀ i ∈ s, CMDiffAt 1 (T% ((fun _ : M ↦ c i) • rgrad (E := 𝔼 n) (f i))) y :=
    fun i _ ↦ contMDiffAt_const.smul_section ((contMDiff_rgrad_nat (hf i) 1) y)
  unfold rhess
  rw [hg, cov_sum_apply s hZ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext v
  rw [cov_smul_apply (((contMDiff_rgrad_nat (hf i) 1) y).mdifferentiableAt one_ne_zero)
    mdifferentiableAt_const, mvfderiv_const]
  simp

/-- **Linearity of the Laplacian** for smooth functions. -/
theorem rlap_sum_const_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) {f : ι → M → ℝ}
    (hf : ∀ i, CMDiff ∞ (f i)) (y : M) :
    rlap (𝔼 n) (fun z ↦ ∑ i ∈ s, c i * f i z) y = ∑ i ∈ s, c i * rlap (𝔼 n) (f i) y := by
  rw [rlap_eq_trace_rhess, rhess_sum_const_mul s c hf]
  simp only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul, map_sum, map_smul,
    smul_eq_mul, rlap_eq_trace_rhess]

/-- `|Hess (Σ cᵢ fᵢ)| ≤ Σ |cᵢ| |Hess fᵢ|`. -/
theorem hessNormE_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) {f : ι → M → ℝ}
    (hf : ∀ i, CMDiff ∞ (f i)) (y : M) :
    hessNormE (𝔼 n) (fun z ↦ ∑ i ∈ s, c i * f i z) y ≤
      ∑ i ∈ s, ENNReal.ofReal |c i| * hessNormE (𝔼 n) (f i) y := by
  rw [hessNormE, rhess_sum_const_mul s c hf]
  refine (ENNReal.ofReal_le_ofReal (sqrt_hsNormSq_sum_le s c _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

/-! ### Directional potentials -/

variable {k : ℕ}

/-- The unit direction `w / |w|` (zero for `w = 0`). -/
def qsCoef (w : 𝔼 k) (a : Fin k) : ℝ := w a / ‖w‖

/-- The vector `u(y) ∈ ℝᵏ`. -/
def qsVec (u : Fin k → M → ℝ) (y : M) : 𝔼 k := WithLp.toLp 2 (fun a ↦ u a y)

/-- The directional potential `Σₐ (wₐ / |w|) ũᵃ`. -/
def qsPot (u : Fin k → M → ℝ) (w : 𝔼 k) : M → ℝ := fun y ↦ ∑ a, qsCoef w a * u a y

theorem abs_qsCoef_le_one (w : 𝔼 k) (a : Fin k) : |qsCoef w a| ≤ 1 := by
  rw [qsCoef, abs_div, abs_norm]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [div_le_one (norm_pos_iff.2 hw), ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le w a

theorem sum_qsCoef_sq {w : 𝔼 k} (hw : w ≠ 0) : ∑ a, qsCoef w a ^ 2 = 1 := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  simp only [qsCoef, div_pow, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (pow_ne_zero 2 hn), EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

omit [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `|w| (w(y) - w(x)) = ⟪w, u(y) - u(x)⟫`. -/
theorem mul_qsPot_sub (u : Fin k → M → ℝ) (w : 𝔼 k) (x y : M) :
    ‖w‖ * (qsPot u w y - qsPot u w x) = ⟪w, qsVec u y - qsVec u x⟫ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  simp only [qsPot, qsCoef, qsVec, PiLp.inner_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  field_simp

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem contMDiff_qsPot {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a)) (w : 𝔼 k) :
    CMDiff ∞ (qsPot u w) :=
  contMDiff_finsetSum fun a _ ↦ contMDiff_const.mul (hu a)

theorem hasCompactSupport_qsPot {u : Fin k → M → ℝ} (hu : ∀ a, HasCompactSupport (u a))
    (w : 𝔼 k) : HasCompactSupport (qsPot u w) := by
  classical
  have key : ∀ s : Finset (Fin k), HasCompactSupport fun y ↦ ∑ a ∈ s, qsCoef w a * u a y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact HasCompactSupport.zero
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 : HasCompactSupport fun y ↦ qsCoef w a * u a y := (hu a).mul_left
      exact h1.add ih
  exact key Finset.univ

variable (n) in
open Classical in
/-- The gradient flow of the potential (any flow if none exists). -/
def qsFlow (u : Fin k → M → ℝ) (w : 𝔼 k) : ℝ → M → M :=
  if h : ∃ Φ, IsGradFlow (n := n) (qsPot u w) Φ then h.choose else fun _ y ↦ y

theorem isGradFlow_qsFlow {u : Fin k → M → ℝ} (hu : ∀ a, CMDiff ∞ (u a))
    (huc : ∀ a, HasCompactSupport (u a)) (w : 𝔼 k) :
    IsGradFlow (n := n) (qsPot u w) (qsFlow n u w) := by
  classical
  have h := exists_isGradFlow (n := n) (contMDiff_qsPot hu w) (hasCompactSupport_qsPot huc w)
  rw [qsFlow, dite_eq_left h]
  exact h.choose_spec

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The speed bound `|∇(Σ cₐ uᵃ)| ≤ Σₐ |∇uᵃ|`. -/
theorem norm_rgrad_qsPot_le {u : Fin k → M → ℝ} (w : 𝔼 k) {y : M}
    (hu : ∀ a, MDiffAt (u a) y) :
    ‖rgrad (E := 𝔼 n) (qsPot u w) y‖ ≤ ∑ a, ‖rgrad (E := 𝔼 n) (u a) y‖ := by
  show ‖rgrad (E := 𝔼 n) (fun y ↦ ∑ a, qsCoef w a * u a y) y‖ ≤ _
  rw [(rgrad_sum_const_mul (n := n) Finset.univ (qsCoef w) fun a _ ↦ hu a).1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_qsCoef_le_one w a)

end IntermediateCurvature
