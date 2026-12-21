module

public import IntermediateCurvature.Splitting.QSPotential
public import IntermediateCurvature.Splitting.CosLawAvg
public import IntermediateCurvature.Geometry.Nets
public import IntermediateCurvature.Analysis.Cutoff

/-!
# The cut-off splitting map and its directional flows (QS assembly)

`QSSetup μ q u ũ K ρ₁` records that `ũ` is a
smooth compactly supported map agreeing with the harmonic map `u` near every point of
`B_{ρ₁}(q)`, with `|∇uᵃ| ≤ K` there. Consequences on `B_{ρ₁}(q)` for the potentials
`qsPot ũ w`:

* harmonicity (`rlap_qsPot`), speed `≤ k K` (`norm_rgrad_qsPot_le_of_mem`), the Hessian bound
  (`hessNormE_qsPot_le`) and the gradient bound (`abs_norm_rgrad_qsPot_sq_sub_one_le`);
* flows of `B_ρ(q)` for times `≤ T` stay in `B_{ρ + kKT}(q)` (`QSSetup.mapsTo_flow`);
* the splitting defect `splitDefect1 u t` and the comparison of the integrands with it
  (`QSSetup.lintegral_hessNormE_le`, `…_gradDefect_le`, `…_gramColDefect_le`);
* `exists_qsSetup`: the cut-off exists (`exists_smooth_cutoff`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {k : ℕ}

/-- The splitting defect `Σₐ Σᵦ |Gₐᵦ - δₐᵦ| + t Σₐ |Hess uᵃ|` (plan §4.4 Q6). -/
def splitDefect1 (u : Fin k → M → ℝ) (t : ℝ) (y : M) : ℝ :=
  ∑ a, ∑ b, |gramField (E := 𝔼 n) u y a b - if a = b then 1 else 0| +
    t * ∑ a, √(hsNormSq (rhess (𝔼 n) (u a) y))

/-- The cut-off data of the QS assembly. -/
structure QSSetup (q : M) (u ũ : Fin k → M → ℝ) (K ρ₁ : ℝ) : Prop where
  smooth : ∀ a, CMDiff ∞ (ũ a)
  supp : ∀ a, HasCompactSupport (ũ a)
  eq : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal ρ₁), ũ a =ᶠ[𝓝 y] u a
  harm : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal ρ₁), rlap (𝔼 n) (u a) y = 0
  grad : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal ρ₁), ‖rgrad (E := 𝔼 n) (u a) y‖ ≤ K

namespace QSSetup

variable {q : M} {u ũ : Fin k → M → ℝ} {K ρ₁ : ℝ}

theorem rgrad_eq (h : QSSetup (n := n) q u ũ K ρ₁) (a : Fin k) {y : M}
    (hy : y ∈ eball q (ENNReal.ofReal ρ₁)) :
    rgrad (E := 𝔼 n) (ũ a) y = rgrad (E := 𝔼 n) (u a) y :=
  rgrad_congr (h.eq a y hy)

theorem gramField_eq (h : QSSetup (n := n) q u ũ K ρ₁) {y : M}
    (hy : y ∈ eball q (ENNReal.ofReal ρ₁)) :
    gramField (E := 𝔼 n) ũ y = gramField (E := 𝔼 n) u y := by
  ext a b
  rw [gramField_apply, gramField_apply, h.rgrad_eq a hy, h.rgrad_eq b hy]

theorem contMDiffAt_u (h : QSSetup (n := n) q u ũ K ρ₁) (a : Fin k) {y : M}
    (hy : y ∈ eball q (ENNReal.ofReal ρ₁)) : CMDiffAt ∞ (u a) y :=
  ((h.smooth a) y).congr_of_eventuallyEq (h.eq a y hy).symm

theorem rhess_eq [T2Space M] (h : QSSetup (n := n) q u ũ K ρ₁) (a : Fin k) {y : M}
    (hy : y ∈ eball q (ENNReal.ofReal ρ₁)) :
    rhess (𝔼 n) (ũ a) y = rhess (𝔼 n) (u a) y :=
  rhess_congr ((h.contMDiffAt_u a hy).of_le (by simp)) (h.eq a y hy)

/-- The potentials are harmonic on `B_{ρ₁}(q)`. -/
theorem rlap_qsPot [T2Space M] (h : QSSetup (n := n) q u ũ K ρ₁) (w : 𝔼 k) {y : M}
    (hy : y ∈ eball q (ENNReal.ofReal ρ₁)) : rlap (𝔼 n) (qsPot ũ w) y = 0 := by
  show rlap (𝔼 n) (fun z ↦ ∑ a, qsCoef w a * ũ a z) y = 0
  rw [rlap_sum_const_mul _ _ h.smooth]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← rlap_congr ((h.smooth a y).of_le (by simp)) (h.eq a y hy).symm, h.harm a y hy, mul_zero]

/-- Speed bound `|∇ qsPot| ≤ k K` on `B_{ρ₁}(q)`. -/
theorem norm_rgrad_qsPot_le_of_mem (h : QSSetup (n := n) q u ũ K ρ₁) (w : 𝔼 k) {y : M}
    (hy : y ∈ eball q (ENNReal.ofReal ρ₁)) :
    ‖rgrad (E := 𝔼 n) (qsPot ũ w) y‖ ≤ k * K := by
  refine (norm_rgrad_qsPot_le (n := n) w fun a ↦ ((h.smooth a) y).mdifferentiableAt
    (by simp)).trans ?_
  calc ∑ a, ‖rgrad (E := 𝔼 n) (ũ a) y‖ ≤ ∑ _a : Fin k, K :=
        Finset.sum_le_sum fun a _ ↦ (h.rgrad_eq a hy).symm ▸ h.grad a y hy
    _ = k * K := by simp

/-- The Hessian bound `|Hess qsPot| ≤ Σₐ |Hess uᵃ|` on `B_{ρ₁}(q)`. -/
theorem hessNormE_qsPot_le [T2Space M] (h : QSSetup (n := n) q u ũ K ρ₁) (w : 𝔼 k) {y : M}
    (hy : y ∈ eball q (ENNReal.ofReal ρ₁)) :
    hessNormE (𝔼 n) (qsPot ũ w) y ≤ ENNReal.ofReal (∑ a, √(hsNormSq (rhess (𝔼 n) (u a) y))) := by
  refine (hessNormE_sum_le (n := n) Finset.univ (qsCoef w) h.smooth y).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ Real.sqrt_nonneg _]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [hessNormE, h.rhess_eq a hy]
  calc ENNReal.ofReal |qsCoef w a| * ENNReal.ofReal √(hsNormSq (rhess (𝔼 n) (u a) y))
      ≤ 1 * ENNReal.ofReal √(hsNormSq (rhess (𝔼 n) (u a) y)) := by
        gcongr
        exact ENNReal.ofReal_le_one.2 (abs_qsCoef_le_one w a)
    _ = _ := one_mul _

/-- `||∇ qsPot|² - 1| ≤ Σᵦ (column defect)` on `B_{ρ₁}(q)`, for `w ≠ 0`. -/
theorem abs_norm_rgrad_qsPot_sq_sub_one_le (h : QSSetup (n := n) q u ũ K ρ₁) {w : 𝔼 k}
    (hw : w ≠ 0) {y : M} (hy : y ∈ eball q (ENNReal.ofReal ρ₁)) :
    |‖rgrad (E := 𝔼 n) (qsPot ũ w) y‖ ^ 2 - 1| ≤
      ∑ b, gramColDefect (gramField (E := 𝔼 n) u y) b := by
  rw [← h.gramField_eq hy]
  exact abs_norm_rgrad_sq_sub_one_le h.smooth rfl (sum_qsCoef_sq hw) y

/-- **Escape bound**: flows of `B_ρ(q)` for `|s| ≤ T` stay in `B_{ρ + kKT}(q)`. -/
theorem mapsTo_flow [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] (h : QSSetup (n := n) q u ũ K ρ₁) (hK : 0 ≤ K) (w : 𝔼 k)
    {Φ : ℝ → M → M} (hΦ : IsGradFlow (n := n) (qsPot ũ w) Φ) {ρ T : ℝ}
    (hρT : ρ + k * K * T ≤ ρ₁) {s : ℝ} (hs : |s| ≤ T) :
    Φ s '' eball q (ENNReal.ofReal ρ) ⊆ eball q (ENNReal.ofReal (ρ + k * K * T)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact hΦ.mem_eball_of_speed (by positivity) hρT
    (fun y hy ↦ h.norm_rgrad_qsPot_le_of_mem w hy) hx hs

/-- **Speed bound along a flow**: `d(Φ_T x, x) ≤ kKT` while the flow line stays in `B_{ρ₁}(q)`. -/
theorem edist_flow_le [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] (h : QSSetup (n := n) q u ũ K ρ₁) (hK : 0 ≤ K) (w : 𝔼 k)
    {Φ : ℝ → M → M} (hΦ : IsGradFlow (n := n) (qsPot ũ w) Φ) {ρ T : ℝ} (hT : 0 ≤ T)
    (hρT : ρ + k * K * T ≤ ρ₁) {x : M} (hx : x ∈ eball q (ENNReal.ofReal ρ)) :
    edist (Φ T x) x ≤ ENNReal.ofReal (k * K * T) := by
  refine hΦ.edist_le_of_mapsTo (U := eball q (ENNReal.ofReal ρ₁))
    (fun y hy ↦ h.norm_rgrad_qsPot_le_of_mem w hy) hT fun s hs ↦ ?_
  refine eball_subset_eball (ENNReal.ofReal_le_ofReal hρT)
    (h.mapsTo_flow hK w hΦ hρT (abs_le.2 ⟨by linarith [hs.1], hs.2⟩) ⟨x, hx, rfl⟩)

/-! ### Comparison with the splitting defect -/

variable [MeasurableSpace M] {μ : Measure M}

omit [MeasurableSpace M] in
theorem sum_gramColDefect_le_splitDefect1 (u : Fin k → M → ℝ) {t : ℝ} (ht : 0 ≤ t) (y : M) :
    ∑ b, gramColDefect (gramField (E := 𝔼 n) u y) b ≤ splitDefect1 (n := n) u t y := by
  unfold splitDefect1 gramColDefect
  rw [Finset.sum_comm]
  have : 0 ≤ t * ∑ a, √(hsNormSq (rhess (𝔼 n) (u a) y)) :=
    mul_nonneg ht (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  linarith

omit [MeasurableSpace M] in
theorem gramColDefect_le_splitDefect1 (u : Fin k → M → ℝ) {t : ℝ} (ht : 0 ≤ t) (y : M)
    (b : Fin k) : gramColDefect (gramField (E := 𝔼 n) u y) b ≤ splitDefect1 (n := n) u t y :=
  (Finset.single_le_sum (fun b _ ↦ gramColDefect_nonneg _ b) (Finset.mem_univ b)).trans
    (sum_gramColDefect_le_splitDefect1 u ht y)

omit [MeasurableSpace M] in
theorem sum_sqrt_hs_le_splitDefect1 (u : Fin k → M → ℝ) {t : ℝ} (ht : 0 < t) (y : M) :
    ∑ a, √(hsNormSq (rhess (𝔼 n) (u a) y)) ≤ t⁻¹ * splitDefect1 (n := n) u t y := by
  rw [splitDefect1, mul_add, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  have : 0 ≤ t⁻¹ * ∑ a, ∑ b, |gramField (E := 𝔼 n) u y a b - if a = b then 1 else 0| :=
    mul_nonneg (inv_nonneg.2 ht.le)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  linarith

theorem lintegral_hessNormE_le [T2Space M] (h : QSSetup (n := n) q u ũ K ρ₁) (w : 𝔼 k)
    {t : ℝ} (ht : 0 < t) {B : Set M} (hB : MeasurableSet B)
    (hBρ : B ⊆ eball q (ENNReal.ofReal ρ₁)) :
    ∫⁻ z in B, hessNormE (𝔼 n) (qsPot ũ w) z ∂μ ≤
      ENNReal.ofReal t⁻¹ * ∫⁻ z in B, ENNReal.ofReal (splitDefect1 (n := n) u t z) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hB fun z hz ↦ (h.hessNormE_qsPot_le w (hBρ hz)).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
  exact ENNReal.ofReal_le_ofReal (sum_sqrt_hs_le_splitDefect1 u ht z)

theorem lintegral_gradDefect_le (h : QSSetup (n := n) q u ũ K ρ₁) {w : 𝔼 k} (hw : w ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) {B : Set M} (hB : MeasurableSet B)
    (hBρ : B ⊆ eball q (ENNReal.ofReal ρ₁)) :
    ∫⁻ z in B, ENNReal.ofReal |‖rgrad (E := 𝔼 n) (qsPot ũ w) z‖ ^ 2 - 1| ∂μ ≤
      ∫⁻ z in B, ENNReal.ofReal (splitDefect1 (n := n) u t z) ∂μ :=
  setLIntegral_mono' hB fun z hz ↦ ENNReal.ofReal_le_ofReal
    ((h.abs_norm_rgrad_qsPot_sq_sub_one_le hw (hBρ hz)).trans
      (sum_gramColDefect_le_splitDefect1 u ht z))

theorem lintegral_gramColDefect_le (h : QSSetup (n := n) q u ũ K ρ₁) (b : Fin k)
    {t : ℝ} (ht : 0 ≤ t) {B : Set M} (hB : MeasurableSet B)
    (hBρ : B ⊆ eball q (ENNReal.ofReal ρ₁)) :
    ∫⁻ z in B, ENNReal.ofReal (gramColDefect (gramField (E := 𝔼 n) ũ z) b) ∂μ ≤
      ∫⁻ z in B, ENNReal.ofReal (splitDefect1 (n := n) u t z) ∂μ :=
  setLIntegral_mono' hB fun z hz ↦ by
    rw [h.gramField_eq (hBρ hz)]
    exact ENNReal.ofReal_le_ofReal (gramColDefect_le_splitDefect1 u ht z b)

end QSSetup

/-! ### Existence of the cut-off -/

/-- **The cut-off splitting map**: `ũᵃ = χ uᵃ` with `χ = 1` on `B̄_{ρ₁}(q)`, supported in
`B_{2ρ₁}(q)`. -/
theorem exists_qsSetup [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
    {q : M} {u : Fin k → M → ℝ} {K ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hu : ∀ a, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u a) (eball q (ENNReal.ofReal (2 * ρ₁))))
    (harm : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal ρ₁), rlap (𝔼 n) (u a) y = 0)
    (hgrad : ∀ a, ∀ y ∈ eball q (ENNReal.ofReal ρ₁), ‖rgrad (E := 𝔼 n) (u a) y‖ ≤ K) :
    ∃ ũ : Fin k → M → ℝ, QSSetup (n := n) q u ũ K ρ₁ := by
  obtain ⟨χ, hχ, -, hχ1, hχs, hχc, -⟩ := exists_smooth_cutoff (E := 𝔼 n) q hρ₁
  refine ⟨fun a y ↦ χ y * u a y, ⟨fun a ↦ ?_, fun a ↦ hχc.mul_right, fun a y hy ↦ ?_, harm,
    hgrad⟩⟩
  · refine contMDiff_of_tsupport fun y hy ↦ ?_
    have hy' : y ∈ eball q (ENNReal.ofReal (2 * ρ₁)) :=
      hχs (tsupport_mul_subset_left hy)
    exact (hχ y).mul ((hu a).contMDiffAt (isOpen_eball.mem_nhds hy'))
  · filter_upwards [isOpen_eball.mem_nhds hy] with z hz
    rw [hχ1 z (eball_subset_closedEBall hz), one_mul]

end IntermediateCurvature
