module

public import IntermediateCurvature.Analysis.Liouville
public import IntermediateCurvature.Analysis.HessGeodesic
public import IntermediateCurvature.Analysis.LaplacianComparisonDist2
public import IntermediateCurvature.Analysis.Prop31Fields

/-!
# The splitting map along gradient flows of linear combinations

Let `u : Fin k → M → ℝ` be smooth,
`c : Fin k → ℝ` with `|c a| ≤ 1`, `w = Σₐ cₐ uᵃ`, `Φ` the gradient flow of `w`, and
`G = (⟪∇uᵃ, ∇uᵇ⟫)` the Gram field (`gramField`).

* `rgrad_sum_const_mul`: `∇(Σ cᵢ fᵢ) = Σ cᵢ ∇fᵢ`;
* `IsGradFlow.ofReal_abs_flowGram_le`: along the flow,
  `|uᵇ(Φ_s y) - uᵇ(y) - s cᵦ| ≤ ∫_0^s Σₐ |Gₐᵦ - δₐᵦ|(Φ_τ y) dτ`;
* `IsGradFlow.lintegral_flowGram_le`: the averaged form (Liouville): if `Δw = 0` on an open `U`
  and `Φ_τ S₂ ⊆ B ⊆ U` for `τ ∈ [0, s]`, then
  `∫_{S₂} |uᵇ(Φ_s y) - uᵇ(y) - s cᵦ| ≤ s ∫_B Σₐ |Gₐᵦ - δₐᵦ|`;
* `abs_norm_rgrad_sq_sub_one_le`: `|‖∇w‖² - 1| ≤ Σₐ Σᵦ |Gₐᵦ - δₐᵦ|` when `Σ cₐ² = 1`.

The functions `uᵃ` are assumed globally smooth and
`w = Σ cₐ uᵃ` globally. They can be applied to `χ uᵃ` (`χ` the cutoff), whose Gram field agrees
with that of `u` where `χ ≡ 1`; then `χ (c · u) = Σ cₐ (χ uᵃ)` exactly.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The column defect `Σₐ |Gₐᵦ - δₐᵦ|` of a Gram matrix. -/
def gramColDefect {k : ℕ} (G : Mat k) (b : Fin k) : ℝ :=
  ∑ a, |G a b - if a = b then 1 else 0|

lemma gramColDefect_nonneg {k : ℕ} (G : Mat k) (b : Fin k) : 0 ≤ gramColDefect G b :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Gradient of a finite linear combination at a point where every summand is differentiable. -/
theorem rgrad_sum_const_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) {f : ι → M → ℝ} {y : M}
    (hf : ∀ i ∈ s, MDiffAt (f i) y) :
    rgrad (E := 𝔼 n) (fun z ↦ ∑ i ∈ s, c i * f i z) y = ∑ i ∈ s, c i • rgrad (E := 𝔼 n) (f i) y ∧
      MDiffAt (fun z ↦ ∑ i ∈ s, c i * f i z) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨?_, mdifferentiableAt_const⟩
    rw [rgrad, mvfderiv_const, map_zero]
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa : MDiffAt (fun z ↦ c a * f a z) y :=
      mdifferentiableAt_const.mul (hf a (Finset.mem_insert_self a s))
    have e : (fun z ↦ ∑ i ∈ insert a s, c i * f i z) =
        (fun z ↦ c a * f a z) + fun z ↦ ∑ i ∈ s, c i * f i z := by
      funext z; simp [Finset.sum_insert ha]
    rw [e, PDE.rgrad_add hfa h2, h1, rgrad_const_mul, Finset.sum_insert ha]
    exact ⟨rfl, hfa.add h2⟩

variable {k : ℕ} {u : Fin k → M → ℝ} {c : Fin k → ℝ} {w : M → ℝ} {Φ : ℝ → M → M}

set_option linter.unusedSectionVars false in
/-- `⟪∇uᵇ, ∇w⟫ - cᵦ = Σₐ cₐ (Gₐᵦ - δₐᵦ)` for `w = Σ cₐ uᵃ`. -/
theorem inner_rgrad_sub_eq (hu : ∀ a, CMDiff ∞ (u a)) (hw : w = fun y ↦ ∑ a, c a * u a y)
    (b : Fin k) (z : M) :
    ⟪rgrad (E := 𝔼 n) (u b) z, rgrad (E := 𝔼 n) w z⟫ - c b =
      ∑ a, c a * (gramField (E := 𝔼 n) u z a b - if a = b then 1 else 0) := by
  have hg := (rgrad_sum_const_mul (n := n) Finset.univ c (f := u) (y := z)
    fun a _ ↦ (hu a z).mdifferentiableAt (by simp)).1
  rw [hw, hg, inner_sum]
  simp only [inner_smul_right, gramField_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [real_inner_comm]

/-- `|⟪∇uᵇ, ∇w⟫ - cᵦ| ≤ Σₐ |Gₐᵦ - δₐᵦ|` when `|cₐ| ≤ 1`. -/
theorem abs_inner_rgrad_sub_le (hu : ∀ a, CMDiff ∞ (u a)) (hw : w = fun y ↦ ∑ a, c a * u a y)
    (hc : ∀ a, |c a| ≤ 1) (b : Fin k) (z : M) :
    |⟪rgrad (E := 𝔼 n) (u b) z, rgrad (E := 𝔼 n) w z⟫ - c b| ≤
      gramColDefect (gramField (E := 𝔼 n) u z) b := by
  rw [inner_rgrad_sub_eq hu hw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc a)

/-- **The splitting map along the flow** (Q3, pointwise):
`|uᵇ(Φ_s y) - uᵇ(y) - s cᵦ| ≤ ∫_0^s Σₐ |Gₐᵦ - δₐᵦ|(Φ_τ y) dτ`. -/
theorem IsGradFlow.ofReal_abs_flowGram_le (hΦ : IsGradFlow (n := n) w Φ)
    (hu : ∀ a, CMDiff ∞ (u a)) (hw : w = fun y ↦ ∑ a, c a * u a y) (hc : ∀ a, |c a| ≤ 1)
    (b : Fin k) (y : M) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal |u b (Φ s y) - u b y - s * c b| ≤
      ∫⁻ τ in Icc 0 s, ENNReal.ofReal (gramColDefect (gramField (E := 𝔼 n) u (Φ τ y)) b) := by
  have hd : ∀ τ, HasDerivAt (fun r ↦ u b (Φ r y) - r * c b)
      (⟪rgrad (E := 𝔼 n) (u b) (Φ τ y), rgrad (E := 𝔼 n) w (Φ τ y)⟫ - c b) τ := fun τ ↦ by
    have h := hΦ.hasDerivAt_comp (f := u b) (t := τ) (x := y) ((hu b _).mdifferentiableAt (by simp))
    exact h.sub ((hasDerivAt_id' τ).mul_const (c b) |>.congr_deriv (one_mul _))
  have hc' : ContinuousOn (fun r ↦ u b (Φ r y) - r * c b) (Icc 0 s) := fun τ _ ↦
    (hd τ).continuousAt.continuousWithinAt
  have hB := fun τ ↦ abs_inner_rgrad_sub_le hu hw hc b (Φ τ y)
  have h1 := ofReal_sub_le_lintegral hs hc' (fun τ _ ↦ hd τ)
    (g := fun τ ↦ ENNReal.ofReal (gramColDefect (gramField (E := 𝔼 n) u (Φ τ y)) b))
    fun τ _ ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB τ))
  have h2 := ofReal_sub_le_lintegral (f := fun r ↦ -(u b (Φ r y) - r * c b)) hs hc'.neg
    (fun τ _ ↦ (hd τ).neg)
    (g := fun τ ↦ ENNReal.ofReal (gramColDefect (gramField (E := 𝔼 n) u (Φ τ y)) b))
    fun τ _ ↦ ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hB τ))
  rw [hΦ.zero] at h1 h2
  refine ofReal_abs_le_of_le ?_ ?_
  · refine le_trans (le_of_eq ?_) h1; congr 1; ring
  · refine le_trans (le_of_eq ?_) h2; congr 1; ring

/-- **`|‖∇w‖² - 1| ≤ Σₐ Σᵦ |Gₐᵦ - δₐᵦ|`** for `w = Σ cₐ uᵃ` with `Σ cₐ² = 1`. -/
theorem abs_norm_rgrad_sq_sub_one_le (hu : ∀ a, CMDiff ∞ (u a))
    (hw : w = fun y ↦ ∑ a, c a * u a y) (hc : ∑ a, c a ^ 2 = 1) (z : M) :
    |‖rgrad (E := 𝔼 n) w z‖ ^ 2 - 1| ≤ ∑ b, gramColDefect (gramField (E := 𝔼 n) u z) b := by
  have hc1 : ∀ a, |c a| ≤ 1 := fun a ↦ by
    have : c a ^ 2 ≤ 1 := hc ▸ Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ a)
    exact (sq_le_one_iff_abs_le_one _).1 this
  have hg := (rgrad_sum_const_mul (n := n) Finset.univ c (f := u) (y := z)
    fun a _ ↦ (hu a z).mdifferentiableAt (by simp)).1
  have key : ‖rgrad (E := 𝔼 n) w z‖ ^ 2 - 1 =
      ∑ b, c b * (⟪rgrad (E := 𝔼 n) (u b) z, rgrad (E := 𝔼 n) w z⟫ - c b) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [show rgrad (E := 𝔼 n) w z = _ from (hw ▸ hg)]
    rw [sum_inner, ← hc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_smul_left, hw, hg]
    simp only [conj_trivial]
    ring
  rw [key]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc1 b)).trans
    (abs_inner_rgrad_sub_le hu hw hc1 b z)

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] {μ : Measure M}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- **The splitting map along the flow, averaged** (Q3): if `Δw = 0` on the open set `U` and
`Φ_τ S₂ ⊆ B ⊆ U` for `τ ∈ [0, s]`, then
`∫_{S₂} |uᵇ(Φ_s y) - uᵇ(y) - s cᵦ| ≤ s ∫_B Σₐ |Gₐᵦ - δₐᵦ|`. -/
theorem IsGradFlow.lintegral_flowGram_le [SecondCountableTopology M]
    (hμ : IsRiemannianVolume n M μ) (hΦ : IsGradFlow (n := n) w Φ)
    (hu : ∀ a, CMDiff ∞ (u a)) (hw : w = fun y ↦ ∑ a, c a * u a y) (hc : ∀ a, |c a| ≤ 1)
    {U : Set M} (hU : IsOpen U) (harm : ∀ y ∈ U, rlap (𝔼 n) w y = 0) (b : Fin k)
    {S₂ B : Set M} (hS₂ : MeasurableSet S₂) (hBU : B ⊆ U) {s : ℝ} (hs : 0 ≤ s)
    (hSB : ∀ τ ∈ Icc 0 s, Φ τ '' S₂ ⊆ B) :
    ∫⁻ y in S₂, ENNReal.ofReal |u b (Φ s y) - u b y - s * c b| ∂μ ≤
      ENNReal.ofReal s *
        ∫⁻ z in B, ENNReal.ofReal (gramColDefect (gramField (E := 𝔼 n) u z) b) ∂μ := by
  have hwsm : CMDiff ∞ w := by
    rw [hw]
    exact contMDiff_finsetSum fun a _ ↦ contMDiff_const.mul (hu a)
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set D : M → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (gramColDefect (gramField (E := 𝔼 n) u z) b)
  have hD : Continuous D := by
    refine ENNReal.continuous_ofReal.comp (continuous_finsetSum _ fun a _ ↦ ?_)
    refine continuous_abs.comp (Continuous.sub ?_ continuous_const)
    exact PDE.continuous_inner_rgrad (hu a) (hu b)
  have hF : Measurable fun p : M × ℝ ↦ D (Φ p.2 p.1) :=
    hD.measurable.comp (hΦ.continuous.comp continuous_swap).measurable
  calc ∫⁻ y in S₂, ENNReal.ofReal |u b (Φ s y) - u b y - s * c b| ∂μ
      ≤ ∫⁻ y in S₂, ∫⁻ τ in Icc 0 s, D (Φ τ y) ∂volume ∂μ :=
        lintegral_mono fun y ↦ hΦ.ofReal_abs_flowGram_le hu hw hc b y hs
    _ = ∫⁻ τ in Icc 0 s, ∫⁻ y in S₂, D (Φ τ y) ∂μ ∂volume :=
        lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ _ in Icc 0 s, ∫⁻ z in B, D z ∂μ ∂volume := by
        refine setLIntegral_mono' measurableSet_Icc fun τ hτ ↦ ?_
        rw [hΦ.lintegral_comp_eq hμ hwsm hU harm hS₂ (fun σ hσ ↦ ?_) hD.measurable]
        · exact lintegral_mono_set (hSB τ hτ)
        · rw [uIcc_of_le hτ.1] at hσ
          exact (hSB σ ⟨hσ.1, hσ.2.trans hτ.2⟩).trans hBU
    _ = ENNReal.ofReal s * ∫⁻ z in B, D z ∂μ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

end IntermediateCurvature
