module

public import RicciGeometry.BV.LipschitzIBP

/-!
# Auxiliary lemmas for `|Df|(A) ≥ ∫_A |∇f|`

* `inner_div_sqrt_lower`: the elementary pointwise inequality
  `⟪a, b⟫ / √(⟪b, b⟫ + ε²) ≥ ‖a‖ - ε - 2‖a - b‖` (and `≥ -‖a - b‖`);
* `contMDiff_normalising_factor`: the factor `-θ (⟪∇β, ∇β⟫ + ε²)^{-1/2}` is `C¹` for smooth `β`, `θ`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Elementary pointwise inequality behind the normalised-gradient test field. -/
theorem inner_div_sqrt_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {ε : ℝ} (hε : 0 < ε) :
    ‖a‖ - ε - 2 * ‖a - b‖ ≤ ⟪a, b⟫ / √(⟪b, b⟫ + ε ^ 2) ∧
      -‖a - b‖ ≤ ⟪a, b⟫ / √(⟪b, b⟫ + ε ^ 2) := by
  rw [real_inner_self_eq_norm_sq]
  have hb0 := norm_nonneg b
  have hd0 := norm_nonneg (a - b)
  set s := √(‖b‖ ^ 2 + ε ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs1 : ‖b‖ ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs2 : s ≤ ‖b‖ + ε := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hkey : ‖b‖ ^ 2 - ‖a - b‖ * ‖b‖ ≤ ⟪a, b⟫ := by
    have h1 : ⟪a, b⟫ = ⟪a - b, b⟫ + ⟪b, b⟫ := by rw [← inner_add_left]; simp
    have h2 := abs_real_inner_le_norm (a - b) b
    rw [h1, real_inner_self_eq_norm_sq]
    linarith [neg_abs_le ⟪a - b, b⟫]
  have hna : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    calc ‖a‖ = ‖b + (a - b)‖ := by simp
      _ ≤ _ := norm_add_le _ _
  constructor
  · rw [le_div_iff₀ hs0]
    have h3 : (‖b‖ - ε) * s ≤ ‖b‖ ^ 2 := by
      rcases le_or_gt (‖b‖ - ε) 0 with h | h
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg h hs0.le]
      · nlinarith [mul_le_mul_of_nonneg_left hs2 h.le]
    have h4 : ‖a - b‖ * ‖b‖ ≤ ‖a - b‖ * s := mul_le_mul_of_nonneg_left hs1 hd0
    nlinarith [mul_le_mul_of_nonneg_right
      (show ‖a‖ - ε - 2 * ‖a - b‖ ≤ ‖b‖ - ε - ‖a - b‖ by linarith) hs0.le]
  · rw [le_div_iff₀ hs0]
    nlinarith [mul_le_mul_of_nonneg_left hs1 hd0, sq_nonneg ‖b‖]

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The normalising factor `-θ (⟪∇β, ∇β⟫ + ε²)^{-1/2}` is `C¹`. -/
theorem contMDiff_normalising_factor {β θ : M → ℝ} (hβ : CMDiff ∞ β) (hθ : CMDiff ∞ θ) {ε : ℝ}
    (hε : 0 < ε) :
    CMDiff 1 (fun z ↦ -(θ z / √(⟪rgrad (E := 𝔼 n) β z, rgrad (E := 𝔼 n) β z⟫ + ε ^ 2))) := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgr : CMDiff 1 (T% (rgrad (E := 𝔼 n) β)) := by simpa using contMDiff_rgrad_nat hβ 1
  have hin := ContMDiff.inner_bundle hgr hgr
  intro z
  have hpos : 0 < ⟪rgrad (E := 𝔼 n) β z, rgrad (E := 𝔼 n) β z⟫ + ε ^ 2 := by
    have := real_inner_self_nonneg (x := rgrad (E := 𝔼 n) β z)
    positivity
  have hq : ContDiffAt ℝ 1 (fun t : ℝ ↦ (√(t + ε ^ 2))⁻¹)
      (⟪rgrad (E := 𝔼 n) β z, rgrad (E := 𝔼 n) β z⟫) := by
    refine ContDiffAt.inv (ContDiffAt.sqrt (contDiffAt_id.add contDiffAt_const) hpos.ne') ?_
    simpa using (Real.sqrt_pos.2 hpos).ne'
  have h1 : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 1
      (fun z ↦ (√(⟪rgrad (E := 𝔼 n) β z, rgrad (E := 𝔼 n) β z⟫ + ε ^ 2))⁻¹) z :=
    ContMDiffAt.comp z (g := fun t : ℝ ↦ (√(t + ε ^ 2))⁻¹) hq.contMDiffAt (hin z)
  have h2 := ((hθ z).of_le (by simp)).mul h1
  refine (h2.neg).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv]

end RicciGeometry
