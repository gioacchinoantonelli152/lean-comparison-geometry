module

public import RicciGeometry.Analysis.StrongMaxEuclidComparison

/-!
# Smooth barriers and the viscosity property in Euclidean space

* `euclid_comparison_smooth`: a smooth `h` with `euclidDivA A h ≥ 0` on `B` and `h ≤ v` on
  `frontier B` stays below the weak supersolution `v` on `B` (comparison applied to `h - v`).
* `euclid_viscosity`: if a smooth `h` touches the weak supersolution `v` from below at `q`, then
  `euclidDivA A h q ≤ 0` (transcription of `smp_viscosity` with the global quadratic `‖· - q‖²`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section EuclidVisc

variable {n : ℕ}

/-- Weak derivatives subtract. -/
theorem hasWeakLineDerivOn_sub_cmp {Ω : Set (𝔼 n)} {u₁ u₂ : (𝔼 n) → ℝ} {v : 𝔼 n}
    {g₁ g₂ : (𝔼 n) → ℝ} (h₁ : HasWeakLineDerivOn Ω u₁ v g₁) (h₂ : HasWeakLineDerivOn Ω u₂ v g₂) :
    HasWeakLineDerivOn Ω (fun x ↦ u₁ x - u₂ x) v (fun x ↦ g₁ x - g₂ x) := by
  refine ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, fun φ hφ ↦ ?_⟩
  have i1 := (hφ.fderiv_apply v).integrable_mul h₁.1
  have i2 := (hφ.fderiv_apply v).integrable_mul h₂.1
  have j1 := hφ.integrable_mul h₁.2.1
  have j2 := hφ.integrable_mul h₂.2.1
  simp only [sub_mul]
  rw [integral_sub i1 i2, integral_sub j1 j2, h₁.2.2 φ hφ, h₂.2.2 φ hφ]
  ring

/-- `euclidDivA` ignores additive constants. -/
theorem euclidDivA_add_const_cmp (A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)) (f : (𝔼 n) → ℝ) (c : ℝ)
    (ξ : 𝔼 n) : euclidDivA A (fun y ↦ f y + c) ξ = euclidDivA A f ξ := by
  have hg : gradient (fun y ↦ f y + c) = gradient f := by
    funext y
    simp only [gradient]
    rw [show (fun y ↦ f y + c) = fun y ↦ f y + c from rfl, fderiv_add_const]
  unfold euclidDivA
  rw [hg]

theorem memLp_restrict_of_continuous_cmp {E : Type*} [NormedAddCommGroup E] {g : (𝔼 n) → E}
    (hg : Continuous g) {K : Set (𝔼 n)}
    (hK : IsCompact K) : MemLp g 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' hK.measurableSet]
  exact Eventually.of_forall hC

theorem gradient_eq_zero_of_notMem_tsupport_cmp {ϑ : (𝔼 n) → ℝ} {y : 𝔼 n}
    (hy : y ∉ tsupport ϑ) : gradient ϑ y = 0 := by
  simp [gradient, fderiv_of_notMem_tsupport ℝ hy]

/-- **Smooth comparison against a weak supersolution.** -/
theorem euclid_comparison_smooth (hn : 1 ≤ n) {U : Set (𝔼 n)} (hU : IsOpen U)
    {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} (hA : ContDiffOn ℝ ∞ A U)
    (hApos : ∀ y ∈ U, ∀ ξ : 𝔼 n, ξ ≠ 0 → 0 < ⟪A y ξ, ξ⟫) {v : (𝔼 n) → ℝ} {G : (𝔼 n) → 𝔼 n}
    (hG : PDE.HasWeakGradOn U v G) (hv2 : MemLpLoc U 2 v) (hG2 : MemLpLoc U 2 G)
    (hvc : ContinuousOn v U)
    (hsuper : ∀ ϑ, IsTestFunctionOn U ϑ → (∀ y, 0 ≤ ϑ y) → 0 ≤ ∫ y, ⟪A y (G y), gradient ϑ y⟫)
    {B : Set (𝔼 n)} (hB : IsOpen B) (hBc : IsCompact (closure B)) (hBU : closure B ⊆ U)
    {h : (𝔼 n) → ℝ} (hh : ContDiff ℝ ∞ h) (hΔ : ∀ y ∈ B, 0 ≤ euclidDivA A h y)
    (hb : ∀ y ∈ frontier B, h y ≤ v y) : ∀ y ∈ B, h y ≤ v y := by
  have hBU' : B ⊆ U := subset_closure.trans hBU
  have hAc : ContinuousOn A U := hA.continuousOn
  have hgr : ∀ y e, ⟪gradient h y, e⟫ = fderiv ℝ h y e := fun y e ↦ by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  have hgc : Continuous (gradient h) := (contDiff_gradient hh).continuous
  have hF : PDE.HasWeakGradOn U (fun y ↦ h y - v y) (fun y ↦ gradient h y - G y) := by
    intro e
    have h1 := hasWeakLineDerivOn_sub_cmp (hasWeakLineDerivOn_of_contDiff (hh.of_le (by simp)) U e)
      (hG e)
    have e1 : (fun x ↦ ⟪gradient h x - G x, e⟫) = fun x ↦ fderiv ℝ h x e - ⟪G x, e⟫ := by
      funext x; rw [inner_sub_left, hgr]
    rw [e1]; exact h1
  have hf2 : MemLpLoc U 2 (fun y ↦ h y - v y) := fun K hKU hK ↦
    (memLp_restrict_of_continuous_cmp hh.continuous hK).sub (hv2 K hKU hK)
  have hF2 : MemLpLoc U 2 (fun y ↦ gradient h y - G y) := fun K hKU hK ↦
    (memLp_restrict_of_continuous_cmp hgc hK).sub (hG2 K hKU hK)
  have hfc : ContinuousOn (fun y ↦ h y - v y) U := hh.continuous.continuousOn.sub hvc
  refine fun y hy ↦ sub_nonpos.1 (euclid_weak_comparison hn hU hAc hApos hF hf2 hF2 hfc hB hBc hBU
    ?_ (fun y hy ↦ sub_nonpos.2 (hb y hy)) y hy)
  intro ϑ hϑ hϑ0
  have hϑU : IsTestFunctionOn U ϑ := hϑ.mono hBU'
  have hK : IsCompact (tsupport ϑ) := hϑ.hasCompactSupport
  have hKU : tsupport ϑ ⊆ U := hϑU.tsupport_subset
  have hgϑ : Continuous (gradient ϑ) := (contDiff_gradient hϑ.contDiff).continuous
  have hgϑ0 : ∀ y ∉ tsupport ϑ, gradient ϑ y = 0 := fun y hy ↦
    gradient_eq_zero_of_notMem_tsupport_cmp hy
  have i1 : Integrable (fun y ↦ ⟪A y (gradient h y), gradient ϑ y⟫) := by
    refine integrable_of_continuousOn_of_support_subset hK ?_ ?_
    · exact ((hAc.mono hKU).clm_apply hgc.continuousOn).inner hgϑ.continuousOn
    · intro y hy
      by_contra hyK
      exact hy (by simp [hgϑ0 y hyK])
  have i2 : Integrable (fun y ↦ ⟪A y (G y), gradient ϑ y⟫) :=
    integrable_inner_of_vanishing (memLpLoc_clm_apply hAc hG2 _ hKU hK)
      (memLp_of_vanishing_aux hK (memLp_restrict_of_continuous_cmp hgϑ hK) hgϑ0) hgϑ0
  have e2 : ∫ y, ⟪A y (gradient h y - G y), gradient ϑ y⟫ =
      (∫ y, ⟪A y (gradient h y), gradient ϑ y⟫) - ∫ y, ⟪A y (G y), gradient ϑ y⟫ := by
    rw [← integral_sub i1 i2]
    simp only [map_sub, inner_sub_left]
  have e3 := integral_inner_gradient_eq_neg_euclidDivA hU hA hh hϑU
  have e4 : 0 ≤ ∫ y, euclidDivA A h y * ϑ y := by
    refine integral_nonneg fun y ↦ ?_
    by_cases hyB : y ∈ B
    · exact mul_nonneg (hΔ y hyB) (hϑ0 y)
    · have : ϑ y = 0 := image_eq_zero_of_notMem_tsupport fun hy ↦ hyB (hϑ.tsupport_subset hy)
      simp [this]
  rw [e2, e3]
  linarith [hsuper ϑ hϑU hϑ0]

/-- **Viscosity property.** If a smooth `h` touches the weak supersolution `v` from below at `q`,
then `euclidDivA A h q ≤ 0`. -/
theorem euclid_viscosity (hn : 1 ≤ n) {U : Set (𝔼 n)} (hU : IsOpen U)
    {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} (hA : ContDiffOn ℝ ∞ A U)
    (hApos : ∀ y ∈ U, ∀ ξ : 𝔼 n, ξ ≠ 0 → 0 < ⟪A y ξ, ξ⟫) {v : (𝔼 n) → ℝ} {G : (𝔼 n) → 𝔼 n}
    (hG : PDE.HasWeakGradOn U v G) (hv2 : MemLpLoc U 2 v) (hG2 : MemLpLoc U 2 G)
    (hvc : ContinuousOn v U)
    (hsuper : ∀ ϑ, IsTestFunctionOn U ϑ → (∀ y, 0 ≤ ϑ y) → 0 ≤ ∫ y, ⟪A y (G y), gradient ϑ y⟫)
    {h : (𝔼 n) → ℝ} (hh : ContDiff ℝ ∞ h) {q : 𝔼 n} (hq : q ∈ U) (hhq : h q = v q)
    (hle : ∀ᶠ y in 𝓝 q, h y ≤ v y) : euclidDivA A h q ≤ 0 := by
  by_contra hlap
  push Not at hlap
  have hAd : ∀ y ∈ U, DifferentiableAt ℝ A y := fun y hy ↦
    (hA.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  set κ : ℝ := euclidDivA A h q / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  set p : (𝔼 n) → ℝ := fun ξ ↦ ‖ξ - q‖ ^ 2 with hp
  have hpsm : ContDiff ℝ ∞ p := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hec : ContinuousOn (euclidDivA A h) U := continuousOn_euclidDivA hU hA hh
  set S : Set (𝔼 n) := (U ∩ euclidDivA A h ⁻¹' Ioi κ) ∩ interior {y | h y ≤ v y} with hS
  have hSo : IsOpen S := (hec.isOpen_inter_preimage hU isOpen_Ioi).inter isOpen_interior
  have hqS : q ∈ S := ⟨⟨hq, show κ < euclidDivA A h q by rw [hκ]; linarith⟩,
    mem_interior_iff_mem_nhds.mpr hle⟩
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.mp hSo q hqS
  set r : ℝ := ε / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hclS : closedBall q r ⊆ S := (closedBall_subset_ball (by rw [hr]; linarith)).trans hεS
  have hclU : closedBall q r ⊆ U := fun y hy ↦ (hclS hy).1.1
  obtain ⟨Cp, hCp⟩ := (isCompact_closedBall q r).exists_bound_of_continuousOn
    ((continuousOn_euclidDivA hU hA hpsm).mono hclU)
  have hCp0 : 0 ≤ Cp := (norm_nonneg _).trans (hCp q (mem_closedBall_self hr0.le))
  set δ : ℝ := κ / (Cp + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδCp : δ * Cp < κ := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  set w : (𝔼 n) → ℝ := fun x ↦ h x - δ * p x + δ * r ^ 2 / 2 with hw
  have hwsm : ContDiff ℝ ∞ w := ((hh.sub (contDiff_const.mul hpsm)).add contDiff_const)
  have hrl : ∀ y ∈ U, euclidDivA A w y = euclidDivA A h y - δ * euclidDivA A p y := fun y hy ↦ by
    have hdp : ContDiff ℝ 2 (fun z ↦ δ * p z) := (contDiff_const.mul hpsm).of_le (by simp)
    rw [hw, euclidDivA_add_const_cmp, euclidDivA_sub (hAd y hy) (hh.of_le (by simp)) hdp,
      euclidDivA_const_mul (hAd y hy) δ (hpsm.of_le (by simp))]
  have hΔ : ∀ y ∈ ball q r, 0 ≤ euclidDivA A w y := fun y hy ↦ by
    have hyc : y ∈ closedBall q r := ball_subset_closedBall hy
    have h1 : κ < euclidDivA A h y := (hclS hyc).1.2
    have h2 : |euclidDivA A p y| ≤ Cp := by simpa using hCp y hyc
    have := mul_le_mul_of_nonneg_left (abs_le.mp h2).2 hδ0.le
    rw [hrl y (hclU hyc)]; linarith
  have hb : ∀ y ∈ frontier (ball q r), w y ≤ v y := fun y hy ↦ by
    rw [frontier_ball q hr0.ne'] at hy
    have hyc : y ∈ closedBall q r := sphere_subset_closedBall hy
    have hp_y : p y = r ^ 2 := by
      simp only [hp]; rw [← dist_eq_norm, mem_sphere.1 hy]
    have hhu : h y ≤ v y := interior_subset (hclS hyc).2
    simp only [hw, hp_y]
    nlinarith [mul_nonneg hδ0.le (sq_nonneg r)]
  have hBc : IsCompact (closure (ball q r)) := by
    rw [closure_ball q hr0.ne']; exact isCompact_closedBall q r
  have hBU : closure (ball q r) ⊆ U := by
    rw [closure_ball q hr0.ne']; exact hclU
  have hmain := euclid_comparison_smooth hn hU hA hApos hG hv2 hG2 hvc hsuper isOpen_ball hBc hBU
    hwsm hΔ hb q (mem_ball_self hr0)
  have hpq : p q = 0 := by simp [hp]
  simp only [hw, hpq] at hmain
  have : 0 < δ * r ^ 2 / 2 := by positivity
  linarith

end EuclidVisc

end RicciGeometry
