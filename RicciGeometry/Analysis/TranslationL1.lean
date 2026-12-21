module

public import IntermediateCurvature.Analysis.LipSmoothing
public import Mathlib.MeasureTheory.Group.Prod

/-!
# `L¹` translation estimate for Lipschitz functions

For a Lipschitz `H : ℝⁿ → ℝ` and `h : ℝⁿ`,
`∫⁻ ‖H (x + h) − H x‖ₑ ≤ ‖h‖ₑ ∫⁻ ‖fderiv ℝ H x‖ₑ` (`lintegral_enorm_sub_translate_le`).
No compact support is needed (the right side may be `⊤`).

Proof: for the smooth mollifications `H_j = lipMollify j H` the fundamental theorem of calculus on
segments, Tonelli and translation invariance give the bound with `∫⁻ ‖D H_j‖ₑ`
(`lintegral_enorm_sub_translate_le_of_contDiff`); `D H_j = ρ_j ⋆ DH` so `∫⁻ ‖D H_j‖ₑ ≤ ∫⁻ ‖DH‖ₑ`
(`lintegral_enorm_fderiv_lipMollify_le`); finally Fatou along the uniform limit `H_j → H`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped ENNReal NNReal Topology Convolution ContDiff
open IntermediateCurvature

namespace RicciGeometry

namespace TranslationL1

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- Pointwise fundamental theorem of calculus on a segment for a `C¹` function. -/
theorem enorm_sub_translate_le_of_contDiff {G : (𝔼 n) → ℝ} (hG : ContDiff ℝ 1 G) (x h : 𝔼 n) :
    ‖G (x + h) - G x‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ G (x + s • h)‖ₑ * ‖h‖ₑ := by
  have hd : Differentiable ℝ G := hG.differentiable (by simp)
  have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ G (x + s • h)) (fderiv ℝ G (x + s • h) h) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add x
    exact ((hd (x + s • h)).hasFDerivAt).comp_hasDerivAt s h1
  have hcont : Continuous fun s : ℝ ↦ fderiv ℝ G (x + s • h) h := by
    have : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (hcont.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s ↦ ?_)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((fderiv ℝ G (x + s • h)).le_opNorm h)

/-- Translation estimate for a `C¹` function. -/
theorem lintegral_enorm_sub_translate_le_of_contDiff {G : (𝔼 n) → ℝ} (hG : ContDiff ℝ 1 G)
    (h : 𝔼 n) :
    ∫⁻ x, ‖G (x + h) - G x‖ₑ ≤ ‖h‖ₑ * ∫⁻ x, ‖fderiv ℝ G x‖ₑ := by
  have hm : Measurable fun x : 𝔼 n ↦ ‖fderiv ℝ G x‖ₑ := (measurable_fderiv ℝ G).enorm
  have hmeas : Measurable fun p : (𝔼 n) × ℝ ↦ ‖fderiv ℝ G (p.1 + p.2 • h)‖ₑ * ‖h‖ₑ :=
    (hm.comp (by fun_prop)).mul_const _
  calc ∫⁻ x, ‖G (x + h) - G x‖ₑ
      ≤ ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ G (x + s • h)‖ₑ * ‖h‖ₑ :=
        lintegral_mono fun x ↦ enorm_sub_translate_le_of_contDiff hG x h
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ‖fderiv ℝ G (x + s • h)‖ₑ * ‖h‖ₑ := by
        refine lintegral_lintegral_swap ?_
        exact hmeas.aemeasurable
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ‖h‖ₑ * ∫⁻ x, ‖fderiv ℝ G x‖ₑ := by
        refine lintegral_congr fun s ↦ ?_
        rw [lintegral_mul_const _ (by exact hm.comp (by fun_prop)),
          lintegral_add_right_eq_self (fun x ↦ ‖fderiv ℝ G x‖ₑ) (s • h), mul_comm]
    _ = ‖h‖ₑ * ∫⁻ x, ‖fderiv ℝ G x‖ₑ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ]
        simp

/-- `L¹` contractivity of mollification for the differential of a Lipschitz function. -/
theorem lintegral_enorm_fderiv_lipMollify_le {H : (𝔼 n) → ℝ} {L : ℝ≥0}
    (hH : LipschitzWith L H) (k : ℕ) :
    ∫⁻ x, ‖fderiv ℝ (lipMollify k H) x‖ₑ ≤ ∫⁻ x, ‖fderiv ℝ H x‖ₑ := by
  set ρ := (lipBump n k).normed volume with hρ
  have hρn : ∀ t, 0 ≤ ρ t := (lipBump n k).nonneg_normed
  have hρs : ContDiff ℝ ∞ ρ := (lipBump n k).contDiff_normed
  have hρm : Measurable fun t ↦ ENNReal.ofReal (ρ t) := hρs.continuous.measurable.ennreal_ofReal
  have hDm : Measurable fun x : 𝔼 n ↦ ‖fderiv ℝ H x‖ₑ := (measurable_fderiv ℝ H).enorm
  have hint : ∫⁻ t, ENNReal.ofReal (ρ t) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hρs.continuous.integrable_of_hasCompactSupport (lipBump n k).hasCompactSupport_normed)
      (Eventually.of_forall hρn), (lipBump n k).integral_normed, ENNReal.ofReal_one]
  have hDl : LocallyIntegrable (fderiv ℝ H) volume :=
    (memLp_top_of_bound (measurable_fderiv ℝ H).aestronglyMeasurable L
      (Eventually.of_forall fun x ↦ norm_fderiv_le_of_lipschitz ℝ hH)).locallyIntegrable le_top
  have h1 : ∀ x, ‖fderiv ℝ (lipMollify k H) x‖ₑ
      ≤ ∫⁻ t, ENNReal.ofReal (ρ t) * ‖fderiv ℝ H (x - t)‖ₑ := by
    intro x
    rw [fderiv_lipMollify k hH x, convolution_lsmul]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun t ↦ ?_
    rw [_root_.enorm_smul, Real.enorm_of_nonneg (hρn t)]
  calc ∫⁻ x, ‖fderiv ℝ (lipMollify k H) x‖ₑ
      ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (ρ t) * ‖fderiv ℝ H (x - t)‖ₑ := lintegral_mono h1
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (ρ t) * ‖fderiv ℝ H (x - t)‖ₑ := by
        refine lintegral_lintegral_swap ?_
        exact ((hρm.comp measurable_snd).mul
          (hDm.comp measurable_sub)).aemeasurable
    _ = ∫⁻ x, ‖fderiv ℝ H x‖ₑ := by
        have : ∀ t : 𝔼 n, ∫⁻ x, ENNReal.ofReal (ρ t) * ‖fderiv ℝ H (x - t)‖ₑ
            = ENNReal.ofReal (ρ t) * ∫⁻ x, ‖fderiv ℝ H x‖ₑ := fun t ↦ by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_sub_right_eq_self (fun x ↦ ‖fderiv ℝ H x‖ₑ) t
        simp_rw [this]
        rw [lintegral_mul_const _ hρm, hint, one_mul]

/-- **Translation estimate** (K1): for a Lipschitz `H : ℝⁿ → ℝ`,
`∫⁻ ‖H (x + h) − H x‖ₑ ≤ ‖h‖ₑ ∫⁻ ‖fderiv ℝ H x‖ₑ`. -/
theorem lintegral_enorm_sub_translate_le {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H)
    (h : 𝔼 n) :
    ∫⁻ x, ‖H (x + h) - H x‖ₑ ≤ ‖h‖ₑ * ∫⁻ x, ‖fderiv ℝ H x‖ₑ := by
  have hlim : ∀ x, Tendsto (fun k : ℕ ↦ ‖lipMollify k H (x + h) - lipMollify k H x‖ₑ) atTop
      (nhds ‖H (x + h) - H x‖ₑ) := by
    intro x
    have hk : ∀ y, Tendsto (fun k : ℕ ↦ lipMollify k H y) atTop (nhds (H y)) := by
      intro y
      rw [tendsto_iff_dist_tendsto_zero]
      have hz : Tendsto (fun k : ℕ ↦ (L : ℝ) * (2 / ((k : ℝ) + 2))) atTop (nhds 0) := by
        have : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        simpa using this.const_mul (L : ℝ)
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hz
      rw [Real.dist_eq]
      exact abs_lipMollify_sub_le k hH y
    exact ((hk (x + h)).sub (hk x)).enorm
  have hmeas : ∀ k, Measurable fun x : 𝔼 n ↦ ‖lipMollify k H (x + h) - lipMollify k H x‖ₑ :=
    fun k ↦ (((contDiff_lipMollify k hH.continuous).continuous.comp
      (continuous_id.add continuous_const)).sub
      (contDiff_lipMollify k hH.continuous).continuous).measurable.enorm
  calc ∫⁻ x, ‖H (x + h) - H x‖ₑ
      = ∫⁻ x, liminf (fun k : ℕ ↦ ‖lipMollify k H (x + h) - lipMollify k H x‖ₑ) atTop :=
        lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
    _ ≤ liminf (fun k : ℕ ↦ ∫⁻ x, ‖lipMollify k H (x + h) - lipMollify k H x‖ₑ) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ ‖h‖ₑ * ∫⁻ x, ‖fderiv ℝ H x‖ₑ := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_)
        exact (lintegral_enorm_sub_translate_le_of_contDiff
          ((contDiff_lipMollify k hH.continuous).of_le (by simp)) h).trans
          (mul_le_mul' le_rfl (lintegral_enorm_fderiv_lipMollify_le hH k))

end TranslationL1

end RicciGeometry
