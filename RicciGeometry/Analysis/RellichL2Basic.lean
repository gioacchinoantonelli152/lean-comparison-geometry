module

public import RicciGeometry.Analysis.MollifyL1

/-!
# `L²` translation and mollification estimates

On a finite-dimensional real inner product space `V`, for `w` smooth:

* `lintegral_sq_translate_le` : `∫ (w (x + h) − w x)² ≤ ‖h‖² ∫ ‖Dw‖²`
  (fundamental theorem of calculus along segments and Jensen);
* `lintegral_sq_mollify_sub_le` : `∫ (ρ_j ⋆ w − w)²` is at most the supremum of the `L²`
  translation moduli over `‖h‖ ≤ 1/(j+1)` (Jensen for the probability density `ρ_j`).

All integrals are lower integrals of `ENNReal.ofReal` of the squares.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Metric Function
open scoped ENNReal Topology Convolution ContDiff
open IntermediateCurvature.PDE

namespace RicciGeometry

namespace RellichL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Jensen for a weight `ρ ≥ 0` of total mass one. -/
theorem sq_integral_weight_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {ρ d : α → ℝ}
    (hρ : ∀ a, 0 ≤ ρ a) (hρ1 : ∫ a, ρ a ∂μ = 1) (hρi : Integrable ρ μ)
    (hd : Integrable (fun a ↦ ρ a * d a) μ) (hd2 : Integrable (fun a ↦ ρ a * d a ^ 2) μ) :
    (∫ a, ρ a * d a ∂μ) ^ 2 ≤ ∫ a, ρ a * d a ^ 2 ∂μ := by
  set c := ∫ a, ρ a * d a ∂μ with hc
  have h0 : 0 ≤ ∫ a, ρ a * (d a - c) ^ 2 ∂μ :=
    integral_nonneg fun a ↦ mul_nonneg (hρ a) (sq_nonneg _)
  have e : (fun a ↦ ρ a * (d a - c) ^ 2)
      = fun a ↦ (ρ a * d a ^ 2 - 2 * c * (ρ a * d a)) + c ^ 2 * ρ a := by
    funext a; ring
  have i1 : ∫ a, (ρ a * d a ^ 2 - 2 * c * (ρ a * d a)) + c ^ 2 * ρ a ∂μ
      = (∫ a, ρ a * d a ^ 2 ∂μ - 2 * c * c) + c ^ 2 * 1 := by
    rw [integral_add (f := fun a ↦ ρ a * d a ^ 2 - 2 * c * (ρ a * d a))
        (g := fun a ↦ c ^ 2 * ρ a) (hd2.sub (hd.const_mul _)) (hρi.const_mul _),
      integral_sub hd2 (hd.const_mul _), integral_const_mul, integral_const_mul, hρ1, ← hc]
  rw [e, i1] at h0
  nlinarith

/-- Pointwise bound: the increment along a segment. -/
theorem sq_sub_le_integral_fderiv {w : V → ℝ} (hw : ContDiff ℝ ∞ w) (x h : V) :
    (w (x + h) - w x) ^ 2 ≤ ‖h‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x + t • h)‖ ^ 2 := by
  have hdiff : Differentiable ℝ w := hw.differentiable (by simp)
  have hFc : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ w (x + t • h)) (fderiv ℝ w (x + t • h) h) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    exact (hdiff (x + t • h)).hasFDerivAt.comp_hasDerivAt t h1
  have hcd : Continuous fun t : ℝ ↦ fderiv ℝ w (x + t • h) h :=
    ((hFc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const)
  have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ w (x + t • h) h = w (x + h) - w x := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
      (hcd.intervalIntegrable 0 1)
    simpa using this
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  have hint : ∀ f : ℝ → ℝ, Continuous f → Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun f hf ↦ hf.integrableOn_Ioc
  have hJ := sq_integral_weight_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (ρ := fun _ ↦ (1 : ℝ)) (d := fun t ↦ fderiv ℝ w (x + t • h) h) (fun _ ↦ zero_le_one)
    (by simp) (hint _ continuous_const) (by simpa using hint _ hcd)
    (by simpa only [one_mul] using
      hint (fun t ↦ (fderiv ℝ w (x + t • h) h) ^ 2) (hcd.pow 2))
  simp only [one_mul] at hJ
  rw [hftc] at hJ
  refine hJ.trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hint _ (hcd.pow 2)) (hint _ ((hFc.comp (continuous_const.add
    (continuous_id.smul continuous_const))).norm.pow 2 |>.const_mul _)) fun t ↦ ?_
  have := ContinuousLinearMap.le_opNorm (fderiv ℝ w (x + t • h)) h
  have h2 : (fderiv ℝ w (x + t • h) h) ^ 2 ≤ (‖fderiv ℝ w (x + t • h)‖ * ‖h‖) ^ 2 := by
    exact sq_le_sq.2 (by simpa [Real.norm_eq_abs, abs_mul] using this)
  simpa [mul_pow, mul_comm] using h2

/-- **`L²` translation estimate** for smooth `w`. -/
theorem lintegral_sq_translate_le {w : V → ℝ} (hw : ContDiff ℝ ∞ w) (h : V) :
    ∫⁻ x, ENNReal.ofReal ((w (x + h) - w x) ^ 2)
      ≤ ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ w x‖ ^ 2) := by
  have hFc : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have hG : ∀ x : V, Continuous fun t : ℝ ↦ ‖fderiv ℝ w (x + t • h)‖ ^ 2 := fun x ↦
    ((hFc.comp (continuous_const.add (continuous_id.smul continuous_const))).norm.pow 2)
  have h1 : ∀ x, ENNReal.ofReal ((w (x + h) - w x) ^ 2) ≤ ENNReal.ofReal (‖h‖ ^ 2) *
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ w (x + t • h)‖ ^ 2) := by
    intro x
    refine (ENNReal.ofReal_le_ofReal (sq_sub_le_integral_fderiv hw x h)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
      (hG x).integrableOn_Ioc (Eventually.of_forall fun t ↦ by positivity)]
  have hm : Measurable fun p : V × ℝ ↦ ENNReal.ofReal (‖fderiv ℝ w (p.1 + p.2 • h)‖ ^ 2) :=
    ((hFc.comp (continuous_fst.add (continuous_snd.smul continuous_const))).norm.pow 2
      |>.measurable).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal ((w (x + h) - w x) ^ 2)
      ≤ ∫⁻ x, ENNReal.ofReal (‖h‖ ^ 2) *
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ w (x + t • h)‖ ^ 2) :=
        lintegral_mono h1
    _ = ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖fderiv ℝ w (x + t • h)‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x,
        ENNReal.ofReal (‖fderiv ℝ w (x + t • h)‖ ^ 2) := by
        rw [lintegral_lintegral_swap (hm.aemeasurable)]
    _ = ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ w x‖ ^ 2) := by
        congr 1
        have : ∀ t : ℝ, ∫⁻ x : V, ENNReal.ofReal (‖fderiv ℝ w (x + t • h)‖ ^ 2)
            = ∫⁻ x : V, ENNReal.ofReal (‖fderiv ℝ w x‖ ^ 2) := fun t ↦
          lintegral_add_right_eq_self (fun x ↦ ENNReal.ofReal (‖fderiv ℝ w x‖ ^ 2)) (t • h)
        simp_rw [this]
        simp

/-- **Mollification error in `L²`**: bounded by the supremum of the `L²` translation moduli over
`‖h‖ ≤ 1/(j+1)`. -/
theorem lintegral_sq_mollify_sub_le {w : V → ℝ} (hw : Continuous w) (hc : HasCompactSupport w)
    (j : ℕ) {T : ℝ≥0∞}
    (hT : ∀ h : V, ‖h‖ ≤ 1 / ((j : ℝ) + 1) →
      ∫⁻ x, ENNReal.ofReal ((w (x + h) - w x) ^ 2) ≤ T) :
    ∫⁻ x, ENNReal.ofReal ((mollify j w x - w x) ^ 2) ≤ T := by
  have hρc : Continuous (mollifier (V := V) j) := (contDiff_mollifier j).continuous
  have hρs : HasCompactSupport (mollifier (V := V) j) := hasCompactSupport_mollifier j
  have hwi : Integrable w := hw.integrable_of_hasCompactSupport hc
  have h1 : ∀ x, ENNReal.ofReal ((mollify j w x - w x) ^ 2)
      ≤ ∫⁻ h, ENNReal.ofReal (mollifier j h) * ENNReal.ofReal ((w (x - h) - w x) ^ 2) := by
    intro x
    have hdc : Continuous fun h : V ↦ w (x - h) - w x :=
      (hw.comp (continuous_const.sub continuous_id)).sub continuous_const
    have hi1 : Integrable (fun h : V ↦ mollifier j h * (w (x - h) - w x)) :=
      (hρc.mul hdc).integrable_of_hasCompactSupport hρs.mul_right
    have hi2 : Integrable (fun h : V ↦ mollifier j h * (w (x - h) - w x) ^ 2) :=
      (hρc.mul (hdc.pow 2)).integrable_of_hasCompactSupport hρs.mul_right
    have hconst : Integrable (fun h : V ↦ mollifier j h * w x) :=
      (integrable_mollifier j).mul_const _
    have hint : Integrable (fun h : V ↦ mollifier j h * w (x - h)) :=
      (integrable_mollifier_mul hwi.locallyIntegrable j x).comp_sub_left x |>.congr
        (Eventually.of_forall fun h ↦ by simp)
    have : mollify j w x - w x = ∫ h, mollifier j h * (w (x - h) - w x) := by
      rw [MollifyL1.mollify_apply_sub]
      have e : ∫ h : V, mollifier j h * w x = w x := by
        rw [integral_mul_const, integral_mollifier, one_mul]
      simp_rw [mul_sub]
      rw [integral_sub hint hconst, e]
    rw [this]
    have hJ := sq_integral_weight_le (μ := (volume : Measure V)) (ρ := mollifier j)
      (d := fun h ↦ w (x - h) - w x) (mollifier_nonneg j) (integral_mollifier j)
      (integrable_mollifier j) hi1 hi2
    refine (ENNReal.ofReal_le_ofReal hJ).trans (le_of_eq ?_)
    rw [ofReal_integral_eq_lintegral_ofReal hi2
      (Eventually.of_forall fun h ↦ mul_nonneg (mollifier_nonneg j h) (sq_nonneg _))]
    refine lintegral_congr fun h ↦ ?_
    rw [ENNReal.ofReal_mul (mollifier_nonneg j h)]
  have hm : Measurable fun p : V × V ↦
      ENNReal.ofReal (mollifier j p.2) * ENNReal.ofReal ((w (p.1 - p.2) - w p.1) ^ 2) :=
    ((hρc.comp continuous_snd).measurable.ennreal_ofReal).mul
      ((((hw.comp (continuous_fst.sub continuous_snd)).sub (hw.comp continuous_fst)).pow 2
        |>.measurable).ennreal_ofReal)
  calc ∫⁻ x, ENNReal.ofReal ((mollify j w x - w x) ^ 2)
      ≤ ∫⁻ x, ∫⁻ h, ENNReal.ofReal (mollifier j h) * ENNReal.ofReal ((w (x - h) - w x) ^ 2) :=
        lintegral_mono h1
    _ = ∫⁻ h, ∫⁻ x, ENNReal.ofReal (mollifier j h) * ENNReal.ofReal ((w (x - h) - w x) ^ 2) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ h, ENNReal.ofReal (mollifier j h) * T := by
        refine lintegral_mono fun h ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        by_cases hh : 1 / ((j : ℝ) + 1) ≤ ‖h‖
        · simp [mollifier_eq_zero j hh]
        · replace hh := not_le.1 hh
          gcongr
          have := hT (-h) (by rw [norm_neg]; exact hh.le)
          refine le_trans (le_of_eq ?_) this
          refine lintegral_congr fun x ↦ ?_
          simp [sub_eq_add_neg]
    _ = T := by
        rw [lintegral_mul_const'' _ (hρc.measurable.ennreal_ofReal.aemeasurable),
          MollifyL1.lintegral_ofReal_mollifier, one_mul]

end RellichL2

end RicciGeometry
