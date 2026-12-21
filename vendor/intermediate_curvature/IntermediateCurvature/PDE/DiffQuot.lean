module

public import IntermediateCurvature.PDE.WeakDeriv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Forward difference-quotient bound

`eLpNorm_slope_le`: if `u, ∂_v u = g ∈ L²(V)` (weak derivative on all of `V`), then for every
`h ≠ 0` the difference quotient `D_h^v u (x) = (u (x + h v) - u x) / h` satisfies
`‖D_h^v u‖_{L²} ≤ ‖g‖_{L²}`.

Proof by duality, without mollifiers. For a test function `φ`,
`∫ D_h u · φ = ∫ u (φ(· - hv) - φ)/h = (1/h) ∫₀^h ∫ u · (-∂_vφ(· - sv)) = (1/h) ∫₀^h ∫ g φ(· - sv)`
(translation invariance, the fundamental theorem of calculus for `s ↦ φ(y - sv)`, Fubini on
`(0,h] × V`, and the weak-derivative identity for the translated test function), hence
`|∫ D_h u · φ| ≤ ‖g‖₂ ‖φ‖₂`. Density of smooth compactly supported functions in `L²`
(`MeasureTheory.MemLp.exist_eLpNorm_sub_le`) gives `‖D_h u‖₂ ≤ ‖g‖₂`
(`eLpNorm_le_of_forall_abs_integral_mul_le`). Negative `h` reduces to `|h|` by a translation.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `∫ f g` as an `L²` inner product. -/
theorem integral_mul_eq_inner {f g : V → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ x, f x * g x = ⟪hf.toLp f, hg.toLp g⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, real_inner_eq_re_inner]
  simp [mul_comm]

/-- Cauchy–Schwarz in `L²`. -/
theorem abs_integral_mul_le {f g : V → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    |∫ x, f x * g x| ≤ (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
  rw [integral_mul_eq_inner hf hg, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

/-- **Duality**: an `L²` function whose pairings with smooth compactly supported functions are
bounded by `M ‖φ‖₂` has `L²` norm at most `M`. -/
theorem eLpNorm_le_of_forall_abs_integral_mul_le {f : V → ℝ} (hf : MemLp f 2) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      |∫ x, f x * φ x| ≤ M * (eLpNorm φ 2).toReal) :
    (eLpNorm f 2).toReal ≤ M := by
  set a := (eLpNorm f 2).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have key : ∀ ε > 0, a ^ 2 ≤ M * a + (M + a) * ε := by
    intro ε hε
    obtain ⟨φ, hφc, hφ, hle⟩ := hf.exist_eLpNorm_sub_le (by simp) one_le_two hε
    have hφm : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hφc
    set F := hf.toLp f
    set Φ := hφm.toLp φ
    have hFΦ : ‖F - Φ‖ ≤ ε := by
      rw [← MemLp.toLp_sub hf hφm, Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal hε.le hle
    have hF : ‖F‖ = a := Lp.norm_toLp f hf
    have hΦ : ‖Φ‖ = (eLpNorm φ 2).toReal := Lp.norm_toLp φ hφm
    have h1 : ⟪F, F⟫ = ⟪F, Φ⟫ + ⟪F, F - Φ⟫ := by rw [inner_sub_right]; ring
    have h2 : ⟪F, Φ⟫ ≤ M * ‖Φ‖ := by
      rw [hΦ, ← integral_mul_eq_inner hf hφm]
      exact (le_abs_self _).trans (h φ hφ hφc)
    have h3 : ⟪F, F - Φ⟫ ≤ ‖F‖ * ‖F - Φ‖ := real_inner_le_norm _ _
    have h4 : ‖Φ‖ ≤ ‖F‖ + ‖F - Φ‖ := by
      calc ‖Φ‖ = ‖F - (F - Φ)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖F‖ + ‖F - Φ‖ := norm_sub_le _ _
    rw [real_inner_self_eq_norm_sq] at h1
    rw [hF] at h1 h3 h4
    have hn : 0 ≤ ‖F - Φ‖ := norm_nonneg _
    nlinarith
  have hsq : a ^ 2 ≤ M * a := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have := key (ε / (M + a + 1)) (by positivity)
    have hfrac : (M + a) * (ε / (M + a + 1)) ≤ ε := by
      rw [mul_div_assoc']
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
    linarith
  nlinarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The translate of a test function is a test function. -/
theorem isTestFunctionOn_univ_comp_add {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (a : V) : IsTestFunctionOn univ (fun y ↦ φ (y + a)) :=
  ⟨hφ.comp (contDiff_id.add contDiff_const), hφc.comp_homeomorph (Homeomorph.addRight a),
    subset_univ _⟩

/-- The pairing of the difference quotient of `u` with a test function, for `h > 0`. -/
theorem abs_integral_slope_mul_le_of_pos {u g : V → ℝ} {v : V}
    (hw : HasWeakLineDerivOn univ u v g) (hu : MemLp u 2) (hg : MemLp g 2)
    {h : ℝ} (hh : 0 < h) {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    |∫ x, (u (x + h • v) - u x) / h * φ x| ≤ (eLpNorm g 2).toReal * (eLpNorm φ 2).toReal := by
  have hφm : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hφc
  have huloc : LocallyIntegrable u := hu.locallyIntegrable one_le_two
  have hφt := isTestFunctionOn_univ_comp_add hφ hφc (-(h • v))
  have hφ0 := isTestFunctionOn_univ hφ hφc
  -- translation
  have i1 : Integrable (fun y ↦ u y * φ (y + -(h • v))) :=
    hφt.integrable_mul (huloc.locallyIntegrableOn _)
  have i0 : Integrable (fun y ↦ u y * φ y) := hφ0.integrable_mul (huloc.locallyIntegrableOn _)
  have htr : ∫ x, u (x + h • v) * φ x = ∫ y, u y * φ (y + -(h • v)) := by
    have := integral_add_right_eq_self (μ := volume) (fun y ↦ u y * φ (y + -(h • v))) (h • v)
    simpa only [add_neg_cancel_right] using this
  have i1' : Integrable (fun x ↦ u (x + h • v) * φ x) := by
    have := i1.comp_add_right (h • v)
    simpa only [Function.comp_def, add_neg_cancel_right] using this
  have step1 : ∫ x, (u (x + h • v) - u x) / h * φ x =
      ∫ y, u y * ((φ (y + -(h • v)) - φ y) / h) := by
    have e : (fun x ↦ (u (x + h • v) - u x) / h * φ x) =
        fun x ↦ h⁻¹ * (u (x + h • v) * φ x - u x * φ x) := by
      funext x; field_simp
    have e' : (fun y ↦ u y * ((φ (y + -(h • v)) - φ y) / h)) =
        fun y ↦ h⁻¹ * (u y * φ (y + -(h • v)) - u y * φ y) := by
      funext y; field_simp
    rw [e, e', integral_const_mul, integral_const_mul, integral_sub i1' i0, integral_sub i1 i0,
      htr]
  -- fundamental theorem of calculus in `s`
  set D : V → ℝ → ℝ := fun y s ↦ -fderiv ℝ φ (y + -(s • v)) v with hD
  have hftc : ∀ y, φ (y + -(h • v)) - φ y = ∫ s in (0 : ℝ)..h, D y s := by
    intro y
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) h,
        HasDerivAt (fun s : ℝ ↦ φ (y + -(s • v))) (D y s) s := by
      intro s _
      have hin : HasDerivAt (fun s : ℝ ↦ y + -(s • v)) (-v) s := by
        simpa using ((hasDerivAt_id s).smul_const v).neg.const_add y
      have := (hφ.differentiable (by simp) (y + -(s • v))).hasFDerivAt.comp_hasDerivAt s hin
      convert this using 1
      · rfl
      · simp [hD]
    have hcont : Continuous fun s ↦ D y s :=
      ((hφ.continuous_fderiv (by simp)).comp (continuous_const.add
        (continuous_id.smul continuous_const).neg)).clm_apply continuous_const |>.neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable _ _)]
    simp
  -- Fubini
  obtain ⟨Mφ, hMφ⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφc.fderiv (𝕜 := ℝ))
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  set K := cthickening (h * ‖v‖) (tsupport φ)
  have hK : IsCompact K := (hφc : IsCompact (tsupport φ)).cthickening
  have hDK : ∀ y s, s ∈ Ioc (0 : ℝ) h → y ∉ K → D y s = 0 := by
    intro y s hs hy
    have : y + -(s • v) ∉ tsupport φ := by
      intro hm
      refine hy (mem_cthickening_of_dist_le y _ _ _ hm ?_)
      rw [dist_eq_norm, sub_add_cancel_left, neg_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs.1]
      exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    simp [hD, fderiv_of_notMem_tsupport ℝ this]
  have hDb : ∀ y s, ‖D y s‖ ≤ Mφ * ‖v‖ := fun y s ↦ by
    simp only [hD, norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hMφ _)
  have huK : Integrable (K.indicator fun y ↦ ‖u y‖ * (Mφ * ‖v‖)) :=
    IntegrableOn.integrable_indicator ((huloc.integrableOn_isCompact hK).norm.mul_const _)
      hK.measurableSet
  have hprod : Integrable (uncurry fun (y : V) (s : ℝ) ↦ u y * D y s)
      (volume.prod (volume.restrict (Ioc 0 h))) := by
    have hdom : Integrable (fun p : V × ℝ ↦ (K.indicator fun y ↦ ‖u y‖ * (Mφ * ‖v‖)) p.1 * 1)
        (volume.prod (volume.restrict (Ioc 0 h))) :=
      huK.mul_prod (integrable_const 1)
    refine hdom.mono' ?_ ?_
    · have hm : AEStronglyMeasurable (fun p : V × ℝ ↦ u p.1)
          (volume.prod (volume.restrict (Ioc (0 : ℝ) h))) := huloc.aestronglyMeasurable.comp_fst
      refine hm.mul ?_
      refine Continuous.aestronglyMeasurable ?_
      exact (((hφ.continuous_fderiv (by simp)).comp (continuous_fst.add
        (continuous_snd.smul continuous_const).neg)).clm_apply continuous_const).neg
    · have hae : ∀ᵐ p ∂((volume : Measure V).prod (volume.restrict (Ioc (0 : ℝ) h))), p.2 ∈ Ioc (0 : ℝ) h := by
        rw [ae_iff]
        have : {p : V × ℝ | ¬ p.2 ∈ Ioc 0 h} = univ ×ˢ (Ioc 0 h)ᶜ := by ext; simp
        rw [this, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioc]
        simp
      filter_upwards [hae] with ⟨y, s⟩ hs
      simp only [uncurry_apply_pair, mul_one, norm_mul]
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_left (hDb y s) (norm_nonneg _)
      · rw [hDK y s hs hy, norm_zero, mul_zero, indicator_of_notMem hy]
  -- assemble
  have hmemT : ∀ a : V, MemLp (fun y ↦ φ (y + a)) 2 := fun a ↦
    (isTestFunctionOn_univ_comp_add hφ hφc a).continuous.memLp_of_hasCompactSupport
      (isTestFunctionOn_univ_comp_add hφ hφc a).2.1
  have hnormT : ∀ a : V, eLpNorm (fun y ↦ φ (y + a)) 2 = eLpNorm φ 2 := fun a ↦
    eLpNorm_comp_measurePreserving hφ.continuous.aestronglyMeasurable
      (measurePreserving_add_right volume a)
  have hinner : ∀ s : ℝ, ∫ y, u y * D y s = ∫ y, g y * φ (y + -(s • v)) := by
    intro s
    have hψ := isTestFunctionOn_univ_comp_add hφ hφc (-(s • v))
    have e := hw.2.2 _ hψ
    have hd : ∀ y, fderiv ℝ (fun y ↦ φ (y + -(s • v))) y v = fderiv ℝ φ (y + -(s • v)) v :=
      fun y ↦ by rw [fderiv_comp_add_right]
    simp only [hd] at e
    simp only [hD, mul_neg, integral_neg, e, neg_neg]
  set B := (eLpNorm g 2).toReal * (eLpNorm φ 2).toReal
  have hk : ∀ s : ℝ, ‖∫ y, u y * D y s‖ ≤ B := by
    intro s
    rw [hinner, Real.norm_eq_abs]
    have := abs_integral_mul_le hg (hmemT (-(s • v)))
    rwa [hnormT] at this
  have step2 : ∫ y, u y * ((φ (y + -(h • v)) - φ y) / h) =
      h⁻¹ * ∫ s in (0 : ℝ)..h, ∫ y, u y * D y s := by
    have e : (fun y ↦ u y * ((φ (y + -(h • v)) - φ y) / h)) =
        fun y ↦ h⁻¹ * ∫ s in Ioc (0 : ℝ) h, u y * D y s := by
      funext y
      rw [hftc y, intervalIntegral.integral_of_le hh.le, integral_const_mul]
      ring
    rw [e, integral_const_mul, intervalIntegral.integral_of_le hh.le,
      integral_integral_swap hprod]
  rw [step1, step2, abs_mul, abs_inv, abs_of_pos hh]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
    (f := fun s ↦ ∫ y, u y * D y s) (C := B) (fun s _ ↦ hk s)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh] at this
  calc h⁻¹ * |∫ s in (0 : ℝ)..h, ∫ y, u y * D y s| ≤ h⁻¹ * (B * h) := by gcongr
    _ = B := by field_simp

/-- The pairing of the difference quotient of `u` with a test function, for `h ≠ 0`. -/
theorem abs_integral_slope_mul_le {u g : V → ℝ} {v : V}
    (hw : HasWeakLineDerivOn univ u v g) (hu : MemLp u 2) (hg : MemLp g 2)
    {h : ℝ} (hh : h ≠ 0) {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    |∫ x, (u (x + h • v) - u x) / h * φ x| ≤ (eLpNorm g 2).toReal * (eLpNorm φ 2).toReal := by
  rcases hh.lt_or_gt with hneg | hpos
  · have hk : 0 < -h := neg_pos.2 hneg
    have hψ := isTestFunctionOn_univ_comp_add hφ hφc (-(h • v))
    have key := abs_integral_slope_mul_le_of_pos hw hu hg hk hψ.1 hψ.2.1
    have hnorm : eLpNorm (fun y ↦ φ (y + -(h • v))) 2 = eLpNorm φ 2 :=
      eLpNorm_comp_measurePreserving hφ.continuous.aestronglyMeasurable
        (measurePreserving_add_right volume _)
    rw [hnorm] at key
    have htr := integral_add_right_eq_self (μ := volume)
      (fun y ↦ (u (y + -h • v) - u y) / -h * φ (y + -(h • v))) (h • v)
    have e : (fun x ↦ (u (x + h • v + -h • v) - u (x + h • v)) / -h * φ (x + h • v + -(h • v)))
        = fun x ↦ (u (x + h • v) - u x) / h * φ x := by
      funext x
      rw [neg_smul, add_neg_cancel_right]
      field_simp
      ring
    rw [e] at htr
    rw [htr]
    exact key
  · exact abs_integral_slope_mul_le_of_pos hw hu hg hpos hφ hφc

/-- **R4a**: `‖D_h^v u‖_{L²} ≤ ‖∂_v u‖_{L²}` for `u, ∂_v u ∈ L²(V)`. -/
theorem eLpNorm_slope_le {u g : V → ℝ} {v : V} (hw : HasWeakLineDerivOn univ u v g)
    (hu : MemLp u 2) (hg : MemLp g 2) {h : ℝ} (hh : h ≠ 0) :
    (eLpNorm (fun x ↦ (u (x + h • v) - u x) / h) 2).toReal ≤ (eLpNorm g 2).toReal := by
  have hmem : MemLp (fun x ↦ (u (x + h • v) - u x) / h) 2 := by
    have := ((hu.comp_measurePreserving (measurePreserving_add_right volume (h • v))).sub
      hu).const_mul h⁻¹
    refine MemLp.ae_eq (Eventually.of_forall fun x ↦ ?_) this
    simp [div_eq_inv_mul]
  refine eLpNorm_le_of_forall_abs_integral_mul_le hmem ENNReal.toReal_nonneg fun φ hφ hφc ↦ ?_
  exact (abs_integral_slope_mul_le hw hu hg hh hφ hφc).trans (le_of_eq (by ring))

end IntermediateCurvature.PDE
