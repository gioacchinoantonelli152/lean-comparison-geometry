module

public import IntermediateCurvature.PDE.Poisson

/-!
# Sobolev primitives along a direction, core

For a unit vector `e` and `h : V → ℝ` integrable with bounded support, the primitive along `e`
is `primLine e h x = ∫_{-∞}^0 h (x + t e) dt`, so that `∂_e (primLine e h) = h`.  This file
proves the duality identity (Fubini)
`∫ primLine e h · ψ = ∫ h · coprimInt e T ψ`
with `coprimInt e T ψ y = ∫₀^T ψ (y + s e) ds`, and the calculus of `coprimInt` (smoothness,
`fderiv`, `∂_e coprimInt = -ψ`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The primitive of `h` along `e`: `∫_{-∞}^0 h (x + t e) dt`. -/
def primLine (e : V) (h : V → ℝ) (x : V) : ℝ := ∫ t in Iic (0 : ℝ), h (x + t • e)

/-- The adjoint-type integral `∫₀^T ψ (y + s e) ds`. -/
def coprimInt (e : V) (T : ℝ) (ψ : V → ℝ) (y : V) : ℝ := ∫ s in (0 : ℝ)..T, ψ (y + s • e)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_add_smul_ge {e : V} (he : ‖e‖ = 1) (x : V) (t : ℝ) : |t| - ‖x‖ ≤ ‖x + t • e‖ := by
  have h1 : ‖t • e‖ ≤ ‖x + t • e‖ + ‖x‖ := by
    have := norm_sub_le (x + t • e) x
    simpa using this
  rw [norm_smul, he, mul_one, Real.norm_eq_abs] at h1
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Truncation: on the ball of radius `R1` the half-line integral is an integral over `(-T, 0]`. -/
theorem primLine_eq_Ioc {e : V} (he : ‖e‖ = 1) {h : V → ℝ} {R R1 T : ℝ}
    (hR : ∀ x, R < ‖x‖ → h x = 0) (hT : R + R1 < T) {x : V} (hx : ‖x‖ ≤ R1) :
    primLine e h x = ∫ t in Ioc (-T) 0, h (x + t • e) := by
  unfold primLine
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    (fun t ht ↦ ht.2) ?_
  intro t ht
  have h1 : t ≤ -T := by
    by_contra hcon
    exact ht.2 ⟨not_le.1 hcon, ht.1⟩
  apply hR
  have := norm_add_smul_ge he x t
  have h2 : |t| = -t := abs_of_nonpos (by linarith [ht.1.out])
  rw [h2] at this
  linarith

theorem measurePreserving_shear (e : V) (μt : Measure ℝ) [SFinite μt] :
    MeasurePreserving (fun p : ℝ × V ↦ (p.1, p.2 + p.1 • e)) (μt.prod volume)
      (μt.prod volume) :=
  MeasurePreserving.skew_product (f := id) (MeasurePreserving.id μt)
    (g := fun t x ↦ x + t • e) (by fun_prop)
    (Eventually.of_forall fun t ↦ map_add_right_eq_self volume (t • e))

theorem integrable_shear_aux (e : V) (μt : Measure ℝ) [IsFiniteMeasure μt] {h ψ : V → ℝ} {C : ℝ}
    (hh : Integrable h) (hψ : Continuous ψ) (hC : ∀ x, ‖ψ x‖ ≤ C) :
    Integrable (fun p : ℝ × V ↦ h p.2 * ψ (p.2 - p.1 • e)) (μt.prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × V ↦ h p.2 * ψ (p.2 - p.1 • e))
      (μt.prod volume) := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    · exact (hψ.comp (by fun_prop)).aestronglyMeasurable
  refine Integrable.mono' (g := fun p : ℝ × V ↦ 1 * ‖h p.2‖ * C)
    (((integrable_const (1 : ℝ)).mul_prod hh.norm).mul_const C) hmeas ?_
  refine Eventually.of_forall fun p ↦ ?_
  rw [norm_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem integrable_shear (e : V) (μt : Measure ℝ) [IsFiniteMeasure μt] {h ψ : V → ℝ} {C : ℝ}
    (hh : Integrable h) (hψ : Continuous ψ) (hC : ∀ x, ‖ψ x‖ ≤ C) :
    Integrable (fun p : ℝ × V ↦ h (p.2 + p.1 • e) * ψ p.2) (μt.prod volume) := by
  have := (measurePreserving_shear e μt).integrable_comp_of_integrable
    (integrable_shear_aux e μt hh hψ hC)
  refine this.congr (Eventually.of_forall fun p ↦ ?_)
  simp [Function.comp]

omit [MeasurableSpace V] [BorelSpace V] in
theorem hasCompactSupport_of_radius {ψ : V → ℝ} {R1 : ℝ} (hψR : ∀ x, R1 < ‖x‖ → ψ x = 0) :
    HasCompactSupport ψ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : V) R1) fun x hx ↦
    hψR x (by simpa using hx)

/-- **Duality.** -/
theorem integral_primLine_mul {e : V} (he : ‖e‖ = 1) {h ψ : V → ℝ} {R R1 T : ℝ}
    (hh : Integrable h) (hR : ∀ x, R < ‖x‖ → h x = 0) (hψ : Continuous ψ)
    (hψR : ∀ x, R1 < ‖x‖ → ψ x = 0) (hT : R + R1 < T) (hT0 : 0 ≤ T) :
    ∫ x, primLine e h x * ψ x = ∫ y, h y * coprimInt e T ψ y := by
  obtain ⟨C, hC⟩ := (hψ.bounded_above_of_compact_support (hasCompactSupport_of_radius hψR))
  set μt : Measure ℝ := volume.restrict (Ioc (-T) 0) with hμt
  have : IsFiniteMeasure μt :=
    isFiniteMeasure_restrict.2 (measure_Ioc_lt_top (μ := volume)).ne
  have step1 : ∀ x, primLine e h x * ψ x = ∫ t, h (x + t • e) * ψ x ∂μt := by
    intro x
    by_cases hx : ‖x‖ ≤ R1
    · rw [primLine_eq_Ioc he hR hT hx, ← integral_mul_const]
    · rw [hψR x (not_le.1 hx)]; simp
  simp_rw [step1]
  have hF := integrable_shear e μt hh hψ hC
  have hG := integrable_shear_aux e μt hh hψ hC
  rw [integral_integral_swap (f := fun x t ↦ h (x + t • e) * ψ x) hF.swap]
  have step2 : ∀ t : ℝ, ∫ x, h (x + t • e) * ψ x = ∫ y, h y * ψ (y - t • e) := by
    intro t
    have := integral_add_right_eq_self (μ := (volume : Measure V))
      (fun y ↦ h y * ψ (y - t • e)) (t • e)
    simpa using this
  simp_rw [step2]
  rw [integral_integral_swap (f := fun t y ↦ h y * ψ (y - t • e)) hG]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [integral_const_mul]
  congr 1
  unfold coprimInt
  rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ 0)]
  have := intervalIntegral.integral_comp_neg (a := -T) (b := 0)
    (fun s : ℝ ↦ ψ (y + s • e))
  simp only [neg_smul, ← sub_eq_add_neg, neg_neg, neg_zero] at this
  exact this

/-! ### Calculus of `coprimInt` -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_coprimInt {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (e : V) (T : ℝ) :
    ContDiff ℝ ∞ (coprimInt e T φ) := by
  have hf : ContDiff ℝ ∞ (fun p : V × ℝ ↦ φ (p.1 + p.2 • e)) :=
    hφ.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  exact ContDiff.parametric_intervalIntegral hf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fderiv_coprimInt_apply {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (e : V) (T : ℝ) (y v : V) :
    fderiv ℝ (coprimInt e T φ) y v = coprimInt e T (fun x ↦ fderiv ℝ φ x v) y := by
  have hcd : ContDiffOn ℝ 1 (Function.uncurry fun (x : V) (s : ℝ) ↦ φ (x + s • e))
      (univ ×ˢ uIcc 0 T) :=
    ((hφ.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))).of_le
      (by simp)).contDiffOn
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun (x : V) (s : ℝ) ↦ φ (x + s • e)) (x₀ := y) (u := univ) univ_mem hcd
  have hd : ∀ s : ℝ, fderiv ℝ (fun x ↦ φ (x + s • e)) y = fderiv ℝ φ (y + s • e) :=
    fun s ↦ fderiv_comp_add_right (s • e)
  simp_rw [hd] at h
  have hfd : fderiv ℝ (coprimInt e T φ) y = ∫ s in (0 : ℝ)..T, fderiv ℝ φ (y + s • e) := h.fderiv
  rw [hfd]
  have hcont : Continuous fun s : ℝ ↦ fderiv ℝ φ (y + s • e) :=
    ((contDiff_infty_iff_fderiv.1 hφ).2.continuous).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable _ _)]
  rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fderiv_coprimInt_dir {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) {e : V} (he : ‖e‖ = 1) {R R1 T : ℝ} (hR1 : 0 ≤ R1)
    (hφR : ∀ x, R1 < ‖x‖ → φ x = 0) (hT : R + R1 < T) {y : V} (hy : ‖y‖ ≤ R) :
    fderiv ℝ (coprimInt e T φ) y e = - φ y := by
  rw [fderiv_coprimInt_apply hφ e T y e]
  unfold coprimInt
  have hder : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s : ℝ ↦ φ (y + s • e))
      (fderiv ℝ φ (y + s • e) e) s := by
    intro s _
    have hl : HasDerivAt (fun s : ℝ ↦ y + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add y
    exact ((hφ.differentiable (by simp) (y + s • e)).hasFDerivAt).comp_hasDerivAt s hl
  have hcont : Continuous fun s : ℝ ↦ fderiv ℝ φ (y + s • e) e :=
    (((contDiff_infty_iff_fderiv.1 hφ).2.continuous).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  have h0 : φ (y + T • e) = 0 := by
    apply hφR
    have := norm_add_smul_ge he y T
    have hT0 : 0 ≤ T := by
      have : 0 ≤ R := le_trans (norm_nonneg y) hy
      linarith
    rw [abs_of_nonneg hT0] at this
    linarith
  rw [h0]; simp
end RicciGeometry
