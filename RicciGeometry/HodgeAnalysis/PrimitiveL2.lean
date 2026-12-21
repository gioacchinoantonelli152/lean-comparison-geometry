module

public import RicciGeometry.HodgeAnalysis.PrimitiveCore

/-!
# Sobolev primitives along a direction: `L²_loc`

`primLine e h ∈ L²_loc` when `h ∈ L²` has bounded support (Cauchy–Schwarz in the line variable,
Tonelli through the shear `(t, x) ↦ (t, x + t e)`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Cauchy–Schwarz on a finite measure space. -/
theorem sq_integral_le_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun t ↦ f t ^ 2) μ) :
    (∫ t, f t ∂μ) ^ 2 ≤ μ.real univ * ∫ t, f t ^ 2 ∂μ := by
  have key : ∀ c : ℝ, 0 ≤ (∫ t, f t ^ 2 ∂μ) - 2 * c * ∫ t, f t ∂μ + c ^ 2 * μ.real univ := by
    intro c
    have h0 : 0 ≤ ∫ t, (f t - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ t, (f t - c) ^ 2 ∂μ =
        (∫ t, f t ^ 2 ∂μ) - 2 * c * ∫ t, f t ∂μ + c ^ 2 * μ.real univ := by
      have e1 : ∀ t, (f t - c) ^ 2 = (f t ^ 2 - 2 * c * f t) + c ^ 2 := fun t ↦ by ring
      simp_rw [e1]
      have hA : Integrable (fun t ↦ f t ^ 2 - 2 * c * f t) μ := hf2.sub (hf.const_mul _)
      rw [integral_add (f := fun t ↦ f t ^ 2 - 2 * c * f t) (g := fun _ ↦ c ^ 2) hA
        (integrable_const _), integral_sub (f := fun t ↦ f t ^ 2) (g := fun t ↦ 2 * c * f t) hf2
        (hf.const_mul _), integral_const_mul, integral_const]
      simp [smul_eq_mul, mul_comm]
    linarith
  by_cases hm : μ.real univ = 0
  · have h0 : μ = 0 := by
      have := (measureReal_eq_zero_iff (measure_ne_top μ univ)).1 hm
      exact Measure.measure_univ_eq_zero.1 this
    subst h0
    simp
  · have hpos : 0 < μ.real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hm)
    have := key ((∫ t, f t ∂μ) / μ.real univ)
    set I := ∫ t, f t ∂μ
    set m := μ.real univ
    have h2 : 0 ≤ (∫ t, f t ^ 2 ∂μ) - I ^ 2 / m := by
      have : (∫ t, f t ^ 2 ∂μ) - 2 * (I / m) * I + (I / m) ^ 2 * m =
          (∫ t, f t ^ 2 ∂μ) - I ^ 2 / m := by field_simp; ring
      linarith
    have : I ^ 2 / m ≤ ∫ t, f t ^ 2 ∂μ := by linarith
    rw [div_le_iff₀ hpos] at this
    linarith

theorem integrable_of_memLp_two_support {h : V → ℝ} {R : ℝ} (hh : MemLp h 2 volume)
    (hR : ∀ x, R < ‖x‖ → h x = 0) : Integrable h := by
  have h1 : MemLp h 2 (volume.restrict (closedBall (0 : V) R)) := hh.restrict _
  have h2 : IntegrableOn h (closedBall (0 : V) R) := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : V) R)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall (0 : V) R).measure_lt_top.ne
    exact h1.integrable one_le_two
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h2
  intro x hx
  by_contra hcon
  exact hx (hR x (by simpa using hcon))

/-- **(a)** The primitive of a compactly supported `L²` function is in `L²_loc`. -/
theorem memLpLoc_primLine {e : V} (he : ‖e‖ = 1) {h : V → ℝ} {R : ℝ} (hh : MemLp h 2 volume)
    (hR : ∀ x, R < ‖x‖ → h x = 0) : MemLpLoc univ 2 (primLine e h) := by
  intro K _ hK
  have hR0 : ∀ x, max R 0 < ‖x‖ → h x = 0 :=
    fun x hx ↦ hR x (lt_of_le_of_lt (le_max_left _ _) hx)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : V)
  set R1 := max r 0 with hR1
  have hKR1 : ∀ x ∈ K, ‖x‖ ≤ R1 := fun x hx ↦
    (by simpa using hr hx : ‖x‖ ≤ r).trans (le_max_left _ _)
  set T := max R 0 + R1 + 1 with hTdef
  have hT0 : 0 ≤ T := by
    have := le_max_right R 0
    have := le_max_right r 0
    linarith
  set μt : Measure ℝ := volume.restrict (Ioc (-T) 0) with hμt
  have : IsFiniteMeasure μt :=
    isFiniteMeasure_restrict.2 (measure_Ioc_lt_top (μ := volume)).ne
  have hint : Integrable h := integrable_of_memLp_two_support hh hR
  have hint2 : Integrable (fun x ↦ h x ^ 2) := hh.integrable_sq
  have H1 := integrable_shear e μt (ψ := fun _ : V ↦ (1 : ℝ)) (C := 1) hint continuous_const
    (fun _ ↦ by simp)
  have H2 := integrable_shear e μt (ψ := fun _ : V ↦ (1 : ℝ)) (C := 1) hint2 continuous_const
    (fun _ ↦ by simp)
  simp only [mul_one] at H1 H2
  set q : V → ℝ := fun x ↦ ∫ t, h (x + t • e) ∂μt with hq
  have hq1 : Integrable q := H1.swap.integral_prod_left
  have hq_meas : AEStronglyMeasurable q volume := hq1.aestronglyMeasurable
  have hbd : Integrable (fun x ↦ T * ∫ t, h (x + t • e) ^ 2 ∂μt) :=
    (H2.swap.integral_prod_left).const_mul T
  have hmu : μt.real univ = T := by
    simp [hμt, Measure.real, Real.volume_Ioc, hT0]
  have hq2 : Integrable (fun x ↦ q x ^ 2) := by
    refine Integrable.mono' hbd (hq_meas.pow 2) ?_
    filter_upwards [H1.prod_left_ae, H2.prod_left_ae] with x hx1 hx2
    have := sq_integral_le_of_integrable hx1 hx2
    rw [hmu] at this
    simpa [hq, Real.norm_eq_abs, sq_abs] using this
  have hqL : MemLp q 2 volume := (memLp_two_iff_integrable_sq hq_meas).2 hq2
  refine (hqL.restrict K).ae_eq ?_
  refine ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_))
  exact (primLine_eq_Ioc he hR0 (by linarith [le_max_right R 0, le_max_right r 0] :
    max R 0 + R1 < T) (hKR1 x hx)).symm

end RicciGeometry
