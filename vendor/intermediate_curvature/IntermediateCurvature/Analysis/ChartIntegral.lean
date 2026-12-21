module

public import IntermediateCurvature.Analysis.Jacobi
public import IntermediateCurvature.Foundations.RiemannianVolume

/-!
# Integration against the Riemannian volume in a chart

Let `μ` satisfy the chart characterization `IsRiemannianVolume n M μ`.

* `restrict_extChartAt_source_eq`: on the domain `U` of the preferred chart at `x₀`,
  `μ|_U` is the chart measure `φ⁻¹_* (√det g · Leb|_{φ(U)})` restricted to `U`.
* **`integral_eq_chart`**: for a measurable `h : M → ℝ` vanishing off `U`,
  `∫ h dμ = ∫_{φ(U)} √det g(y) · h(φ⁻¹ y) dy`.
* `isLocallyFiniteMeasure_of_isRiemannianVolume`: `μ` is locally finite (hence finite on
  compact sets).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- On a chart domain, the Riemannian volume is the chart measure. -/
theorem restrict_extChartAt_source_eq (hμ : IsRiemannianVolume n M μ) (x₀ : M) :
    μ.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source =
      (chartMeasure (n := n) x₀).restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by
  ext S hS
  have hU : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source :=
    (isOpen_extChartAt_source x₀).measurableSet
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    hμ x₀ _ (hS.inter hU) inter_subset_right,
    chartMeasure_apply x₀ (hS.inter hU) inter_subset_right]

/-- **Integration in a chart.** A measurable function vanishing off the domain `U` of the
preferred chart `φ` at `x₀` satisfies `∫ h dμ = ∫_{φ(U)} √det g(y) · h(φ⁻¹ y) dy`. -/
theorem integral_eq_chart (hμ : IsRiemannianVolume n M μ) (x₀ : M) {h : M → ℝ}
    (hh : Measurable h) (h0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, h z = 0) :
    ∫ z, h z ∂μ = ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
      √(chartGram x₀ y).det * h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
  have htm : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  have hae : AEMeasurable (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm
      ((volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target).withDensity
        fun y ↦ ENNReal.ofReal √(chartGram (n := n) x₀ y).det) :=
    ((continuousOn_extChartAt_symm x₀).aemeasurable htm).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hρ : AEMeasurable (fun y ↦ ENNReal.ofReal √(chartGram (n := n) x₀ y).det)
      (volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (contDiffOn_sqrt_det_chartGram (M := M) x₀).continuousOn).aemeasurable htm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, restrict_extChartAt_source_eq hμ x₀,
    setIntegral_eq_integral_of_forall_compl_eq_zero h0, chartMeasure,
    integral_map hae hh.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hρ (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- The Riemannian volume is locally finite. -/
theorem isLocallyFiniteMeasure_of_isRiemannianVolume (hμ : IsRiemannianVolume n M μ) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun z ↦ ?_⟩
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) z with hφ
  have hy : φ z ∈ φ.target := mem_extChartAt_target z
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target z) _ hy
  set V := φ.source ∩ φ ⁻¹' Metric.ball (φ z) (r / 2) with hV
  have hVo : IsOpen V :=
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hzV : z ∈ V := ⟨mem_extChartAt_source z, Metric.mem_ball_self (by positivity)⟩
  refine ⟨V, hVo.mem_nhds hzV, ?_⟩
  have hcb : Metric.closedBall (φ z) (r / 2) ⊆ φ.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  rw [hμ z V hVo.measurableSet inter_subset_left]
  have himg : φ '' V ⊆ Metric.closedBall (φ z) (r / 2) := by
    rintro _ ⟨w, hw, rfl⟩; exact Metric.ball_subset_closedBall hw.2
  have hint : IntegrableOn (fun y ↦ √(chartGram (n := n) z y).det)
      (Metric.closedBall (φ z) (r / 2)) :=
    ((contDiffOn_sqrt_det_chartGram (M := M) z).continuousOn.mono hcb).integrableOn_compact
      (isCompact_closedBall _ _)
  exact (lintegral_mono_set himg).trans_lt hint.lintegral_lt_top

end IntermediateCurvature
