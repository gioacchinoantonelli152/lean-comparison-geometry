module

public import RicciGeometry.Analysis.WeakSobolevChart

/-!
# Transfer of measurability, integrals and lower integrals to the preferred chart

For the preferred chart `φ = extChartAt x₀`, the Riemannian volume restricted to the chart domain is
the push-forward under `φ⁻¹` of `√det g · dy` on the chart target `T` (IC `restrict_extChartAt_source_eq`).
These lemmas transfer a.e.-strong measurability, Bochner integrals (`integral_eq_chart_ae`; IC's
`integral_eq_chart` needs `Measurable`) and lower integrals (`lintegral_eq_chart`) to `T`, for functions
that are only a.e. measurable.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The chart density measure `√det g · dy` on the chart target at `x₀`. -/
def chartDens (x₀ : M) : Measure (𝔼 n) :=
  (volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target).withDensity
    fun y ↦ ENNReal.ofReal √(chartGram (n := n) x₀ y).det

theorem aemeasurable_density (x₀ : M) :
    AEMeasurable (fun y ↦ ENNReal.ofReal √(chartGram (n := n) x₀ y).det)
      (volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
  (ENNReal.continuous_ofReal.comp_continuousOn
    (contDiffOn_sqrt_det_chartGram (M := M) x₀).continuousOn).aemeasurable
    (isOpen_extChartAt_target x₀).measurableSet

theorem aemeasurable_extChartAt_symm (x₀ : M) :
    AEMeasurable (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (chartDens (n := n) x₀) :=
  ((continuousOn_extChartAt_symm x₀).aemeasurable
    (isOpen_extChartAt_target x₀).measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

theorem ac_chartDens (x₀ : M) :
    volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ≪ chartDens (n := n) x₀ := by
  refine withDensity_absolutelyContinuous' (aemeasurable_density x₀) ?_
  exact ae_restrict_of_forall_mem (isOpen_extChartAt_target x₀).measurableSet fun y hy ↦
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (det_chartGram_pos hy))).ne'

/-- On the chart domain the Riemannian volume is the push-forward of the chart density. -/
theorem restrict_source_eq_map (hμ : IsRiemannianVolume n M μ) (x₀ : M) :
    μ.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source =
      (chartDens (n := n) x₀).map (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm := by
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  rw [restrict_extChartAt_source_eq hμ x₀]
  change (chartMeasure (n := n) x₀).restrict _ = chartMeasure (n := n) x₀
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have hcm : chartMeasure (n := n) x₀ = (chartDens (n := n) x₀).map (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm :=
    rfl
  rw [hcm, ae_map_iff (p := fun z : M ↦ z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source)
    (aemeasurable_extChartAt_symm x₀) (isOpen_extChartAt_source x₀).measurableSet]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_of_forall_mem hT fun y hy ↦ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy)

variable (hμ : IsRiemannianVolume n M μ) (x₀ : M)
include hμ

/-- A.e.-strong measurability of a function on `M` transfers to `h ∘ φ⁻¹` on the chart target. -/
theorem aestronglyMeasurable_comp_extChartAt_symm {β : Type*} [TopologicalSpace β] {h : M → β}
    (hh : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable (fun y ↦ h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (volume.restrict (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) := by
  have h1 : AEStronglyMeasurable h ((chartDens (n := n) x₀).map (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) := by
    rw [← restrict_source_eq_map hμ x₀]; exact hh.restrict
  have h2 := h1.comp_aemeasurable (aemeasurable_extChartAt_symm x₀)
  exact h2.mono_ac (ac_chartDens x₀)

/-- **Integration in a chart for a.e.-measurable integrands.** -/
theorem integral_eq_chart_ae {h : M → ℝ} (hh : AEStronglyMeasurable h μ)
    (h0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, h z = 0) :
    ∫ z, h z ∂μ = ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
      √(chartGram x₀ y).det * h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, restrict_source_eq_map hμ x₀,
    integral_map (aemeasurable_extChartAt_symm x₀) (by
      rw [← restrict_source_eq_map hμ x₀]; exact hh.restrict),
    chartDens, integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_density x₀)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- **Lower integrals in a chart.** -/
theorem lintegral_eq_chart {h : M → ℝ≥0∞} (hh : AEMeasurable h μ)
    (h0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, h z = 0) :
    ∫⁻ z, h z ∂μ = ∫⁻ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
      ENNReal.ofReal √(chartGram x₀ y).det * h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
  have hs : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source :=
    (isOpen_extChartAt_source x₀).measurableSet
  have hh' : AEMeasurable h ((chartDens (n := n) x₀).map (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) := by
    rw [← restrict_source_eq_map hμ x₀]; exact hh.restrict
  have e1 : ∫⁻ z, h z ∂μ = ∫⁻ z in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, h z ∂μ := by
    rw [setLIntegral_eq_of_support_subset]
    intro z hz
    by_contra hzs
    exact hz (h0 z hzs)
  rw [e1, restrict_source_eq_map hμ x₀, lintegral_map' hh' (aemeasurable_extChartAt_symm x₀),
    chartDens, lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_density x₀)
      (g := fun y ↦ h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      ((hh'.comp_aemeasurable (aemeasurable_extChartAt_symm x₀)).mono_ac (ac_chartDens x₀))]
  rfl

end RicciGeometry
