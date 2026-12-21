module

public import RicciGeometry.Analysis.WeakSobolevChart3

/-!
# Chart transfer of weak gradients: the weak identity in a chart

For `f` with weak gradient `W` on the open set `Ω ⊆ M`, `ũ = chartPush x₀ f` and
`G = chartCoGrad x₀ W` satisfy `∫ ũ ∂_vϑ = -∫ ⟪G, v⟫ ϑ` for every Euclidean test function `ϑ` with
support in the chart image of `Ω` (`chart_weak_identity`). Proof: test `HasWeakGradOn` against the
field `(ϑ/√det g ∘ φ) · Dφ⁻¹ v`, whose divergence is `∂_vϑ/√det g` (IC `sqrt_det_mul_rdiv_eq_trace`),
and change variables with `integral_eq_chart_ae`.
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

section Div

variable {x₀ : M} {Ω : Set M} {ϑ : (𝔼 n) → ℝ}

/-- `ϑ / √det g` is a test function when `ϑ` is. -/
theorem isTestFunctionOn_div_sqrt (hϑ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ϑ) :
    IsTestFunctionOn (chartΩ (n := n) x₀ Ω) (fun y ↦ ϑ y / √(chartGram (n := n) x₀ y).det) := by
  have hT : tsupport ϑ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hϑ.2.2.trans inter_subset_left
  have hzero : ∀ y, y ∉ tsupport ϑ → ϑ y / √(chartGram (n := n) x₀ y).det = 0 := fun y hy ↦ by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_div]
  have hsq := contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀
  refine ⟨?_, HasCompactSupport.intro hϑ.2.1 hzero, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target
    · exact ((hϑ.1.contDiffOn.div hsq fun y' hy' ↦
        (Real.sqrt_pos.2 (det_chartGram_pos hy')).ne')).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)
    · have hev : (fun y' ↦ ϑ y' / √(chartGram (n := n) x₀ y').det) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hy (hT h))] with y' hy'
        simp [hy']
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · refine (closure_minimal (fun y hy ↦ subset_tsupport ϑ ?_) (isClosed_tsupport _)).trans hϑ.2.2
    intro h; apply hy; simp [h]

/-- `√det g · div X = ∂_v ϑ` for `X = ((ϑ/√det g) ∘ φ) · Dφ⁻¹ v`. -/
theorem sqrt_det_mul_rdiv_chartTestField (hϑ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ϑ)
    {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (v : 𝔼 n) :
    √(chartGram (n := n) x₀ y).det *
        rdiv (chartTestField x₀ (fun y ↦ ϑ y / √(chartGram (n := n) x₀ y).det) v)
          ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = fderiv ℝ ϑ y v := by
  have hX := isTestFieldOn_chartTestField (isTestFunctionOn_div_sqrt hϑ) v
  rw [sqrt_det_mul_rdiv_eq_trace (fun z _ ↦ (hX.1 z).of_le (by simp)) hy]
  have hev : (fun y' ↦ √(chartGram (n := n) x₀ y').det •
      coordVF x₀ (chartTestField x₀ (fun y ↦ ϑ y / √(chartGram (n := n) x₀ y).det) v) y') =ᶠ[𝓝 y]
        fun y' ↦ ϑ y' • v := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with y' hy'
    rw [coordVF_chartTestField hy', smul_smul, mul_div_cancel₀ _
      (Real.sqrt_pos.2 (det_chartGram_pos hy')).ne']
  rw [hev.fderiv_eq, fderiv_smul_const (hϑ.differentiable y)]
  exact LinearMap.trace_smulRight _ _

end Div

section Identity

variable {μ : Measure M} {x₀ : M} {Ω : Set M} {ϑ : (𝔼 n) → ℝ} {f : M → ℝ}
  {W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

/-- **Weak identity in a chart.** If `W` is a weak gradient of the locally integrable `f` on `Ω`,
then `∫ ũ ∂_vϑ = -∫ ⟪G, v⟫ ϑ` for every Euclidean test function `ϑ` in the chart image of `Ω`, where
`ũ = chartPush x₀ f` and `G = chartCoGrad x₀ W`. -/
theorem chart_weak_identity (hμ : IsRiemannianVolume n M μ) (hloc : LocallyIntegrableOn f Ω μ)
    (hW : RicciGeometry.HasWeakGradOn μ Ω f W) (hϑ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ϑ) (v : 𝔼 n) :
    ∫ y, chartPush x₀ f y * fderiv ℝ ϑ y v = -∫ y, ⟪chartCoGrad x₀ W y, v⟫ * ϑ y := by
  have hT : MeasurableSet (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  have hθ := isTestFunctionOn_div_sqrt hϑ
  have hψT : tsupport ϑ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hϑ.2.2.trans inter_subset_left
  have hψT' : tsupport (fun y ↦ ϑ y / √(chartGram (n := n) x₀ y).det) ⊆
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hθ.2.2.trans inter_subset_left
  set X := chartTestField x₀ (fun y ↦ ϑ y / √(chartGram (n := n) x₀ y).det) v with hXdef
  have hX : IsTestFieldOn Ω X := isTestFieldOn_chartTestField hθ v
  obtain ⟨h1, h2⟩ := hW X hX
  have hKc : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ''
      tsupport (fun y ↦ ϑ y / √(chartGram (n := n) x₀ y).det)) :=
    IsCompact.image_of_continuousOn hθ.2.1 ((continuousOn_extChartAt_symm x₀).mono hψT')
  have hXz : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, X z = 0 := fun z hz ↦
    chartTestField_of_notMem_source hz v
  have hsrcK : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ''
      tsupport (fun y ↦ ϑ y / √(chartGram (n := n) x₀ y).det) ⊆
        (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by
    rintro _ ⟨y, hy, rfl⟩; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target (hψT' hy)
  have hdiv0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, rdiv X z = 0 := fun z hz ↦
    rdiv_eq_zero_of_notMem (hX.1.of_le (by simp)) hKc.isClosed
      (fun w hw ↦ chartTestField_of_notMem_image hψT' hθ.2.1 hw v) fun h ↦ hz (hsrcK h)
  -- left side
  have hL : ∫ y, chartPush x₀ f y * fderiv ℝ ϑ y v =
      ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, √(chartGram (n := n) x₀ y).det *
        (f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) *
          rdiv X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) fun y hy ↦ by
        rw [chartPush_of_notMem f hy, zero_mul]]
    refine setIntegral_congr_fun hT fun y hy ↦ ?_
    rw [chartPush_of_mem f hy, ← sqrt_det_mul_rdiv_chartTestField hϑ hy v]
    ring
  have hL2 := integral_eq_chart_ae hμ x₀
    (RicciGeometry.HasWeakGradOn.integrable_mul_rdiv hloc hX).aestronglyMeasurable
    (fun z hz ↦ by simp [hdiv0 z hz])
  -- right side
  have hR2 := integral_eq_chart_ae hμ x₀ h1.aestronglyMeasurable
    (fun z hz ↦ by simp [hXz z hz])
  have hR : ∫ y, ⟪chartCoGrad x₀ W y, v⟫ * ϑ y =
      ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, √(chartGram (n := n) x₀ y).det *
        ⟪W ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y), X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)⟫ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hψT h)), mul_zero]]
    refine setIntegral_congr_fun hT fun y hy ↦ ?_
    rw [hXdef, chartTestField_apply hy, real_inner_smul_right, ← inner_chartCoGrad W hy v]
    have hg := (Real.sqrt_pos.2 (det_chartGram_pos (n := n) (M := M) hy)).ne'
    field_simp
  rw [hL, ← hL2, h2, hR, ← hR2]

end Identity

end RicciGeometry
