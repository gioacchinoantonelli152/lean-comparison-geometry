module

public import RicciGeometry.Analysis.WeakSobolevChart5

/-!
# Chart transfer: measurability and `L²` bounds, and the main theorem `chart_transfer`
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

section L2

variable {μ : Measure M} {x₀ : M} {Ω : Set M} {K : Set M} {f : M → ℝ}
  {W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

/-- **Lower integrals through a chart**: if `F ≤ C · (H ∘ φ⁻¹)` on `φ(K)`, `F = 0` off `φ(K)`, `H = 0`
off the compact `K ⊆ dom φ`, and `√det g ≥ d > 0` on `φ(K)`, then
`∫⁻ F dy ≤ d⁻¹ C ∫⁻ H dμ`. -/
theorem lintegral_le_of_chart (hμ : IsRiemannianVolume n M μ) (hK : IsCompact K)
    (hKs : K ⊆ (chartAt (𝔼 n) x₀).source) {d : ℝ} (hd0 : 0 < d)
    (hd : ∀ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K, d ≤ √(chartGram (n := n) x₀ y).det)
    {F : (𝔼 n) → ℝ≥0∞} {H : M → ℝ≥0∞} (hH : AEMeasurable H μ) (hHK : ∀ z ∉ K, H z = 0)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hF0 : ∀ y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K, F y = 0)
    (hF : ∀ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K,
      F y ≤ C * H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) :
    ∫⁻ y, F y ≤ ENNReal.ofReal d⁻¹ * C * ∫⁻ z, H z ∂μ := by
  have hKs' : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by rwa [extChartAt_source]
  have hKi : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKs')
  have hKT : (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
    rintro _ ⟨z, hz, rfl⟩; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source (hKs' hz)
  have hH0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, H z = 0 := fun z hz ↦
    hHK z fun h ↦ hz (hKs' h)
  calc ∫⁻ y, F y = ∫⁻ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K, F y :=
        (setLIntegral_eq_of_support_subset fun y hy ↦ by
          by_contra h; exact hy (hF0 y h)).symm
    _ ≤ ∫⁻ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K, ENNReal.ofReal d⁻¹ * C *
          (ENNReal.ofReal √(chartGram (n := n) x₀ y).det *
            H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) := by
        refine setLIntegral_mono' hKi.measurableSet fun y hy ↦ ?_
        have h1 : 1 ≤ ENNReal.ofReal d⁻¹ * ENNReal.ofReal √(chartGram (n := n) x₀ y).det := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          have : 1 ≤ d⁻¹ * √(chartGram (n := n) x₀ y).det := by
            rw [inv_mul_eq_div, le_div_iff₀ hd0]; simpa using hd y hy
          simpa using ENNReal.ofReal_le_ofReal this
        calc F y ≤ C * H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := hF y hy
          _ = 1 * (C * H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) := (one_mul _).symm
          _ ≤ (ENNReal.ofReal d⁻¹ * ENNReal.ofReal √(chartGram (n := n) x₀ y).det) *
              (C * H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) := mul_le_mul_left h1 _
          _ = _ := by ring
    _ ≤ ∫⁻ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, ENNReal.ofReal d⁻¹ * C *
          (ENNReal.ofReal √(chartGram (n := n) x₀ y).det *
            H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) := lintegral_mono_set hKT
    _ = ENNReal.ofReal d⁻¹ * C * ∫⁻ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
          ENNReal.ofReal √(chartGram (n := n) x₀ y).det *
            H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
    _ = _ := by rw [← lintegral_eq_chart hμ x₀ hH hH0]

theorem memLp_two_of_lintegral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {ν : Measure α} {g : α → E} (hg : AEStronglyMeasurable g ν)
    (h : ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂ν < ⊤) : MemLp g 2 ν :=
  (memLp_two_iff_integrable_sq_norm hg).2
    ⟨hg.norm.pow 2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ sq_nonneg _)).2 h⟩

/-- A function in `L²(Ω)` vanishing outside `K ⊆ Ω` is a.e. strongly measurable for `μ`. -/
theorem aestronglyMeasurable_of_vanishing_open (hΩ : IsOpen Ω) {g : M → ℝ}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hK : K ⊆ Ω) (hgK : ∀ z ∉ K, g z = 0) :
    AEStronglyMeasurable g μ := by
  have : g = Ω.indicator g := by
    funext z
    by_cases hz : z ∈ Ω
    · simp [hz]
    · simp [hz, hgK z fun h ↦ hz (hK h)]
  rw [this]
  exact (aestronglyMeasurable_indicator_iff hΩ.measurableSet).2 hg

end L2

end RicciGeometry
