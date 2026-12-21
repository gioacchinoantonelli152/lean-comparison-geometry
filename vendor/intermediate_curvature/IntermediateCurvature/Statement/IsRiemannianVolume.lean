module

public import IntermediateCurvature.Statement.ChartGram

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `μ` is the Riemannian volume measure: for every preferred chart `φ_x = extChartAt x`
(`x : M`) and measurable `A ⊆ dom φ_x`, `μ A = ∫_{φ_x(A)} √(det g_ij) dy` (Lebesgue measure). -/
def IsRiemannianVolume (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ (x : M) (A : Set M), MeasurableSet A → A ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).source →
    μ A = ∫⁻ y in (extChartAt 𝓘(ℝ, 𝔼 n) x) '' A, ENNReal.ofReal √(chartGram x y).det

end IntermediateCurvature
