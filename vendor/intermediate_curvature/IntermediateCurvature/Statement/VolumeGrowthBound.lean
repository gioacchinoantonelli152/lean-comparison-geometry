module

public import IntermediateCurvature.Statement.RicciGE
public import IntermediateCurvature.Statement.IntermediateCurvatureGE
public import IntermediateCurvature.Statement.IsRiemannianVolume

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The conclusion of Theorem 1.2 (closed balls) for given constants `ν, C`, over all complete
connected Riemannian `n`-manifolds in universe `u`. -/
def VolumeGrowthBound (n m : ℕ) (ν C : ℝ) : Prop :=
  ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M],
        ConnectedSpace M → CompleteSpace M →
        ∀ δ σ : ℝ, 0 ≤ δ → 0 < σ →
          RicciGE n M (-δ ^ 2) → IntermediateCurvatureGE n M (m + 1) (σ ^ 2) →
          ∀ μ : Measure M, IsRiemannianVolume n M μ →
          ∀ (p : M) (R : ℝ), 0 < R → δ * R ≤ ν →
            μ (Metric.closedEBall p (ENNReal.ofReal R)) ≤
              ENNReal.ofReal (C * σ⁻¹ ^ (n - m) * R ^ m)

end IntermediateCurvature
