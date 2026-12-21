module

public import RicciGeometry.Soul.SubmanifoldTangent

/-!
# Totally geodesic subsets

* `IsTotallyGeodesicSet` -- geometric reading of "totally geodesic": geodesics of `M` tangent to `N`
  stay in `N` for small time.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Totally geodesic, geometric reading. -/
def IsTotallyGeodesicSet (k : ℕ) (N : Set M) : Prop :=
  ∀ p ∈ N, ∀ v ∈ submanifoldTangent (n := n) k N p,
    ∀ᶠ t in 𝓝 (0 : ℝ), geodesic p (v : TangentSpace 𝓘(ℝ, 𝔼 n) p) t ∈ N

end RicciGeometry
