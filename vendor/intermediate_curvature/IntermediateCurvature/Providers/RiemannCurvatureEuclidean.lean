module

public import IntermediateCurvature.Statement.RiemannCurvature
public import IntermediateCurvature.Foundations.Flat

/-!
# Provider for `IntermediateCurvature.Statement.RiemannCurvatureEuclidean`
-/

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature.Providers

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Sanity: flat Euclidean space has zero curvature. -/
theorem riemannCurvature_euclidean {n : ℕ} (x : 𝔼 n) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    riemannCurvature (M := 𝔼 n) x u v w = 0 :=
  by exact riemannCurvature_euclidean_aux x u v w

end IntermediateCurvature.Providers
