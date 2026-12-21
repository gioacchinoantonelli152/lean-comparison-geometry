module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Gram matrix of the metric in the preferred chart `φ_x = extChartAt x`, at the coordinate
point `y`: `g_ij(y) = g(∂_i, ∂_j)` with `∂_i = D(φ_x⁻¹)(y) eᵢ`. -/
noncomputable def chartGram {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    (x : M) (y : 𝔼 n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ⟪mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y (EuclideanSpace.single i 1),
      mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y (EuclideanSpace.single j 1)⟫

end IntermediateCurvature
