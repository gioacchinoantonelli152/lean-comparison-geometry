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

/-- `e` is adapted to the plane `W ⊆ T_xM`: its first `r` vectors lie in `W` and the others in
`Wᗮ`, i.e. an orthonormal basis of `W` extended to `T_xM` as in Definition 1.1. -/
def IsAdaptedBasis {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    {x : M} (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) (W : Submodule ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) (r : ℕ) :
    Prop :=
  ∀ a : Fin n, (a.val < r → e a ∈ W) ∧ (r ≤ a.val → e a ∈ Wᗮ)

end IntermediateCurvature
