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

/-- Riemann curvature `R(u,v)w` of the Levi-Civita connection at `x` (paper §2.1 convention
`R(X,Y)Z = ∇_X∇_Y Z - ∇_Y∇_X Z - ∇_[X,Y] Z`), via the canonical local extensions
`FiberBundle.extend` of `u v w` (smooth near `x`). Certified by `riemannCurvature_apply` and
`riemannCurvature_eq_of_isLeviCivitaConnection`. -/
noncomputable def riemannCurvature {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    (x : M) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) : TangentSpace 𝓘(ℝ, 𝔼 n) x :=
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M
  let X := FiberBundle.extend (𝔼 n) u
  let Y := FiberBundle.extend (𝔼 n) v
  let Z := FiberBundle.extend (𝔼 n) w
  cov (fun y ↦ cov Z y (Y y)) x u - cov (fun y ↦ cov Z y (X y)) x v -
    cov Z x (mlieBracket 𝓘(ℝ, 𝔼 n) X Y x)

end IntermediateCurvature
