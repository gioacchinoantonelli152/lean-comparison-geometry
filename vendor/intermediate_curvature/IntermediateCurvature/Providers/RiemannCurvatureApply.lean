module

public import IntermediateCurvature.Statement.RiemannCurvature
public import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann

/-!
# Provider for `IntermediateCurvature.Statement.RiemannCurvatureApply`
-/

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature.Providers

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Certificate: on vector fields `C²` at `x`, `riemannCurvature` equals
`∇_X∇_Y Z - ∇_Y∇_X Z - ∇_[X,Y] Z` at `x` (so it is the genuine, tensorial curvature). -/
theorem riemannCurvature_apply {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    (x : M) {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y}
    (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M
    riemannCurvature x (X x) (Y x) (Z x) =
      cov (fun y ↦ cov Z y (Y y)) x (X x) - cov (fun y ↦ cov Z y (X y)) x (Y x) -
        cov Z x (mlieBracket 𝓘(ℝ, 𝔼 n) X Y x) :=
  by exact IntermediateCurvature.riemannCurvature_eq_curvField x hX hY hZ

end IntermediateCurvature.Providers
