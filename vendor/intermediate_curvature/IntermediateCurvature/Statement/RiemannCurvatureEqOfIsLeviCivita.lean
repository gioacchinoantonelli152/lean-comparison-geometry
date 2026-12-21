--
module

public import IntermediateCurvature.Statement.RiemannCurvature
public import IntermediateCurvature.Providers.RiemannCurvatureEqOfIsLeviCivita

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Certificate: every Levi-Civita connection yields the same curvature. -/
theorem riemannCurvature_eq_of_isLeviCivitaConnection {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    (cov' : CovariantDerivative 𝓘(ℝ, 𝔼 n) (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n) : M → Type _))
    (hcov' :
      haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      cov'.IsLeviCivitaConnection)
    (x : M) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    riemannCurvature x u v w =
      (let X := FiberBundle.extend (𝔼 n) u
       let Y := FiberBundle.extend (𝔼 n) v
       let Z := FiberBundle.extend (𝔼 n) w
       cov' (fun y ↦ cov' Z y (Y y)) x u - cov' (fun y ↦ cov' Z y (X y)) x v -
         cov' Z x (mlieBracket 𝓘(ℝ, 𝔼 n) X Y x)) :=
--
by apply IntermediateCurvature.Providers.riemannCurvature_eq_of_isLeviCivitaConnection <;> assumption
--
--
end IntermediateCurvature
--
