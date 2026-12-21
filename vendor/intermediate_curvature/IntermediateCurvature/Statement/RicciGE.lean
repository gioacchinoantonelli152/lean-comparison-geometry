module

public import IntermediateCurvature.Statement.RiemannCurvature

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `Ric ≥ κ g`: `κ ‖v‖² ≤ ∑_i ⟪R(v,e_i)e_i, v⟫` for every `x`, orthonormal basis `e` of `T_xM`
and `v ∈ T_xM` (so `Ric(v,v) = ∑_b Sect(v, e_b)‖v‖²`-type trace, paper §1). -/
def RicciGE (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] (κ : ℝ) : Prop :=
  ∀ (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x),
    κ * ‖v‖ ^ 2 ≤ ∑ i, ⟪riemannCurvature x v (e i) (e i), v⟫

end IntermediateCurvature
