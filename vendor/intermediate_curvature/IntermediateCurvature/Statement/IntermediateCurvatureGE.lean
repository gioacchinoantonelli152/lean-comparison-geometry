module

public import IntermediateCurvature.Statement.IntermediateSum
public import IntermediateCurvature.Statement.IsAdaptedBasis

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `C_r ≥ k` (Definition 1.1): for every `x ∈ M` and every `r`-plane `W ⊆ T_xM`,
`C_r(W) ≥ k`, where `C_r(W)` is the Definition 1.1 sum for an adapted orthonormal basis (all adapted
bases give the same value: `intermediateSum_eq_of_isAdaptedBasis`). -/
def IntermediateCurvatureGE (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] (r : ℕ) (k : ℝ) : Prop :=
  ∀ (x : M) (W : Submodule ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)), Module.finrank ℝ W = r →
    ∀ e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x), IsAdaptedBasis e W r →
      k ≤ intermediateSum x e r

end IntermediateCurvature
