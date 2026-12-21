module

public import IntermediateCurvature.Statement.RiemannCurvature

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Definition 1.1's sum `∑_{a ≤ r} ∑_{b > a} Sect(e_a ∧ e_b)` (paper eq. (1)) for an
orthonormal basis `e_0, …, e_{n-1}` of `T_xM` (0-indexed). -/
noncomputable def intermediateSum {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) (r : ℕ) : ℝ :=
  ∑ a : Fin n with a.val < r, ∑ b : Fin n with a < b,
    ⟪riemannCurvature x (e a) (e b) (e b), e a⟫

end IntermediateCurvature
