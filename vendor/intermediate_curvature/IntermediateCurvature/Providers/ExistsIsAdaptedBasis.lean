module

public import IntermediateCurvature.Statement.IsAdaptedBasis
public import IntermediateCurvature.Foundations.AdaptedBasis

/-!
# Provider for `IntermediateCurvature.Statement.ExistsIsAdaptedBasis`
-/

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature.Providers

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Every `r`-dimensional subspace `W ⊆ T_xM` has an adapted orthonormal basis. -/
theorem exists_isAdaptedBasis {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    {x : M} (W : Submodule ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) {r : ℕ} (hW : Module.finrank ℝ W = r) :
    ∃ e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x), IsAdaptedBasis e W r :=
  exists_orthonormalBasis_adapted (E := TangentSpace 𝓘(ℝ, 𝔼 n) x)
    (by rw [show Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = Module.finrank ℝ (𝔼 n) from rfl,
      finrank_euclideanSpace_fin]) W hW

end IntermediateCurvature.Providers
