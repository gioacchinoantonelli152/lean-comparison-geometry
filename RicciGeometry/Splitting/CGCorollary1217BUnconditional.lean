module

public import RicciGeometry.Splitting.CGCorollary1217B
public import RicciGeometry.Covering.UniversalCoverMetric

/-!
# Corollary 12.17 (B), unconditional

Existence of the Riemannian universal cover (`UCover`) discharges
`RiemannianUniversalCoverInput`, so `corollary_12_17_b` holds without the input.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- **Existence of the Riemannian universal cover**: every connected Riemannian `n`-manifold has a
simply connected Riemannian cover (`UCover n M x₀`). -/
theorem exists_riemannianUniversalCover : RiemannianUniversalCoverInput.{u} := by
  intro n M _ _ _ _ _ _ ha
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  exact ⟨UCover n M x₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, UCover.pr n M x₀, UCover.isRiemannianCover_pr⟩

/-- **Corollary 12.17 (B)** (unconditional): a compact connected manifold with `Ric ≥ 0` and
`Ric > 0` at one point has finite fundamental group. -/
theorem corollary_12_17_b_unconditional {n : ℕ} {M : Type u}
    [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
    (hRic : RicciGE n M 0) (p : M)
    (hp : ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) p),
      v ≠ 0 → 0 < ∑ i, ⟪riemannCurvature p v (e i) (e i), v⟫) (x : M) :
    Finite (FundamentalGroup M x) :=
  corollary_12_17_b exists_riemannianUniversalCover hRic p hp x

end RicciGeometry
