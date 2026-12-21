module

public import RicciGeometry.Metric.RayCluster
public import RicciGeometry.Splitting.CGRay
public import IntermediateCurvature.Paper.Split

/-!
# Lemma 13.4, Step 1: the asymptotic ray

Printed (p. 71): "for every `x ∈ M` there is a ray `σ` from `x` with `b_γ(σ(t)) = b_γ(x) − t`"
(limit of minimizing unit-speed geodesics `σ_j` from `x` to `γ(T_j)`, `T_j → ∞`). No curvature
hypothesis. The proof applies the metric lemma `exists_isRay_busemann_sub` to `MetricOf M` (proper
by Hopf–Rinow, geodesic since a connected Riemannian manifold is a length space) and transfers by
`isGeodesicRay_iff`; `busemann` is defined through `edist`, so it agrees on `M` and `MetricOf M`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

section Complete
variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Lemma 13.4, Step 1** (p. 71): asymptotic ray (no curvature hypothesis). -/
theorem exists_isGeodesicRay_busemann_sub {γ : ℝ≥0 → M} (hγ : IsGeodesicRay (n := n) γ) (x : M) :
    ∃ σ : ℝ≥0 → M, IsGeodesicRay (n := n) σ ∧ σ 0 = x ∧
      ∀ t : ℝ≥0, busemann γ (σ t) = busemann γ x - t := by
  have : ProperSpace (MetricOf M) := properSpace_metricOf 𝓘(ℝ, 𝔼 n) M
  have hgeo : IsGeodesicSpace (MetricOf M) :=
    (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 n) M).exists_shortestPath
  have hγ' : IsRay (X := MetricOf M) (fun t ↦ toMetricOf (γ t)) := isGeodesicRay_iff.1 hγ
  obtain ⟨σ, hσ, hσ0, hσb⟩ := exists_isRay_busemann_sub hgeo hγ' (toMetricOf x)
  refine ⟨fun t ↦ ofMetricOf (σ t), isGeodesicRay_iff.2 hσ, hσ0, fun t ↦ ?_⟩
  exact hσb t

end Complete

end RicciGeometry
