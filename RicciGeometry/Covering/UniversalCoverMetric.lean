module

public import RicciGeometry.Covering.UniversalCoverRiemannian
public import RicciGeometry.Covering.RiemannianCover
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Universal cover: the Riemannian distance and `IsRiemannianCover`

For a connected `C^∞` Riemannian manifold `M` modelled on `𝔼 n` (base point `x₀`), the Riemannian
manifold `UCover n M x₀` carries the Riemannian distance `EMetricSpace.ofRiemannianMetric`
(Mathlib), designed so that its topology is *definitionally* the topology of `UCover`.  We register it
as a global instance, prove `IsRiemannianManifold` and `IsRiemannianCover (UCover.pr n M x₀)`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle Manifold
open scoped ContDiff RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace UCover

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ConnectedSpace M] [ChartedSpace (𝔼 n) M]
  {x₀ : M} [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `UCover n M x₀` is locally compact (it is a manifold over a finite-dimensional space). -/
instance locallyCompactSpace : LocallyCompactSpace (UCover n M x₀) :=
  ChartedSpace.locallyCompactSpace (𝔼 n) (UCover n M x₀)

/-- The smooth pulled-back metric is continuous. -/
instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (𝔼 n) (fun z : UCover n M x₀ ↦ TangentSpace 𝓘(ℝ, 𝔼 n) z) := by
  obtain ⟨g, hg, hgi⟩ := (inferInstance : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
    (fun z : UCover n M x₀ ↦ TangentSpace 𝓘(ℝ, 𝔼 n) z)).exists_contMDiff
  exact ⟨⟨g, hg.continuous, hgi⟩⟩

/-- The Riemannian distance on `UCover n M x₀`; its topology is defeq to the manifold topology. -/
instance instEMetricSpace : EMetricSpace (UCover n M x₀) :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, 𝔼 n) (UCover n M x₀)

/-- The Riemannian distance is the distance of `UCover n M x₀` (Mathlib's `IsRiemannianManifold`). -/
instance instIsRiemannianManifold : IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (UCover n M x₀) := by
  let : PseudoEMetricSpace (UCover n M x₀) :=
    PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, 𝔼 n) (UCover n M x₀)
  exact inferInstance

/-- **U-7.** The covering projection `UCover n M x₀ → M` is a Riemannian covering. -/
theorem isRiemannianCover_pr : IsRiemannianCover (n := n) (pr n M x₀) where
  isCoveringMap := isCoveringMap_pr n M x₀
  isLocalDiffeomorph := isLocalDiffeomorph_pr n M x₀
  inner_mfderiv := inner_mfderiv_pr

end UCover

end RicciGeometry
