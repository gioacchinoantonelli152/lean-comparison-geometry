module

public import RicciGeometry.Splitting.CGCorollary1217
public import RicciGeometry.Metric.RayLine
public import RicciGeometry.Covering.CoverComplete
public import RicciGeometry.Covering.DeckIsometry
public import RicciGeometry.Covering.LocalIsometryCurvature
public import RicciGeometry.Covering.FundamentalGroupFinite

/-!
# Corollary 12.17 (B) (lecture notes pp. 68-69)

Printed: "If `M` is compact, then `π₁(M)` is finite."  Proof: a Riemannian universal
cover `M'` is complete with `Ric ≥ 0` and `Ric > 0` at a lift of `p`.  If `M'` were noncompact, a ray
and the deck group (compact fundamental set) give a line (`exists_isLine_of_isRay_cocompact`),
contradicting `corollary_12_17_a` on `M'`.  So `M'` is compact, the fibre is finite and `π₁` injects
into it.

* `corollary_12_17_b_of_cover`: the supporting form with a Riemannian universal cover given.
* `RiemannianUniversalCoverInput`: theorem-shaped existence input.
* `corollary_12_17_b`: the printed form, conditional on that input.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M']

section

/-- **Corollary 12.17 (B), supporting form** with a Riemannian universal cover given. -/
theorem corollary_12_17_b_of_cover [CompactSpace M] [ConnectedSpace M] (hRic : RicciGE n M 0)
    (p : M)
    (hp : ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) p),
      v ≠ 0 → 0 < ∑ i, ⟪riemannCurvature p v (e i) (e i), v⟫)
    [SimplyConnectedSpace M'] {pr : M' → M} (hpr : IsRiemannianCover (n := n) pr) (x : M) :
    Finite (FundamentalGroup M x) := by
  have hsm : Function.Surjective pr := hpr.surjective
  have : CompleteSpace M := inferInstance
  have : CompleteSpace M' := hpr.completeSpace
  have hsm' : CMDiff ∞ pr := hpr.isLocalDiffeomorph.contMDiff
  have hRic' : RicciGE n M' 0 := LocalIsometry.ricciGE_of_inner_mfderiv hpr.inner_mfderiv hsm' hRic
  obtain ⟨x₀, rfl⟩ := hsm p
  have hp' := LocalIsometry.ricciPos_of_inner_mfderiv hpr.inner_mfderiv hsm' x₀ hp
  have hcompact : CompactSpace M' := by
    by_contra hnc
    have hnc' : ¬ CompactSpace (MetricOf M') := hnc
    have : ProperSpace (MetricOf M') := properSpace_metricOf 𝓘(ℝ, 𝔼 n) M'
    have hgeo : IsGeodesicSpace (MetricOf M') :=
      (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 n) M').exists_shortestPath
    obtain ⟨γ, -, hγ⟩ := exists_isRay_of_not_compactSpace hgeo hnc' (toMetricOf x₀)
    obtain ⟨K, hKc, hK⟩ := hpr.exists_isCompact_surjOn_of_connected
    let G : Set (MetricOf M' ≃ᵢ MetricOf M') := {T | ∀ y : MetricOf M', pr (T y) = pr y}
    have hG : ∀ y : MetricOf M', ∃ g ∈ G, g y ∈ (K : Set (MetricOf M')) := fun y ↦ by
      obtain ⟨z, hz, hzy⟩ := hK (pr y)
      obtain ⟨T, hT, hTy⟩ := hpr.exists_deck_isometryEquiv (e₁ := y) (e₂ := z) hzy.symm
      exact ⟨T, hT, hTy ▸ hz⟩
    obtain ⟨η, hη, -⟩ := exists_isLine_of_isRay_cocompact (X := MetricOf M') (K := (K : Set (MetricOf M'))) hKc G hG hγ
    have hη' : IsGeodesicLine (n := n) (fun t ↦ ofMetricOf (η t)) := by
      rw [isGeodesicLine_iff]; exact hη
    exact corollary_12_17_a hRic' _ hp' ⟨_, hη'⟩
  have := hpr.isCoveringMap.finite_fiber_of_compactSpace x
  exact hpr.isCoveringMap.finite_fundamentalGroup_of_surjective hsm x

end

/-- **Theorem-shaped input** (to be discharged by group U): every connected Riemannian manifold has a
Riemannian universal cover. -/
def RiemannianUniversalCoverInput : Prop :=
  ∀ (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M],
    ∃ (M' : Type u) (_ : EMetricSpace M') (_ : ChartedSpace (𝔼 n) M')
      (_ : IsManifold 𝓘(ℝ, 𝔼 n) ∞ M')
      (_ : RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
        (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x))
      (_ : IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M') (_ : SimplyConnectedSpace M') (pr : M' → M),
      IsRiemannianCover (n := n) pr

/-- **Corollary 12.17 (B)** (printed form; conditional on `RiemannianUniversalCoverInput`): a compact
connected manifold with `Ric ≥ 0` and `Ric > 0` at one point has finite fundamental group. -/
theorem corollary_12_17_b (hU : RiemannianUniversalCoverInput.{u}) {n : ℕ} {M : Type u}
    [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompactSpace M] [ConnectedSpace M]
    (hRic : RicciGE n M 0) (p : M)
    (hp : ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) p),
      v ≠ 0 → 0 < ∑ i, ⟪riemannCurvature p v (e i) (e i), v⟫) (x : M) :
    Finite (FundamentalGroup M x) := by
  obtain ⟨M', _, _, _, _, _, _, _, pr, hpr⟩ := hU n M
  exact corollary_12_17_b_of_cover hRic p hp hpr x
