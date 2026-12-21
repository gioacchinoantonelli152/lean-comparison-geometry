module

public import RicciGeometry.Covering.UniversalCoverSimplyConnectedAux
public import RicciGeometry.Covering.RiemannianCover
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Universal cover: the total space is simply connected

For `D : UCData M` with `M` path connected and locally path connected, the total space of the bundle
core `D.core x₀` (fibre `π₁(M, x₀)`) is path connected (`core_pathConnectedSpace`) and simply connected
(`core_simplyConnectedSpace`).  Corollary for manifolds: `chartCoverCore_simplyConnectedSpace` and
`chartCoverCore_isCoveringMap`.

Proof: path connectedness by lifting a path from any point to the fibre over `x₀` and transitivity of
the monodromy action on that fibre; simple connectivity: a loop in the total space projects to a loop
whose monodromy fixes the base point of the lift, hence is trivial by freeness, and the covering map
is injective on classes of paths (`IsCoveringMap.injective_path_homotopic_map`).
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle
open scoped unitInterval

namespace RicciGeometry

universe u

namespace UCData

variable {M : Type u} [TopologicalSpace M] (D : UCData M) [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] (x₀ : M)

/-- The total space of the universal cover bundle is path connected. -/
theorem core_pathConnectedSpace : PathConnectedSpace (D.core x₀).TotalSpace := by
  have cov := D.core_isCoveringMap x₀
  have key : ∀ z : (D.core x₀).TotalSpace, Joined (D.fibreIdent x₀ 1 : (D.core x₀).TotalSpace) z := by
    intro z
    set δ : Path.Homotopic.Quotient z.proj x₀ :=
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z.proj x₀)
    have h1 := cov.joined_monodromy δ ⟨z, rfl⟩
    obtain ⟨g, hg⟩ := fibreIdent_surjective (D := D) (cov.monodromy δ ⟨z, rfl⟩)
    have h2 : Joined (D.fibreIdent x₀ 1 : (D.core x₀).TotalSpace)
        (D.fibreIdent x₀ g : (D.core x₀).TotalSpace) := by
      have := cov.joined_monodromy (FundamentalGroup.toPath g) (D.fibreIdent x₀ 1)
      rwa [monodromy_toPath_fibreIdent, mul_one] at this
    rw [hg] at h2
    exact h2.trans h1.symm
  exact ⟨⟨D.fibreIdent x₀ 1⟩, fun a b => (key a).symm.trans (key b)⟩

/-- **The total space of the universal cover bundle is simply connected.** -/
theorem core_simplyConnectedSpace : SimplyConnectedSpace (D.core x₀).TotalSpace := by
  have cov := D.core_isCoveringMap x₀
  have := D.core_pathConnectedSpace x₀
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨this, fun z γ => ?_⟩
  rw [← Path.Homotopic.Quotient.eq]
  apply cov.injective_path_homotopic_map z z
  show (Path.Homotopic.Quotient.mk γ).map ⟨_, cov.continuous⟩ =
    (Path.Homotopic.Quotient.mk (Path.refl z)).map ⟨_, cov.continuous⟩
  have h := eq_refl_of_monodromy_eq_of_proj (D := D) (x₀ := x₀)
    ((Path.Homotopic.Quotient.mk γ).map ⟨_, cov.continuous⟩) ⟨z, rfl⟩
    (cov.monodromy_map (Path.Homotopic.Quotient.mk γ))
  rw [h, ← Path.Homotopic.Quotient.mk_map]
  rfl

end UCData

section Chart

variable {n : ℕ} (N : Type u) [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (x₀ : N)

omit [T2Space N] in
/-- For a connected manifold `N` modelled on `𝔼 n`, the total space of `chartCoverCore (𝔼 n) N x₀`
is simply connected. -/
theorem chartCoverCore_simplyConnectedSpace :
    haveI := locallyPathConnectedSpace_of_euclidean (n := n) N
    haveI := PathConnectedSpace.of_locallyPathConnectedSpace (X := N)
    SimplyConnectedSpace (chartCoverCore (EuclideanSpace ℝ (Fin n)) N x₀).TotalSpace := by
  let := locallyPathConnectedSpace_of_euclidean (n := n) N
  let := PathConnectedSpace.of_locallyPathConnectedSpace (X := N)
  exact (UCData.ofChartedSpace (EuclideanSpace ℝ (Fin n)) N).core_simplyConnectedSpace x₀

omit [T2Space N] in
/-- The projection of `chartCoverCore (𝔼 n) N x₀` is a covering map. -/
theorem chartCoverCore_isCoveringMap :
    haveI := locallyPathConnectedSpace_of_euclidean (n := n) N
    haveI := PathConnectedSpace.of_locallyPathConnectedSpace (X := N)
    IsCoveringMap (chartCoverCore (EuclideanSpace ℝ (Fin n)) N x₀).proj := by
  let := locallyPathConnectedSpace_of_euclidean (n := n) N
  let := PathConnectedSpace.of_locallyPathConnectedSpace (X := N)
  exact (UCData.ofChartedSpace (EuclideanSpace ℝ (Fin n)) N).core_isCoveringMap x₀

/-- The total space of `chartCoverCore (𝔼 n) N x₀` is Hausdorff and nonempty. -/
theorem chartCoverCore_t2_nonempty :
    haveI := locallyPathConnectedSpace_of_euclidean (n := n) N
    haveI := PathConnectedSpace.of_locallyPathConnectedSpace (X := N)
    T2Space (chartCoverCore (EuclideanSpace ℝ (Fin n)) N x₀).TotalSpace ∧
      Nonempty (chartCoverCore (EuclideanSpace ℝ (Fin n)) N x₀).TotalSpace := by
  let := locallyPathConnectedSpace_of_euclidean (n := n) N
  let := PathConnectedSpace.of_locallyPathConnectedSpace (X := N)
  exact ⟨(UCData.ofChartedSpace (EuclideanSpace ℝ (Fin n)) N).core_t2Space x₀,
    (UCData.ofChartedSpace (EuclideanSpace ℝ (Fin n)) N).core_nonempty x₀⟩

end Chart

end RicciGeometry
