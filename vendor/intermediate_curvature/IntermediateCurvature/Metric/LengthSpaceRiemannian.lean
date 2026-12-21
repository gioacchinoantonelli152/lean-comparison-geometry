module

public import IntermediateCurvature.Metric.HopfRinow
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Riemannian manifolds are length spaces

For a manifold `M` whose extended distance is the Riemannian one (`IsRiemannianManifold I M`,
i.e. `edist = riemannianEDist I`, the infimum of the lengths `pathELength` of `C¹` paths):

* `eVariationOn_le_pathELength` : the metric length (total variation) of a `C¹` curve is at most
  its Riemannian length;
* `isLengthSpace_of_isRiemannianManifold` : `M` is a length space;
* Hopf–Rinow consequences for a connected, complete Riemannian manifold modelled on a locally
  compact space (e.g. `EuclideanSpace ℝ (Fin n)`): closed balls of finite radius are compact
  (`isCompact_closedEBall_of_isRiemannianManifold`) and any two points are joined by a
  unit-speed metric shortest path (`exists_shortestPath_of_isRiemannianManifold`).
-/

@[expose] public section

open Set Manifold Bundle
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The metric length of a `C¹` curve is at most its Riemannian length. -/
theorem eVariationOn_le_pathELength [IsRiemannianManifold I M] {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    eVariationOn γ (Icc a b) ≤ pathELength I γ a b := by
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, hus⟩ := p
  have hterm : ∀ i ∈ Finset.range n,
      edist (γ (u (i + 1))) (γ (u i)) ≤ pathELength I γ (u i) (u (i + 1)) := by
    intro i _
    rw [edist_comm, IsRiemannianManifold.out (I := I)]
    exact riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc (hus i).1 (hus (i + 1)).2)) rfl rfl (hu (Nat.le_succ i))
  have htel : ∀ k, ∑ i ∈ Finset.range k, pathELength I γ (u i) (u (i + 1)) ≤
      pathELength I γ (u 0) (u k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← pathELength_add (hu (Nat.zero_le k)) (hu (Nat.le_succ k))]
      exact add_le_add_left ih _
  calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      ≤ ∑ i ∈ Finset.range n, pathELength I γ (u i) (u (i + 1)) := Finset.sum_le_sum hterm
    _ ≤ pathELength I γ (u 0) (u n) := htel n
    _ ≤ pathELength I γ a b := pathELength_mono (hus 0).1 (hus n).2

variable (I M) in
/-- A Riemannian manifold (`edist = riemannianEDist`) is a length space. -/
theorem isLengthSpace_of_isRiemannianManifold [IsRiemannianManifold I M] : IsLengthSpace M := by
  refine IsLengthSpace.of_forall_exists_lt fun x y r hr => ?_
  rw [IsRiemannianManifold.out (I := I)] at hr
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  exact ⟨γ, hγ.continuousOn, h0, h1, (eVariationOn_le_pathELength hγ).trans_lt hlen⟩

variable (I) in
/-- Hopf–Rinow (properness) for a connected, complete Riemannian manifold modelled on a locally
compact space: closed balls of finite radius are compact. -/
theorem isCompact_closedEBall_of_isRiemannianManifold [LocallyCompactSpace H]
    [IsRiemannianManifold I M] [ConnectedSpace M] [CompleteSpace M] (x : M) {r : ℝ≥0∞}
    (hr : r ≠ ⊤) : IsCompact (Metric.closedEBall x r) := by
  have := ChartedSpace.locallyCompactSpace H M
  exact (isLengthSpace_of_isRiemannianManifold I M).isCompact_closedEBall x hr

variable (I) in
/-- Hopf–Rinow (shortest paths) for a connected, complete Riemannian manifold modelled on a
locally compact space: any two points `x, y` are joined by an isometric embedding of
`[0, d(x,y)]` (a metric shortest path). -/
theorem exists_shortestPath_of_isRiemannianManifold {M : Type*} [EMetricSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace H]
    [IsRiemannianManifold I M] [ConnectedSpace M] [CompleteSpace M] (x y : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ (edist x y).toReal = y ∧
      ∀ s ∈ Icc 0 (edist x y).toReal, ∀ t ∈ Icc 0 (edist x y).toReal,
        edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  have := ChartedSpace.locallyCompactSpace H M
  exact (isLengthSpace_of_isRiemannianManifold I M).exists_shortestPath_edist x y

end IntermediateCurvature
