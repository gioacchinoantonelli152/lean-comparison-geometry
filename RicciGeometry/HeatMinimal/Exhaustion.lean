module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import IntermediateCurvature.Foundations.RiemannianVolumeCover

/-!
# Connected precompact exhaustions (topological part)

In a connected, locally connected, locally compact Hausdorff space every compact set lies in a
connected open set with compact closure (`exists_isConnected_isOpen_isCompact_closure_superset`),
and a σ-compact such space has an exhaustion `Ω_k` by connected open sets with
`closure Ω_k` compact and `closure Ω_k ⊆ Ω_{k+1}` (`exists_connected_exhaustion_of_topological`).
For a connected manifold this is `exists_connected_exhaustion`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- The property `P W`: open, connected, with compact closure. -/
def HmConnPrecompact (W : Set X) : Prop :=
  IsOpen W ∧ IsConnected W ∧ IsCompact (closure W)

theorem HmConnPrecompact.union {W V : Set X} (hW : HmConnPrecompact W) (hV : HmConnPrecompact V)
    (h : (W ∩ V).Nonempty) : HmConnPrecompact (W ∪ V) := by
  refine ⟨hW.1.union hV.1, ?_, ?_⟩
  · exact hW.2.1.union h hV.2.1
  · rw [closure_union]; exact hW.2.2.union hV.2.2

variable [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X]

theorem exists_hmConnPrecompact_mem (y : X) : ∃ W : Set X, HmConnPrecompact W ∧ y ∈ W := by
  obtain ⟨C, hC, hCc⟩ := exists_compact_mem_nhds y
  have hmem : interior C ∈ 𝓝 y := interior_mem_nhds.2 hCc
  set W := connectedComponentIn (interior C) y with hWdef
  have hWo : IsOpen W := isOpen_interior.connectedComponentIn
  have hyW : y ∈ W := mem_connectedComponentIn (mem_of_mem_nhds hmem)
  have hWc : IsConnected W := isConnected_connectedComponentIn_iff.2 (mem_of_mem_nhds hmem)
  refine ⟨W, ⟨hWo, hWc, ?_⟩, hyW⟩
  refine hC.of_isClosed_subset isClosed_closure ?_
  exact closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) hC.isClosed

variable [ConnectedSpace X]

theorem exists_hmConnPrecompact_mem_mem (x₀ y : X) :
    ∃ W : Set X, HmConnPrecompact W ∧ x₀ ∈ W ∧ y ∈ W := by
  set A : Set X := {y | ∃ W : Set X, HmConnPrecompact W ∧ x₀ ∈ W ∧ y ∈ W} with hA
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨W, hW, hx, hz⟩ ↦ ?_
    exact Filter.mem_of_superset (hW.1.mem_nhds hz) fun w hw ↦ ⟨W, hW, hx, hw⟩
  have hAc : IsClosed A := by
    refine isClosed_iff_clusterPt.2 fun z hz ↦ ?_
    obtain ⟨V, hV, hzV⟩ := exists_hmConnPrecompact_mem z
    obtain ⟨w, hwV, hwA⟩ := (mem_closure_iff_clusterPt.2 hz |> mem_closure_iff.1) V hV.1 hzV
    obtain ⟨W, hW, hx, hw⟩ := hwA
    exact ⟨W ∪ V, hW.union hV ⟨w, hw, hwV⟩, Or.inl hx, Or.inr hzV⟩
  have hne : A.Nonempty := by
    obtain ⟨W, hW, hx⟩ := exists_hmConnPrecompact_mem x₀
    exact ⟨x₀, W, hW, hx, hx⟩
  have : A = univ := (isClopen_iff.1 ⟨hAc, hAo⟩).resolve_left hne.ne_empty
  have hy : y ∈ A := this ▸ mem_univ y
  exact hy

/-- Every compact set of a connected, locally connected, locally compact Hausdorff space lies in a
connected open set with compact closure. -/
theorem exists_isConnected_isOpen_isCompact_closure_superset {K : Set X} (hK : IsCompact K) :
    ∃ W : Set X, HmConnPrecompact W ∧ K ⊆ W := by
  classical
  have x₀ : X := Classical.arbitrary X
  choose W hW hx₀ hyW using exists_hmConnPrecompact_mem_mem (X := X) (Classical.arbitrary X)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W (fun y ↦ (hW y).1) fun y _ ↦ mem_iUnion.2 ⟨y, hyW y⟩
  have key : ∀ s : Finset X, HmConnPrecompact (W (Classical.arbitrary X) ∪ ⋃ i ∈ s, W i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hW (Classical.arbitrary X)
    | insert a s _ ih =>
      have h2 : W (Classical.arbitrary X) ∪ ⋃ i ∈ insert a s, W i =
          (W (Classical.arbitrary X) ∪ ⋃ i ∈ s, W i) ∪ W a := by
        ext z; simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union, mem_iUnion]
        constructor
        · rintro (h | h | ⟨i, hi, h⟩)
          exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr ⟨i, hi, h⟩)]
        · rintro ((h | ⟨i, hi, h⟩) | h)
          exacts [Or.inl h, Or.inr (Or.inr ⟨i, hi, h⟩), Or.inr (Or.inl h)]
      rw [h2]
      exact ih.union (hW a) ⟨Classical.arbitrary X, Or.inl (hx₀ _), hx₀ a⟩
  exact ⟨_, key t, ht.trans (subset_union_right)⟩

variable [SigmaCompactSpace X]

theorem exists_connected_exhaustion_of_topological :
    ∃ Ω : ℕ → Set X, (∀ k, IsOpen (Ω k) ∧ IsConnected (Ω k) ∧ IsCompact (closure (Ω k)) ∧
      closure (Ω k) ⊆ Ω (k + 1)) ∧ ∀ K, IsCompact K → ∃ k, K ⊆ Ω k := by
  classical
  have hex : ∀ K : Set X, ∃ W : Set X, IsCompact K → HmConnPrecompact W ∧ K ⊆ W := by
    intro K
    by_cases hK : IsCompact K
    · obtain ⟨W, hW⟩ := exists_isConnected_isOpen_isCompact_closure_superset hK
      exact ⟨W, fun _ ↦ hW⟩
    · exact ⟨∅, fun h ↦ absurd h hK⟩
  choose g hg using hex
  let KK := CompactExhaustion.choice X
  let Ω : ℕ → Set X := fun k ↦ Nat.rec (g (KK 0)) (fun k Ωk ↦ g (closure Ωk ∪ KK (k + 1))) k
  have hΩ0 : Ω 0 = g (KK 0) := rfl
  have hΩs : ∀ k, Ω (k + 1) = g (closure (Ω k) ∪ KK (k + 1)) := fun k ↦ rfl
  have hP : ∀ k, HmConnPrecompact (Ω k) ∧ KK k ⊆ Ω k := by
    intro k
    induction k with
    | zero => rw [hΩ0]; exact hg _ (KK.isCompact 0)
    | succ k ih =>
      rw [hΩs]
      have h := hg _ (ih.1.2.2.union (KK.isCompact (k + 1)))
      exact ⟨h.1, h.2.trans' subset_union_right⟩
  refine ⟨Ω, fun k ↦ ⟨(hP k).1.1, (hP k).1.2.1, (hP k).1.2.2, ?_⟩, fun K hK ↦ ?_⟩
  · rw [hΩs]
    exact (hg _ ((hP k).1.2.2.union (KK.isCompact _))).2.trans' subset_union_left
  · obtain ⟨j, hj⟩ := KK.exists_superset_of_isCompact hK
    exact ⟨j, hj.trans (hP j).2⟩

end Topological

section Manifold

universe u


/-- **Connected exhaustion (topological part).**  A connected `n`-manifold which is an extended metric space has
an exhaustion by connected open sets with compact closures, `closure (Ω k) ⊆ Ω (k + 1)`, such that
every compact set lies in some `Ω k`. -/
theorem exists_connected_exhaustion (n : ℕ) {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [ConnectedSpace M] :
    ∃ Ω : ℕ → Set M, (∀ k, IsOpen (Ω k) ∧ IsConnected (Ω k) ∧ IsCompact (closure (Ω k)) ∧
      closure (Ω k) ⊆ Ω (k + 1)) ∧ ∀ K, IsCompact K → ∃ k, K ⊆ Ω k := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : LocallyConnectedSpace (𝔼 n) := inferInstance
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (𝔼 n) M
  have : SigmaCompactSpace M := IntermediateCurvature.sigmaCompactSpace_of_connected M
  exact exists_connected_exhaustion_of_topological

end Manifold

end RicciGeometry
