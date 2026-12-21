module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Countable chart covers of connected manifolds

A connected, weakly locally compact, paracompact Hausdorff space is σ-compact
(`sigmaCompactSpace_of_connected`). Consequently a connected (extended) metric space charted on
`EuclideanSpace ℝ (Fin n)` is second countable, and is covered by countably many chart sources
(`exists_seq_chartAt_source_cover`).
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace IntermediateCurvature

/-- A connected, weakly locally compact, paracompact Hausdorff space is σ-compact. -/
theorem sigmaCompactSpace_of_connected (X : Type*) [TopologicalSpace X] [ParacompactSpace X]
    [T2Space X] [WeaklyLocallyCompactSpace X] [ConnectedSpace X] : SigmaCompactSpace X := by
  classical
  choose K hKc hKn using fun x : X ↦ exists_compact_mem_nhds x
  obtain ⟨v, hvo, hvU, hvlf, hvK⟩ := precise_refinement (fun x ↦ interior (K x))
    (fun _ ↦ isOpen_interior)
    (iUnion_eq_univ_iff.2 fun x ↦ ⟨x, mem_interior_iff_mem_nhds.2 (hKn x)⟩)
  have hvc : ∀ i, IsCompact (closure (v i)) := fun i ↦
    (hKc i).closure_of_subset ((hvK i).trans interior_subset)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨i₀, hi₀⟩ := iUnion_eq_univ_iff.1 hvU x₀
  let F : ℕ → Set X := fun k ↦
    Nat.rec {i₀} (fun _ S ↦ {i | (v i ∩ ⋃ j ∈ S, closure (v j)).Nonempty}) k
  have hFsucc : ∀ k, F (k + 1) = {i | (v i ∩ ⋃ j ∈ F k, closure (v j)).Nonempty} :=
    fun _ ↦ rfl
  have hF : ∀ k, (F k).Finite := by
    intro k
    induction k with
    | zero => exact finite_singleton _
    | succ k ih =>
      rw [hFsucc]
      exact hvlf.finite_nonempty_inter_compact (ih.isCompact_biUnion fun j _ ↦ hvc j)
  set V := ⋃ k, ⋃ j ∈ F k, v j with hVdef
  have hVo : IsOpen V := isOpen_iUnion fun k ↦ isOpen_biUnion fun j _ ↦ hvo j
  have hVc : IsClosed V := by
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hvU x
    obtain ⟨y, hyi, hyV⟩ := mem_closure_iff.1 hx (v i) (hvo i) hi
    simp only [hVdef, mem_iUnion] at hyV
    obtain ⟨k, j, hj, hyj⟩ := hyV
    refine mem_iUnion.2 ⟨k + 1, mem_iUnion₂.2 ⟨i, ?_, hi⟩⟩
    rw [hFsucc]
    exact ⟨y, hyi, mem_iUnion₂.2 ⟨j, hj, subset_closure hyj⟩⟩
  have hV : V = univ :=
    IsClopen.eq_univ ⟨hVc, hVo⟩ ⟨x₀, mem_iUnion.2 ⟨0, mem_iUnion₂.2 ⟨i₀, rfl, hi₀⟩⟩⟩
  refine SigmaCompactSpace_iff_exists_compact_covering.2
    ⟨fun k ↦ ⋃ j ∈ F k, closure (v j), fun k ↦ (hF k).isCompact_biUnion fun j _ ↦ hvc j, ?_⟩
  refine eq_univ_of_univ_subset ?_
  rw [← hV]
  exact iUnion_mono fun k ↦ iUnion₂_mono fun j _ ↦ subset_closure

/-- A connected extended metric space charted on `EuclideanSpace ℝ (Fin n)` is covered by
countably many chart sources. -/
theorem exists_seq_chartAt_source_cover {n : ℕ} (M : Type*) [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] :
    ∃ s : ℕ → M, ⋃ k, (chartAt (EuclideanSpace ℝ (Fin n)) (s k)).source = univ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  obtain ⟨t, htc, hU⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : M ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun x ↦ chart_source_mem_nhds _ x)
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hne : t.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : x₀ ∈ ⋃ x ∈ t, (chartAt (EuclideanSpace ℝ (Fin n)) x).source := hU ▸ mem_univ x₀
    simp [h] at this
  obtain ⟨s, rfl⟩ := htc.exists_eq_range hne
  exact ⟨s, by simpa [biUnion_range] using hU⟩

end IntermediateCurvature
