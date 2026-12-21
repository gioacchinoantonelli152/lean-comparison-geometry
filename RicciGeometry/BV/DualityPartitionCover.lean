module

public import RicciGeometry.Analysis.WeakSobolev
public import RicciGeometry.BV.Lsc

/-!
# Locally finite patches and partitions of unity

For a closed `s` inside an open `A` of a connected
manifold, `exists_locallyFinite_patches` provides a countable locally finite family of open patches
`W a` covering `s`, with compact closure inside `A`, inside the domain of the preferred chart at
`c a ∈ s`, and inside the metric ball of radius `1/2` around `c a`. The remaining lemmas are
bookkeeping for a smooth partition of unity subordinate to such a family and for the weights
`ε 2^{-(m+1)}`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Cover

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [ConnectedSpace M]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
/-- **Locally finite patches** covering a closed set `s ⊆ A`. -/
theorem exists_locallyFinite_patches {A s : Set M} (hA : IsOpen A) (hs : IsClosed s) (hsA : s ⊆ A) :
    ∃ (α : Type u) (c : α → M) (W : α → Set M), (∀ a, c a ∈ s) ∧ (∀ a, IsOpen (W a)) ∧
      (∀ a, c a ∈ W a) ∧ (∀ a, IsCompact (closure (W a))) ∧
      (∀ a, closure (W a) ⊆ (chartAt (𝔼 n) (c a)).source) ∧ (∀ a, closure (W a) ⊆ A) ∧
      (∀ a, W a ⊆ Metric.eball (c a) (1 / 2)) ∧ s ⊆ (⋃ a, W a) ∧ LocallyFinite W ∧ Countable α := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hB : ∀ x ∈ s, (𝓝 x).HasBasis
      (fun S : Set M ↦ IsOpen S ∧ x ∈ S ∧ IsCompact (closure S) ∧
        closure S ⊆ A ∩ (chartAt (𝔼 n) x).source ∩ Metric.eball x (1 / 2)) (fun S ↦ S) := by
    intro x hx
    refine ⟨fun t ↦ ⟨fun ht ↦ ?_, ?_⟩⟩
    swap
    · rintro ⟨S, ⟨hSo, hxS, -, -⟩, hSt⟩
      exact Filter.mem_of_superset (hSo.mem_nhds hxS) hSt
    have hN : A ∩ (chartAt (𝔼 n) x).source ∩ Metric.eball x (1 / 2) ∩ t ∈ 𝓝 x := by
      refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hA.mem_nhds (hsA hx))
        ((chartAt (𝔼 n) x).open_source.mem_nhds (mem_chart_source _ x))) ?_) ht
      exact Metric.isOpen_eball.mem_nhds (by simp)
    obtain ⟨K, hK, hKN⟩ := (compact_basis_nhds x).mem_iff.1 hN
    have hcl : closure (interior K) ⊆ K :=
      (closure_mono interior_subset).trans (hK.2.isClosed.closure_eq.le)
    refine ⟨interior K, ⟨isOpen_interior, mem_interior_iff_mem_nhds.2 hK.1,
      hK.2.of_isClosed_subset isClosed_closure hcl,
      hcl.trans (hKN.trans inter_subset_left)⟩, interior_subset.trans (hKN.trans inter_subset_right)⟩
  obtain ⟨α, c, W, hp, hcov, hlf⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set
    (ι := fun _ ↦ Set M) (p := fun x S ↦ IsOpen S ∧ x ∈ S ∧ IsCompact (closure S) ∧
        closure S ⊆ A ∩ (chartAt (𝔼 n) x).source ∩ Metric.eball x (1 / 2))
    (B := fun _ S ↦ S) hs hB
  have hne : ∀ a, (W a).Nonempty := fun a ↦ ⟨c a, (hp a).2.2.1⟩
  refine ⟨α, c, W, fun a ↦ (hp a).1, fun a ↦ (hp a).2.1, fun a ↦ (hp a).2.2.1,
    fun a ↦ (hp a).2.2.2.1, fun a ↦ ((hp a).2.2.2.2.trans inter_subset_left).trans inter_subset_right,
    fun a ↦ ((hp a).2.2.2.2.trans inter_subset_left).trans inter_subset_left,
    fun a ↦ subset_closure.trans ((hp a).2.2.2.2.trans inter_subset_right), hcov, hlf, ?_⟩
  exact countable_univ_iff.1 (hlf.countable_univ hne)

end Cover

section Weights

/-- The weights `ε 2^{-(m+1)}`: positive, summing to `ε`. -/
theorem summable_weights (ε : ℝ) : Summable fun m : ℕ ↦ ε * (1 / 2) ^ (m + 1) := by
  have : ∀ m : ℕ, ε * (1 / 2) ^ (m + 1) = (ε / 2) * (1 / 2) ^ m := fun m ↦ by ring
  simp_rw [this]
  exact summable_geometric_two.mul_left (ε / 2)

theorem tsum_weights (ε : ℝ) : ∑' m : ℕ, ε * (1 / 2) ^ (m + 1) = ε := by
  have : ∀ m : ℕ, ε * (1 / 2) ^ (m + 1) = (ε / 2) * (1 / 2) ^ m := fun m ↦ by ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_two]
  ring

end Weights

end RicciGeometry
