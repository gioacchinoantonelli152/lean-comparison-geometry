module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Pairwise.Lattice

public section
open Set Metric
namespace ReifenbergCheegerColding

/-- Every subset of a metric space has an internal strictly dense net with
non-strict separation. This keeps the source's endpoint conventions. -/
theorem exists_separated_net {X : Type*} [MetricSpace X]
    (S : Set X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : Set X, T ⊆ S ∧ T.Pairwise (fun x y => δ ≤ dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y < δ := by
  classical
  let P : Set (Set X) := {T | T ⊆ S ∧ T.Pairwise (fun x y => δ ≤ dist x y)}
  obtain ⟨T, hT, hmax⟩ := zorn_subset P (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun A hA => subset_sUnion_of_mem hA⟩
    constructor
    · exact sUnion_subset (fun A hA => (hc hA).1)
    · exact (Set.pairwise_sUnion hchain.directedOn).mpr (fun A hA => (hc hA).2))
  refine ⟨T, hT.1, hT.2, ?_⟩
  intro x hx
  by_contra! hfar
  have hpair : (insert x T).Pairwise (fun a b => δ ≤ dist a b) := by
    apply hT.2.insert
    intro y hy _
    exact ⟨hfar y hy, by simpa only [dist_comm] using hfar y hy⟩
  have hins : insert x T ∈ P := ⟨insert_subset hx hT.1, hpair⟩
  have hxT : x ∈ T := hmax hins (subset_insert x T) (mem_insert x T)
  have hzero := hfar x hxT
  rw [dist_self] at hzero
  exact (not_le_of_gt hδ) hzero

/-- A positively separated totally bounded set is finite. -/
theorem finite_of_totallyBounded_separated {X : Type*} [MetricSpace X]
    {S : Set X} (hS : TotallyBounded S) {δ : ℝ} (hδ : 0 < δ)
    (hsep : S.Pairwise (fun x y => δ ≤ dist x y)) : S.Finite := by
  obtain ⟨T, hTS, hTfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hS δ hδ
  apply hTfin.subset
  intro x hx
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ T, dist x y < δ := by
    simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using hcover hx
  have heq : x = y := by
    by_contra hne
    exact (not_lt_of_ge (hsep hx (hTS hy) hne)) hxy
  exact heq.symm ▸ hy

/-- A totally bounded set has finite internal nets with non-strict separation
and strict covering at the same radius. -/
theorem exists_finite_separated_net {X : Type*} [MetricSpace X]
    (S : Set X) (hS : TotallyBounded S) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : Set X, T ⊆ S ∧ T.Finite ∧
      T.Pairwise (fun x y => δ ≤ dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y < δ := by
  obtain ⟨T, hTS, hsep, hcover⟩ := exists_separated_net S δ hδ
  exact ⟨T, hTS, finite_of_totallyBounded_separated (hS.subset hTS) hδ hsep, hsep, hcover⟩

end ReifenbergCheegerColding
