module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Uniform tightness from concentration near compact sets

Let `Z` be a complete separable metric space and `l i` finite Borel measures with uniformly small
tails outside the balls `ball z₀ k` which, inside `ball z₀ k`, concentrate (for `i` large) near the
compact sets `K k`.  Then the family `l i` is uniformly tight: `∀ η > 0, ∃ L compact, ∀ i, l i Lᶜ ≤ η`.
The compact set is the intersection of finite unions of balls (complete and totally bounded).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

@[expose] public section

namespace RicciGeometry
namespace MeasuredCompactness

variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z]

lemma exists_isCompact_measure_compl_le_of_finite (m : Measure Z) [IsFiniteMeasure m]
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ L : Set Z, IsCompact L ∧ m Lᶜ ≤ ε := by
  obtain ⟨L, hL, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := m)) ε hε
  exact ⟨L, hL, h m rfl⟩

/-- Uniform tightness from tails and concentration. -/
theorem exists_isCompact_forall_measure_compl_le
    (l : ℕ → Measure Z) [∀ i, IsFiniteMeasure (l i)] (z₀ : Z) (K : ℕ → Set Z)
    (hK : ∀ k, IsCompact (K k))
    (htail : ∀ η : ℝ≥0∞, 0 < η → ∃ k : ℕ, ∀ i, l i (ball z₀ (k : ℝ))ᶜ ≤ η)
    (hconc : ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ i in atTop, l i (ball z₀ (k : ℝ) \ cthickening ε (K k)) = 0)
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ L : Set Z, IsCompact L ∧ ∀ i, l i Lᶜ ≤ η := by
  obtain ⟨k, hk⟩ := htail (η / 2) (ENNReal.half_pos hη.ne')
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.half_pos hη.ne').ne' ℕ
  set δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hδ
  have hδpos : ∀ j, 0 < δ j := fun j => by simp only [hδ]; positivity
  have hN : ∀ j, ∃ N : ℕ, ∀ i ≥ N, l i (ball z₀ (k : ℝ) \ cthickening (δ j) (K k)) = 0 :=
    fun j => eventually_atTop.1 (hconc k (δ j) (hδpos j))
  choose N hN using hN
  have hC : ∀ i j, ∃ L : Set Z, IsCompact L ∧ l i Lᶜ ≤ (ε' j : ℝ≥0∞) := fun i j =>
    exists_isCompact_measure_compl_le_of_finite (l i) (by exact_mod_cast hε'pos j)
  choose Cc hCc hCcl using hC
  set T : ℕ → Set Z := fun j => K k ∪ ⋃ i ∈ Finset.range (N j), Cc i j with hT
  have hTc : ∀ j, IsCompact (T j) := fun j =>
    (hK k).union (Finset.isCompact_biUnion _ fun i _ => hCc i j)
  have hnet : ∀ j, ∃ t ⊆ T j, t.Finite ∧ T j ⊆ ⋃ x ∈ t, ball x (δ j) := fun j =>
    (hTc j).finite_cover_balls (hδpos j)
  choose t htT htfin htcov using hnet
  set L : ℕ → Set Z := fun j => ⋃ x ∈ t j, closedBall x (3 * δ j) with hL
  have hLclosed : ∀ j, IsClosed (L j) := fun j =>
    (htfin j).isClosed_biUnion fun x _ => isClosed_closedBall
  have hTsub : ∀ j, T j ⊆ L j := fun j p hp => by
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (htcov j hp)
    exact mem_iUnion₂.2 ⟨x, hx, (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith [hδpos j]))) hpx⟩
  have hthick : ∀ j, cthickening (δ j) (K k) ⊆ L j := fun j y hy => by
    rw [(hK k).cthickening_eq_biUnion_closedBall (hδpos j).le] at hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (htcov j (Or.inl hp))
    refine mem_iUnion₂.2 ⟨x, hx, ?_⟩
    rw [mem_closedBall] at hyp ⊢
    rw [mem_ball] at hpx
    linarith [dist_triangle y p x, hδpos j]
  have hkey : ∀ i j, l i (ball z₀ (k : ℝ) \ L j) ≤ ε' j := fun i j => by
    by_cases hi : N j ≤ i
    · rw [measure_mono_null (diff_subset_diff_right (hthick j)) (hN j i hi)]
      exact bot_le
    · have hi' : i ∈ Finset.range (N j) := Finset.mem_range.2 (not_le.1 hi)
      refine le_trans (measure_mono fun y hy => ?_) (hCcl i j)
      intro hyC
      exact hy.2 (hTsub j (Or.inr (mem_iUnion₂.2 ⟨i, hi', hyC⟩)))
  refine ⟨⋂ j, L j, ?_, fun i => ?_⟩
  · refine TotallyBounded.isCompact_of_isClosed ?_ (isClosed_iInter hLclosed)
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
    refine ⟨t j, htfin j, fun y hy => ?_⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (mem_iInter.1 hy j)
    exact mem_iUnion₂.2 ⟨x, hx, by
      rw [mem_ball]; rw [mem_closedBall] at hyx
      have : δ j < ε / 3 := hj
      linarith⟩
  · have hsub : (⋂ j, L j)ᶜ ⊆ (ball z₀ (k : ℝ))ᶜ ∪ ⋃ j, (ball z₀ (k : ℝ) \ L j) := by
      intro y hy
      rw [compl_iInter, mem_iUnion] at hy
      obtain ⟨j, hj⟩ := hy
      by_cases hyk : y ∈ ball z₀ (k : ℝ)
      · exact Or.inr (mem_iUnion.2 ⟨j, hyk, hj⟩)
      · exact Or.inl hyk
    calc l i (⋂ j, L j)ᶜ ≤ l i ((ball z₀ (k : ℝ))ᶜ ∪ ⋃ j, (ball z₀ (k : ℝ) \ L j)) :=
          measure_mono hsub
      _ ≤ l i (ball z₀ (k : ℝ))ᶜ + l i (⋃ j, (ball z₀ (k : ℝ) \ L j)) := measure_union_le _ _
      _ ≤ η / 2 + ∑' j, (ε' j : ℝ≥0∞) :=
          add_le_add (hk i) ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (hkey i)))
      _ ≤ η / 2 + η / 2 := add_le_add le_rfl hε'sum.le
      _ = η := ENNReal.add_halves η

end MeasuredCompactness
end RicciGeometry
