module

public import RicciGeometry.Comparison.LimitVolumeBoundsPacking

/-!
# From packing to a finite `Hⁿ` measure

* `exists_finset_separated_cover` — a separated finite set of maximal cardinality is a cover;
* `hausdorffMeasure_lt_top_of_covers` — covers by `1/(k+1)`-balls with `card · (2/(k+1))ⁿ ≤ K`
  force `μH[n] A < ∞` (`hausdorffMeasure_le_liminf_sum`); note that this uses the *exponent* `n`:
  the cardinality bound `K ε⁻ⁿ` comes from the packing bound, not from `exists_finset_cover`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

universe u

namespace RicciGeometry

section Cover

variable {X : Type u} [MetricSpace X]

/-- A finite `ε`-separated subset of `A` of maximal cardinality is an `ε`-cover of `A`,
provided the cardinalities of such sets are bounded by `K`. -/
theorem exists_finset_separated_cover (A : Set X) {ε : ℝ} (hε : 0 ≤ ε) (K : ℝ)
    (hK : ∀ F : Finset X, ↑F ⊆ A → (∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → ε < dist y y') →
      (F.card : ℝ) ≤ K) :
    ∃ S : Finset X, ↑S ⊆ A ∧ A ⊆ ⋃ y ∈ S, closedBall y ε ∧ (S.card : ℝ) ≤ K := by
  classical
  let P : Finset X → Prop := fun F ↦ ↑F ⊆ A ∧ ∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → ε < dist y y'
  let N : Set ℕ := {k | ∃ F, P F ∧ F.card = k}
  have hN0 : N.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hNb : BddAbove N := by
    refine ⟨⌈K⌉₊, ?_⟩
    rintro k ⟨F, hF, rfl⟩
    exact_mod_cast (hK F hF.1 hF.2).trans (Nat.le_ceil K)
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem hN0 hNb
  have hmax : ∀ G, P G → G.card ≤ F.card := fun G hG ↦ hcard ▸ le_csSup hNb ⟨G, hG, rfl⟩
  refine ⟨F, hF.1, fun y hy ↦ ?_, hK F hF.1 hF.2⟩
  by_contra hcon
  have hfar : ∀ w ∈ F, ε < dist y w := fun w hw ↦ by
    by_contra h
    exact hcon (mem_iUnion₂.2 ⟨w, hw, by rw [mem_closedBall]; linarith [not_lt.1 h]⟩)
  have hyF : y ∉ F := fun h ↦ by have := hfar y h; rw [dist_self] at this; linarith
  have hP : P (insert y F) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert]; exact insert_subset hy hF.1
    · intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl huv
      · exact hfar v hv
      · rw [dist_comm]; exact hfar u hu
      · exact hF.2 u hu v hv huv
  have := hmax _ hP
  rw [Finset.card_insert_of_notMem hyF] at this
  omega

end Cover

section Hausdorff

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Finite Hausdorff measure from covers with bounded `Σ diamⁿ`.** -/
theorem hausdorffMeasure_lt_top_of_covers (n : ℕ) (A : Set X) (K : ℝ)
    (hcov : ∀ k : ℕ, ∃ S : Finset X, A ⊆ ⋃ y ∈ S, closedBall y (1 / ((k : ℝ) + 1)) ∧
      (S.card : ℝ) * (2 * (1 / ((k : ℝ) + 1))) ^ n ≤ K) :
    μH[(n : ℝ)] A < ⊤ := by
  choose S hS hK using hcov
  set e : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with he
  have he0 : ∀ k, 0 < e k := fun k ↦ by positivity
  have hdiam : ∀ k, ∀ y : X, ediam (closedBall y (e k)) ≤ ENNReal.ofReal (2 * e k) := by
    intro k y
    refine Metric.ediam_le_of_forall_dist_le fun u hu v hv ↦ ?_
    have h1 := mem_closedBall.1 hu
    have h2 := mem_closedBall.1 hv
    have := dist_triangle u y v
    rw [dist_comm y v] at this
    linarith
  have hr : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 * e k)) atTop (𝓝 0) := by
    have h0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have : Tendsto (fun k ↦ 2 * e k) atTop (𝓝 (2 * 0)) := h0.const_mul 2
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  have h := Measure.hausdorffMeasure_le_liminf_sum (X := X) (d := (n : ℝ)) (ι := fun k ↦ ↥(S k)) A
    (l := atTop) (fun k ↦ ENNReal.ofReal (2 * e k)) hr
    (fun k y ↦ closedBall (y : X) (e k)) (Filter.Eventually.of_forall fun k y ↦ hdiam k _)
    (Filter.Eventually.of_forall fun k ↦ by
      intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hS k hz)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hzy⟩)
  refine lt_of_le_of_lt h (lt_of_le_of_lt (liminf_le_of_frequently_le' (x := ENNReal.ofReal K)
    (Filter.Frequently.of_forall fun k ↦ ?_)) ENNReal.ofReal_lt_top)
  rw [Finset.sum_coe_sort (S k) fun y ↦ ediam (closedBall y (e k)) ^ (n : ℝ)]
  calc ∑ y ∈ S k, ediam (closedBall y (e k)) ^ (n : ℝ)
      ≤ ∑ _y ∈ S k, ENNReal.ofReal (2 * e k) ^ (n : ℝ) :=
        Finset.sum_le_sum fun y _ ↦ ENNReal.rpow_le_rpow (hdiam k y) (Nat.cast_nonneg n)
    _ = ENNReal.ofReal ((S k).card * (2 * e k) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (by linarith [he0 k]), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (hK k)

end Hausdorff

end RicciGeometry
