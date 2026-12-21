module

public import RicciGeometry.Comparison.LimitGoodPoints
public import RicciGeometry.Measure.DensityComparison

/-!
# From `ν`-null to `Hⁿ`-null

`hausdorffMeasureNotes_eq_zero_of_isBGMeasure`: for a measure `ν` on a proper metric space with the
Bishop–Gromov package `IsBGMeasure n ν x` (`1 ≤ n`), every `ν`-null set is `Hⁿ`-null,
`Hⁿ = hausdorffMeasureNotes n`. On `S ∩ B_D(x)` the noncollapsing lower bound
`ν(B̄_r(y)) ≥ c rⁿ` (`IsBGMeasure.lower`) and the density lemma
(`hausdorffMeasureNotes_le_of_forall_frequently_measure_closedBall_ge`) give
`c ω_n⁻¹ Hⁿ(S ∩ B_D(x)) ≤ ν(V)` for every open `V ⊇ S ∩ B_D(x)`; outer regularity of the locally
finite measure `ν` makes `ν(V)` arbitrarily small, and `S = ⋃_D S ∩ B_D(x)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

universe v

namespace RicciGeometry

open IntermediateCurvature

/-- **J3.** Under the Bishop–Gromov package, `ν`-null sets are `Hⁿ`-null. -/
theorem hausdorffMeasureNotes_eq_zero_of_isBGMeasure {X : Type v} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} (hn : 1 ≤ n) {ν : Measure X} {x : X}
    (hν : IsBGMeasure n ν x) {S : Set X} (hS : ν S = 0) :
    (hausdorffMeasureNotes (n : ℝ) : Measure X) S = 0 := by
  have := hν.isLocallyFiniteMeasure
  have hS' : S ⊆ ⋃ D : ℕ, S ∩ ball x D := fun y hy ↦ mem_iUnion.2
    ⟨⌈dist y x⌉₊ + 1, hy, by
      rw [mem_ball]; push_cast; linarith [Nat.le_ceil (dist y x)]⟩
  refine measure_mono_null hS' (measure_iUnion_null fun D ↦ ?_)
  set A := S ∩ ball x (D : ℝ) with hA
  have hA0 : ν A = 0 := measure_mono_null inter_subset_left hS
  obtain ⟨c, hc, hlow⟩ := hν.lower (D : ℝ)
  have hω : 0 < unitBallVolume (n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg n)
  set t : ℝ := c / unitBallVolume (n : ℝ) with ht_def
  have ht : 0 < t := div_pos hc hω
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ ε : ℝ≥0∞, 0 < ε →
      ENNReal.ofReal t * (hausdorffMeasureNotes (n : ℝ) : Measure X) A ≤ ε := by
    intro ε hε
    obtain ⟨V, hAV, hV, hVε⟩ := A.exists_isOpen_lt_of_lt ε (by rw [hA0]; exact hε)
    refine le_trans (hausdorffMeasureNotes_le_of_forall_frequently_measure_closedBall_ge ν hn0 ht
      hV hAV ?_) hVε.le
    intro y hy τ hτ
    have hr0 : 0 < min (τ / 2) 1 := lt_min (half_pos hτ) one_pos
    refine ⟨min (τ / 2) 1, ⟨hr0, (min_le_left _ _).trans_lt (half_lt_self hτ)⟩, ?_⟩
    have hy' : dist x y ≤ D := by
      have := mem_ball.1 hy.2
      rw [dist_comm]; exact this.le
    have h := hlow y hy' (min (τ / 2) 1) hr0 (min_le_right _ _)
    convert h using 2
    rw [Real.rpow_natCast, ht_def]
    field_simp
  have h0 : ENNReal.ofReal t * (hausdorffMeasureNotes (n : ℝ) : Measure X) A = 0 :=
    le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      simpa using key ε (by exact_mod_cast hε)) zero_le
  exact (mul_eq_zero.1 h0).resolve_left (by simp [ENNReal.ofReal_eq_zero, not_le.2 ht])

end RicciGeometry
