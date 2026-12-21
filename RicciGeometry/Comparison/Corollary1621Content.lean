module

public import RicciGeometry.Measure.Hausdorff

/-!
# Upper comparison with `Hⁿ` from a bound on small subsets

`measure_le_ofReal_mul_hausdorffMeasureNotes_of_small`: if every subset `E ⊆ A` of diameter
`< r₀` has `ν E ≤ c ω_n 2⁻ⁿ (diam E)ⁿ`, then `ν A ≤ c Hⁿ(A)`, with `Hⁿ = hausdorffMeasureNotes n`
(lecture notes, Definition 6.1). Pure outer-measure statement, no measurability of `A`.
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

namespace RicciGeometry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Comparison with `Hⁿ` from a bound on small subsets.** -/
theorem measure_le_ofReal_mul_hausdorffMeasureNotes_of_small (ν : Measure X) {n c r₀ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hr₀ : 0 < r₀) {A : Set X}
    (h : ∀ E ⊆ A, ediam E < ENNReal.ofReal r₀ →
      ν E ≤ ENNReal.ofReal (c * hausdorffNormalization n) * ediam E ^ n) :
    ν A ≤ ENNReal.ofReal c * hausdorffMeasureNotes n A := by
  rw [hausdorffMeasureNotes_apply hn]
  refine le_trans ?_ (mul_le_mul' le_rfl
    (le_iSup₂_of_le r₀ hr₀ le_rfl : hausdorffContentNotes n r₀ A ≤ hausdorffOuterNotes n A))
  have hK0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [hausdorffContentNotes, ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top]
  refine le_iInf fun E => ?_
  rw [ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hA => ?_
  rw [ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hE => ?_
  have hsub : A ⊆ ⋃ i, (E i ∩ A) := fun y hy ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hA hy)
    exact mem_iUnion.2 ⟨i, hi, hy⟩
  calc ν A ≤ ν (⋃ i, (E i ∩ A)) := measure_mono hsub
    _ ≤ ∑' i, ν (E i ∩ A) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (c * hausdorffNormalization n) * ediam (E i) ^ n := by
        refine tsum_le_tsum fun i => ?_
        have hd : ediam (E i ∩ A) ≤ ediam (E i) := ediam_mono inter_subset_left
        refine (h _ inter_subset_right (lt_of_le_of_lt hd (hE i))).trans ?_
        exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hd hn.le)
    _ = ENNReal.ofReal c * (ENNReal.ofReal (hausdorffNormalization n) *
          ∑' i, ediam (E i) ^ n) := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul hc.le]

end RicciGeometry
