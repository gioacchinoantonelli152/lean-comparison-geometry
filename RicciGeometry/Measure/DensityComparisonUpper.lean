module

public import RicciGeometry.Measure.Hausdorff

/-!
# Crude upper bound `ν ≤ 2ⁿ C Hⁿ` from small-ball bounds

On a metric space with a Borel measure `ν`: if `ν (B_r(z)) ≤ C ω_n rⁿ` for all `z` and all
`r ∈ (0, r₀)`, then `ν A ≤ 2ⁿ C Hⁿ(A)` for every set `A`, where `Hⁿ = hausdorffMeasureNotes n` is
the normalized Hausdorff measure of the lecture notes (Definition 6.1). Every set `E` of diameter
`d < r₀` lies in a ball of radius `d' > d` around any of its points, so `ν E ≤ C ω_n dⁿ =
2ⁿ C · (ω_n 2⁻ⁿ dⁿ)`; the constant `2ⁿ` is exactly what the notes' normalization produces.
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

namespace RicciGeometry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A set `E` of diameter `< r₀` has `ν E ≤ C ω_n diam(E)ⁿ` if `ν (B_r(z)) ≤ C ω_n rⁿ` for all `z`
and `r ∈ (0, r₀)`. -/
theorem measure_le_ofReal_mul_ediam_rpow (ν : Measure X) {n C r₀ : ℝ} (hn : 0 < n)
    (h : ∀ z : X, ∀ r ∈ Ioo (0 : ℝ) r₀, ν (ball z r) ≤ ENNReal.ofReal (C * unitBallVolume n * r ^ n))
    {E : Set X} (hE : ediam E < ENNReal.ofReal r₀) :
    ν E ≤ ENNReal.ofReal (C * unitBallVolume n) * ediam E ^ n := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  have hfin : ediam E ≠ ⊤ := hE.ne_top
  set d : ℝ := (ediam E).toReal with hd
  have hdE : ediam E = ENNReal.ofReal d := (ENNReal.ofReal_toReal hfin).symm
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdr : d < r₀ := by
    rw [hdE] at hE
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0).1 hE
  have key : ∀ d' : ℝ, d < d' → d' < r₀ → ν E ≤ ENNReal.ofReal (C * unitBallVolume n * d' ^ n) := by
    intro d' h1 h2
    have hsub : E ⊆ ball e d' := by
      intro x hx
      rw [mem_ball, dist_comm]
      have : edist e x ≤ ediam E := edist_le_ediam_of_mem he hx
      have h3 : dist e x ≤ d := by
        rw [← ENNReal.ofReal_le_ofReal_iff hd0, ← hdE, ← edist_dist]; exact this
      linarith
    exact (measure_mono hsub).trans (h e d' ⟨hd0.trans_lt h1, h2⟩)
  have hcont : Tendsto (fun d' : ℝ => ENNReal.ofReal (C * unitBallVolume n * d' ^ n))
      (𝓝[>] d) (𝓝 (ENNReal.ofReal (C * unitBallVolume n * d ^ n))) := by
    have : ContinuousAt (fun d' : ℝ => ENNReal.ofReal (C * unitBallVolume n * d' ^ n)) d :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul (Real.continuousAt_rpow_const d n (Or.inr hn.le)))
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ d' in 𝓝[>] d, ν E ≤ ENNReal.ofReal (C * unitBallVolume n * d' ^ n) := by
    have : Ioo d r₀ ∈ 𝓝[>] d := Ioo_mem_nhdsGT hdr
    filter_upwards [this] with d' hd' using key d' hd'.1 hd'.2
  have := ge_of_tendsto hcont hev
  calc ν E ≤ ENNReal.ofReal (C * unitBallVolume n * d ^ n) := this
    _ = ENNReal.ofReal (C * unitBallVolume n) * ediam E ^ n := by
      rw [ENNReal.ofReal_mul' (Real.rpow_nonneg hd0 n), hdE,
        ENNReal.ofReal_rpow_of_nonneg hd0 hn.le]

/-- **Crude upper bound.** If `ν (B_r(z)) ≤ C ω_n rⁿ` for all `z` and all `r ∈ (0, r₀)`
(`n > 0`, `r₀ > 0`), then `ν A ≤ 2ⁿ C · Hⁿ(A)` for every set `A`, with `Hⁿ = hausdorffMeasureNotes n`
(the normalization `ω_n 2⁻ⁿ`; the constant `2ⁿ` is the true one). -/
theorem measure_le_two_pow_mul_hausdorffMeasureNotes (ν : Measure X) {n C r₀ : ℝ} (hn : 0 < n)
    (hC : 0 < C) (hr₀ : 0 < r₀)
    (h : ∀ z : X, ∀ r ∈ Ioo (0 : ℝ) r₀, ν (ball z r) ≤ ENNReal.ofReal (C * unitBallVolume n * r ^ n))
    (A : Set X) :
    ν A ≤ ENNReal.ofReal (2 ^ n * C) * hausdorffMeasureNotes n A := by
  rw [hausdorffMeasureNotes_apply hn]
  refine le_trans ?_ (mul_le_mul' le_rfl
    (le_iSup₂_of_le r₀ hr₀ le_rfl : hausdorffContentNotes n r₀ A ≤ hausdorffOuterNotes n A))
  have hK0 : ENNReal.ofReal (2 ^ n * C) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos two_pos n) hC)).ne'
  rw [hausdorffContentNotes, ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top]
  refine le_iInf fun E => ?_
  rw [ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hA => ?_
  rw [ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hE => ?_
  calc ν A ≤ ν (⋃ i, E i) := measure_mono hA
    _ ≤ ∑' i, ν (E i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (C * unitBallVolume n) * ediam (E i) ^ n :=
        ENNReal.tsum_le_tsum fun i => measure_le_ofReal_mul_ediam_rpow ν hn h (hE i)
    _ = ENNReal.ofReal (2 ^ n * C) * (ENNReal.ofReal (hausdorffNormalization n) *
          ∑' i, ediam (E i) ^ n) := by
      rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul'
        (hausdorffNormalization_pos hn.le).le]
      congr 2
      unfold hausdorffNormalization
      rw [Real.rpow_neg two_pos.le]
      have : (2:ℝ) ^ n ≠ 0 := (Real.rpow_pos_of_pos two_pos n).ne'
      field_simp

end RicciGeometry
