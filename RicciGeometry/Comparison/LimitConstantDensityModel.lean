module

public import RicciGeometry.Comparison.LimitMeasureBGModel

/-!
# Scaling asymptotics of the model volume

With `V = volModel n (lvbK n)` and `n ≥ 1`:

* `tendsto_lvbVol_div_pow` — `V(s) / (ω_n sⁿ) → 1` as `s ↓ 0`;
* `tendsto_ofReal_lvbVol_div` — `V(c s) / V(d s) → (c/d)ⁿ` as `s ↓ 0` (for `c, d > 0`, in `ℝ≥0∞`);
* `tendsto_const_mul_nhdsGT` — `s ↦ c s` maps `𝓝[>] 0` to itself for `c > 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

namespace RicciGeometry

open IntermediateCurvature

theorem tendsto_const_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ ↦ c * s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun s : ℝ ↦ c * s) (𝓝 0) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id : Continuous fun s : ℝ ↦ c * s).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hc hs

theorem tendsto_lvbVol_div_pow {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun s : ℝ ↦ volModel n (lvbK n) s / (unitBallVolume n * s ^ n)) (𝓝[>] 0) (𝓝 1) := by
  have hω : 0 < (unitBallVolume n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg n)
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : 0 < s := hs
    refine lt_of_lt_of_le ha ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    exact unitBallVolume_mul_pow_le_lvbVol hn hs.le
  · obtain ⟨r₁, hr₁, h⟩ := exists_volModel_le_one_add hn (η := (b - 1) / 2) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hr₁] with s hs
    have hs0 : 0 < s := hs.1
    rw [div_lt_iff₀ (by positivity)]
    have := h s hs0 hs.2.le
    have hp : 0 < unitBallVolume n * s ^ n := by positivity
    nlinarith

theorem tendsto_lvbVol_div {n : ℕ} (hn : 1 ≤ n) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun s : ℝ ↦ volModel n (lvbK n) (c * s) / volModel n (lvbK n) (d * s)) (𝓝[>] 0)
      (𝓝 ((c / d) ^ n)) := by
  have hω : 0 < (unitBallVolume n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg n)
  have h1 := (tendsto_lvbVol_div_pow hn).comp (tendsto_const_mul_nhdsGT hc)
  have h2 := (tendsto_lvbVol_div_pow hn).comp (tendsto_const_mul_nhdsGT hd)
  have h3 := (h1.div h2 one_ne_zero).mul_const ((c / d) ^ n)
  rw [div_one, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  have hV : 0 < volModel n (lvbK n) (d * s) := lvbVol_pos hn (by positivity)
  simp only [Pi.div_apply, Function.comp]
  rw [mul_pow, mul_pow, div_pow]
  field_simp

theorem tendsto_ofReal_lvbVol_div {n : ℕ} (hn : 1 ≤ n) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun s : ℝ ↦ ENNReal.ofReal (volModel n (lvbK n) (c * s)) /
      ENNReal.ofReal (volModel n (lvbK n) (d * s))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((c / d) ^ n))) := by
  refine ((ENNReal.tendsto_ofReal (tendsto_lvbVol_div hn hc hd))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  exact ENNReal.ofReal_div_of_pos (lvbVol_pos hn (by positivity))

end RicciGeometry
