module

public import RicciGeometry.Comparison.LimitConstantDensity
public import RicciGeometry.Comparison.VolumeConvergenceModel

/-!
# Constant density: the model comparison and radius perturbation

* `tendsto_volModel_neg_one_div_pow` — `V(n, -1, s) / (ω_n sⁿ) → 1` as `s ↓ 0`;
* `IsGoodPoint.tendsto_ratio_blowup_of_tendsto` — `IsGoodPoint.tendsto_ratio_blowup` with a moving radius coefficient
  `a'_j → a`, by antitonicity of the Bishop–Gromov ratio;
* `tendsto_lvbVol_div_volModel_neg_one` — `V_K(a'_j r_j) / V(n, -1, a r_j) → 1`;
* `IsGoodPoint.tendsto_toReal_ball_div_neg_one` — the measure of the ball over the `κ = -1` model.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

universe v

namespace RicciGeometry

open IntermediateCurvature

/-- **E0'.** `V(n, -1, s) / (ω_n sⁿ) → 1` as `s ↓ 0`. -/
theorem tendsto_volModel_neg_one_div_pow {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun s : ℝ ↦ volModel n (-1) s / (unitBallVolume n * s ^ n)) (𝓝[>] 0) (𝓝 1) := by
  have hω : 0 < (unitBallVolume n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg n)
  have hlo : Tendsto (fun s : ℝ ↦ (1 - s ^ 2 / 6) ^ (n - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun s : ℝ ↦ (1 - s ^ 2 / 6) ^ (n - 1) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun s : ℝ ↦ Real.cosh s ^ (n - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun s : ℝ ↦ Real.cosh s ^ (n - 1) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
  all_goals
    have hs0 : 0 < s := hs.1
    have hb := volModel_bounds_near_zero n (κ := -1) hs0.le (by
      simp only [abs_neg, abs_one, one_mul]; nlinarith [hs.2])
    simp only [abs_neg, abs_one, one_mul, volModel_zero_curv_eq hn] at hb
  · rw [le_div_iff₀ (by positivity)]
    exact hb.1
  · rw [div_le_iff₀ (by positivity)]
    have := hb.2
    rwa [Real.sqrt_sq hs0.le] at this

variable {X : Type v} [MetricSpace X] [MeasurableSpace X] {n : ℕ} {ν : Measure X} {x₀ : X}

/-- **E0.** D1 with a moving radius coefficient `a'_j → a`. -/
theorem IsGoodPoint.tendsto_ratio_blowup_of_tendsto (h : IsBGMeasure n ν x₀) (hn : 1 ≤ n) {g : X}
    (hg : IsGoodPoint n ν g) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) {D : ℝ} {z : ℕ → X}
    (hz : ∀ᶠ j in atTop, dist g (z j) ≤ D * r j) {a : ℝ} (ha : 0 < a) {a' : ℕ → ℝ}
    (ha' : Tendsto a' atTop (𝓝 a)) :
    Tendsto (fun j ↦ ν (ball (z j) (a' j * r j)) / ENNReal.ofReal (volModel n (lvbK n) (a' j * r j)))
      atTop (𝓝 (limitDensity n ν g)) := by
  have hr0 : ∀ᶠ j in atTop, 0 < r j := eventually_mem_of_tendsto_nhdsWithin hr
  have h1 := hg.tendsto_ratio_blowup h hn hr hz (a := 2 * a) (by positivity)
  have h2 := hg.tendsto_ratio_blowup h hn hr hz (a := a / 2) (by positivity)
  have hI : ∀ᶠ j in atTop, a' j ∈ Ioo (a / 2) (2 * a) :=
    ha'.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
    filter_upwards [hr0, hI] with j hj hI
  · exact ratio_antitone h hn (z j) (mul_pos (by linarith [hI.1]) hj)
      (mul_le_mul_of_nonneg_right hI.2.le hj.le)
  · exact ratio_antitone h hn (z j) (mul_pos (by linarith) hj)
      (mul_le_mul_of_nonneg_right hI.1.le hj.le)

/-- `V_K(a'_j r_j) / V(n, -1, a r_j) → 1` for `a'_j → a`, `r_j ↓ 0`. -/
theorem tendsto_lvbVol_div_volModel_neg_one (hn : 1 ≤ n) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝[>] 0)) {a : ℝ} (ha : 0 < a) {a' : ℕ → ℝ}
    (ha' : Tendsto a' atTop (𝓝 a)) :
    Tendsto (fun j ↦ volModel n (lvbK n) (a' j * r j) / volModel n (-1) (a * r j)) atTop (𝓝 1) := by
  have hω : 0 < (unitBallVolume n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg n)
  have hr0 : ∀ᶠ j in atTop, 0 < r j := eventually_mem_of_tendsto_nhdsWithin hr
  have hrt : Tendsto r atTop (𝓝 0) := (tendsto_nhdsWithin_iff.1 hr).1
  have hpos : ∀ᶠ j in atTop, 0 < a' j := ha'.eventually (lt_mem_nhds ha)
  have hρ : Tendsto (fun j ↦ a' j * r j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ha'.mul hrt
    · filter_upwards [hr0, hpos] with j h1 h2 using mul_pos h2 h1
  have ht : Tendsto (fun j ↦ a * r j) atTop (𝓝[>] 0) := (tendsto_const_mul_nhdsGT ha).comp hr
  have h1 := (tendsto_lvbVol_div_pow hn).comp hρ
  have h2 := (tendsto_volModel_neg_one_div_pow hn).comp ht
  have h3 : Tendsto (fun j ↦ (a' j / a) ^ n) atTop (𝓝 1) := by
    have := (ha'.div_const a).pow n
    simpa [div_self ha.ne'] using this
  have h4 := (h1.mul h3).div h2 one_ne_zero
  rw [mul_one, div_one] at h4
  refine h4.congr' ?_
  filter_upwards [hr0, hpos] with j hj hj'
  have hW : 0 < volModel n (-1) (a * r j) := volModel_pos hn (by norm_num) (by positivity)
  simp only [Pi.div_apply, Function.comp_apply]
  rw [mul_pow, mul_pow, div_pow]
  field_simp

/-- The measure of `B(z_j, a'_j r_j)` over the model `V(n, -1, a r_j)` tends to the density. -/
theorem IsGoodPoint.tendsto_toReal_ball_div_neg_one (h : IsBGMeasure n ν x₀) (hn : 1 ≤ n) {g : X}
    (hg : IsGoodPoint n ν g) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) {D : ℝ} {z : ℕ → X}
    (hz : ∀ᶠ j in atTop, dist g (z j) ≤ D * r j) {a : ℝ} (ha : 0 < a) {a' : ℕ → ℝ}
    (ha' : Tendsto a' atTop (𝓝 a)) :
    Tendsto (fun j ↦ (ν (ball (z j) (a' j * r j))).toReal / volModel n (-1) (a * r j)) atTop
      (𝓝 (limitDensity n ν g).toReal) := by
  have hr0 : ∀ᶠ j in atTop, 0 < r j := eventually_mem_of_tendsto_nhdsWithin hr
  have hpos : ∀ᶠ j in atTop, 0 < a' j := ha'.eventually (lt_mem_nhds ha)
  have h1 := (ENNReal.tendsto_toReal (limitDensity_ne_top h g)).comp
    (hg.tendsto_ratio_blowup_of_tendsto h hn hr hz ha ha')
  have h2 := h1.mul (tendsto_lvbVol_div_volModel_neg_one hn hr ha ha')
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [hr0, hpos] with j hj hj'
  have hρ : 0 < a' j * r j := mul_pos hj' hj
  have hV : 0 < volModel n (lvbK n) (a' j * r j) := lvbVol_pos hn hρ
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hV.le]
  field_simp

end RicciGeometry
