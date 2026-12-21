module

public import RicciGeometry.Comparison.LimitConstantDensityPinching

/-!
# Constant density: the pinching limit

`tendsto_ballVolume_div_of_links`: if `V_j` is squeezed between `ν(B(z_j, a r_j - 2 ε_j)) - ε_j` and
`ν(B̄(z_j, a r_j + 2 ε_j)) + ε_j` with `ε_j = o(r_j)` and `ε_j = o(r_jⁿ)`, then
`V_j / V(n, -1, a r_j) → limitDensity ν g` at a good point `g`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

universe v

namespace RicciGeometry

open IntermediateCurvature

variable {X : Type v} [MetricSpace X] [MeasurableSpace X] {n : ℕ} {ν : Measure X} {x₀ : X}

/-- **E1a.** The pinching limit: no manifolds involved. The positivity `hε0` of the error is eventual. -/
theorem tendsto_ballVolume_div_of_links (h : IsBGMeasure n ν x₀) (hn : 1 ≤ n) {g : X}
    (hg : IsGoodPoint n ν g) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) {D : ℝ} {z : ℕ → X}
    (hz : ∀ᶠ j in atTop, dist g (z j) ≤ D * r j) {ε : ℕ → ℝ}
    (hε0 : ∀ᶠ j in atTop, 0 < ε j)
    (hε1 : Tendsto (fun j ↦ ε j / r j) atTop (𝓝 0))
    (hεn : Tendsto (fun j ↦ ε j / r j ^ n) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) {V : ℕ → ℝ}
    (hlow : ∀ᶠ j in atTop, (ν (ball (z j) (a * r j - 2 * ε j))).toReal - ε j ≤ V j)
    (hup : ∀ᶠ j in atTop, V j ≤ (ν (closedBall (z j) (a * r j + 2 * ε j))).toReal + ε j) :
    Tendsto (fun j ↦ V j / volModel n (-1) (a * r j)) atTop
      (𝓝 (limitDensity n ν g).toReal) := by
  have hω : 0 < (unitBallVolume n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg n)
  have hr0 : ∀ᶠ j in atTop, 0 < r j := eventually_mem_of_tendsto_nhdsWithin hr
  have ht : Tendsto (fun j ↦ a * r j) atTop (𝓝[>] 0) := (tendsto_const_mul_nhdsGT ha).comp hr
  have hW1 := (tendsto_volModel_neg_one_div_pow hn).comp ht
  have hWpos : ∀ᶠ j in atTop, 0 < volModel n (-1) (a * r j) := by
    filter_upwards [hr0] with j hj
    exact volModel_pos hn (by norm_num) (by positivity)
  -- the additive error
  have hεW : Tendsto (fun j ↦ ε j / volModel n (-1) (a * r j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ ε j / r j ^ n / (unitBallVolume n * a ^ n)) atTop (𝓝 0) := by
      simpa using hεn.div_const (unitBallVolume n * a ^ n)
    have h2 := h1.div hW1 one_ne_zero
    rw [zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [hr0, hWpos] with j hj hW
    simp only [Pi.div_apply, Function.comp_apply]
    rw [mul_pow]
    have : (a : ℝ) ^ n ≠ 0 := by positivity
    have : r j ^ n ≠ 0 := by positivity
    field_simp
  -- the two radii
  have ha1 : Tendsto (fun j ↦ a - 2 * (ε j / r j)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub (hε1.const_mul 2)
  have ha2 : Tendsto (fun j ↦ a + 3 * (ε j / r j)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add (hε1.const_mul 3)
  have hlo := (hg.tendsto_toReal_ball_div_neg_one h hn hr hz ha ha1).sub hεW
  have hhi := (hg.tendsto_toReal_ball_div_neg_one h hn hr hz ha ha2).add hεW
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hr0, hWpos, hlow] with j hj hW hl
    have e1 : (a - 2 * (ε j / r j)) * r j = a * r j - 2 * ε j := by field_simp
    rw [e1, ← sub_div]
    exact div_le_div_of_nonneg_right hl hW.le
  · filter_upwards [hr0, hWpos, hup, hε0] with j hj hW hu he
    have e2 : (a + 3 * (ε j / r j)) * r j = a * r j + 3 * ε j := by field_simp
    rw [e2, ← add_div]
    refine div_le_div_of_nonneg_right (hu.trans ?_) hW.le
    have hfin : ν (ball (z j) (a * r j + 3 * ε j)) ≠ ⊤ :=
      ((h.ball_le _ _ (by positivity)).trans_lt ENNReal.ofReal_lt_top).ne
    have hsub : closedBall (z j) (a * r j + 2 * ε j) ⊆ ball (z j) (a * r j + 3 * ε j) :=
      closedBall_subset_ball (by linarith)
    have := ENNReal.toReal_mono hfin (measure_mono hsub)
    linarith

end RicciGeometry
