module

public import RicciGeometry.Comparison.LimitConstantDensityLower

/-!
# Constant density at good points

* `IsGoodPoint.tendsto_ratio_blowup` — if `x` is good, `r_j ↓ 0`, `dist x (z_j) ≤ D r_j` and `a > 0`, then
  `ν (B_{a r_j}(z_j)) / V(a r_j) → limitDensity ν x`; likewise for closed balls.

Lower side: ratio monotonicity (`IsBGMeasure.eventually_lt_ratio`) and the blow-up
`ν(B_s(x))/V(s) → limitDensity ν x`. Upper side: `IsGoodPoint.eventually_exists_near` at a rational `q` slightly above
the density, the sublevel inequality at a nearby point, and the model scaling `V((a+2ε)s)/V(as) → ((a+2ε)/a)ⁿ`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

universe v

namespace RicciGeometry

open IntermediateCurvature

variable {X : Type v} [MetricSpace X] [MeasurableSpace X] {n : ℕ} {ν : Measure X} {x₀ : X}

theorem exists_nnrat_btwn_ennreal {θ b : ℝ≥0∞} (h : θ < b) :
    ∃ q : ℚ≥0, θ < ((q : ℝ≥0) : ℝ≥0∞) ∧ ((q : ℝ≥0) : ℝ≥0∞) < b := by
  obtain ⟨p, hp1, hp2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨p', hp1', hp2'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp2
  have hpp : (p : ℝ) < p' := by exact_mod_cast ENNReal.coe_lt_coe.1 hp1'
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hpp
  lift r to ℚ≥0 using (by
    have : (0 : ℝ) ≤ p := p.2
    exact_mod_cast (this.trans hr1.le) : (0 : ℚ) ≤ r)
  have hq : (((r : ℚ≥0) : ℝ≥0) : ℝ) = (((r : ℚ≥0) : ℚ) : ℝ) := by
    norm_cast
  refine ⟨r, ?_, ?_⟩
  · refine hp1.trans (ENNReal.coe_lt_coe.2 ?_)
    rw [← NNReal.coe_lt_coe, hq]; exact hr1
  · refine lt_trans (ENNReal.coe_lt_coe.2 ?_) hp2'
    rw [← NNReal.coe_lt_coe, hq]; exact hr2

/-- `IsGoodPoint.eventually_exists_near` with the distance hypothesis only eventual. -/
theorem IsGoodPoint.eventually_exists_near' (hn : 1 ≤ n) {y : X} (hy : IsGoodPoint n ν y)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) {D : ℝ} {z : ℕ → X}
    (hz : ∀ᶠ j in atTop, dist y (z j) ≤ D * r j) {ε : ℝ} (hε : 0 < ε) {q : ℚ≥0}
    (hq : limitDensity n ν y < ((q : ℝ≥0) : ℝ≥0∞)) :
    ∀ᶠ j in atTop, ∃ y' ∈ densitySublevel n ν (q : ℝ≥0), dist y' (z j) ≤ ε * r j := by
  classical
  have hr0 := eventually_mem_of_tendsto_nhdsWithin hr
  let P : ℕ → Prop := fun j ↦ 0 < r j ∧ dist y (z j) ≤ D * r j
  have hP : ∀ᶠ j in atTop, P j := by
    filter_upwards [hr0, hz] with j h1 h2 using ⟨h1, h2⟩
  let r' : ℕ → ℝ := fun j ↦ if 0 < r j then r j else 1
  let z' : ℕ → X := fun j ↦ if P j then z j else y
  have hrr : ∀ᶠ j in atTop, r' j = r j := by
    filter_upwards [hr0] with j hj using if_pos hj
  have hzz : ∀ᶠ j in atTop, z' j = z j := by
    filter_upwards [hP] with j hj using if_pos hj
  have hr' : Tendsto r' atTop (𝓝[>] 0) := hr.congr' (hrr.mono fun j h ↦ h.symm)
  have hr'pos : ∀ j, 0 < r' j := by
    intro j; by_cases h : 0 < r j <;> simp [r', h]
  have hz' : ∀ j, dist y (z' j) ≤ max D 0 * r' j := by
    intro j
    by_cases h : P j
    · have : D * r' j ≤ max D 0 * r' j := by gcongr; exacts [(hr'pos j).le, le_max_left _ _]
      calc dist y (z' j) = dist y (z j) := by simp [z', h]
        _ ≤ D * r j := h.2
        _ = D * r' j := by simp [r', h.1]
        _ ≤ _ := this
    · simp only [z', h, if_false, dist_self]
      exact mul_nonneg (le_max_right _ _) (hr'pos j).le
  filter_upwards [hy.eventually_exists_near hn hr' hz' hε hq, hrr, hzz] with j hj h1 h2
  rwa [h1, h2] at hj

theorem IsGoodPoint.eventually_lt_of_gt (h : IsBGMeasure n ν x₀) (hn : 1 ≤ n) {x : X}
    (hx : IsGoodPoint n ν x) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) {D : ℝ} {z : ℕ → X}
    (hz : ∀ᶠ j in atTop, dist x (z j) ≤ D * r j) {a : ℝ} (ha : 0 < a) {b : ℝ≥0∞}
    (hb : limitDensity n ν x < b) :
    ∀ᶠ j in atTop, ν (closedBall (z j) (a * r j)) /
      ENNReal.ofReal (volModel n (lvbK n) (a * r j)) < b := by
  have hr0 := eventually_mem_of_tendsto_nhdsWithin hr
  obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn_ennreal hb
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (q : ℝ≥0∞) * ENNReal.ofReal (((a + 2 * ε) / a) ^ n) < b := by
    have hc : Continuous fun ε : ℝ ↦
        (q : ℝ≥0∞) * ENNReal.ofReal (((a + 2 * ε) / a) ^ n) :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (ENNReal.continuous_ofReal.comp (by fun_prop))
    have := hc.tendsto 0
    simp only [mul_zero, add_zero, div_self ha.ne', one_pow, ENNReal.ofReal_one, mul_one] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this |>.eventually (gt_mem_nhds hq2)
  obtain ⟨ε, hε1, hε0⟩ := (hε.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  have hmm : Tendsto (fun j ↦ (q : ℝ≥0∞) * (ENNReal.ofReal
      (volModel n (lvbK n) ((a + 2 * ε) * r j)) /
      ENNReal.ofReal (volModel n (lvbK n) (a * r j)))) atTop
      (𝓝 ((q : ℝ≥0∞) * ENNReal.ofReal (((a + 2 * ε) / a) ^ n))) :=
    ENNReal.Tendsto.const_mul
      ((tendsto_ofReal_lvbVol_div hn (c := a + 2 * ε) (d := a) (by positivity) ha).comp hr)
      (Or.inr ENNReal.coe_ne_top)
  have hnear := hx.eventually_exists_near' hn hr hz hε0 hq1
  filter_upwards [hmm.eventually (gt_mem_nhds hε1), hnear, hr0] with j hj hy hrj
  obtain ⟨y', hy'1, hy'2⟩ := hy
  have hrj : 0 < r j := hrj
  refine lt_of_le_of_lt ?_ hj
  rw [← mul_div_assoc]
  gcongr
  have hsub : closedBall (z j) (a * r j) ⊆ ball y' ((a + 2 * ε) * r j) := by
    intro w hw
    rw [mem_closedBall] at hw
    rw [mem_ball]
    calc dist w y' ≤ dist w (z j) + dist (z j) y' := dist_triangle _ _ _
      _ < (a + 2 * ε) * r j := by rw [dist_comm (z j) y']; nlinarith
  exact (measure_mono hsub).trans (hy'1 _ (by positivity))

/-- **D1.** At a good point, the ratios `ν(B_{a r_j}(z_j)) / V(a r_j)` along a blow-up sequence
`dist x z_j ≤ D r_j`, `r_j ↓ 0`, converge to `limitDensity ν x`. -/
theorem IsGoodPoint.tendsto_ratio_blowup (h : IsBGMeasure n ν x₀) (hn : 1 ≤ n) {x : X}
    (hx : IsGoodPoint n ν x) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) {D : ℝ} {z : ℕ → X}
    (hz : ∀ᶠ j in atTop, dist x (z j) ≤ D * r j) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun j ↦ ν (ball (z j) (a * r j)) / ENNReal.ofReal (volModel n (lvbK n) (a * r j)))
      atTop (𝓝 (limitDensity n ν x)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ h.eventually_lt_ratio hn hr hz ha hb, fun b hb ↦ ?_⟩
  filter_upwards [hx.eventually_lt_of_gt h hn hr hz ha hb] with j hj
  refine lt_of_le_of_lt ?_ hj
  gcongr
  exact ball_subset_closedBall

/-- **D1**, closed balls. -/
theorem IsGoodPoint.tendsto_ratio_blowup_closedBall (h : IsBGMeasure n ν x₀) (hn : 1 ≤ n) {x : X}
    (hx : IsGoodPoint n ν x) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) {D : ℝ} {z : ℕ → X}
    (hz : ∀ᶠ j in atTop, dist x (z j) ≤ D * r j) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun j ↦ ν (closedBall (z j) (a * r j)) /
      ENNReal.ofReal (volModel n (lvbK n) (a * r j))) atTop (𝓝 (limitDensity n ν x)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ hx.eventually_lt_of_gt h hn hr hz ha hb⟩
  filter_upwards [h.eventually_lt_ratio hn hr hz ha hb] with j hj
  refine lt_of_lt_of_le hj ?_
  gcongr
  exact ball_subset_closedBall

end RicciGeometry
