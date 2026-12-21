module

public import RicciGeometry.Comparison.LimitMeasureBGBounds

/-!
# Bishop–Gromov package for the limit measure, manifold links

`limit_links`: for `y ∈ X`, `t ∈ ℝ`, `ε > 0`, for all large `j` and every `b ∈ A (ms j)` with
`dist (Ψi (ms j) b) (Ψ y) ≤ ε`,

* `(ν B_{t−2ε}(y)).toReal − ε ≤ (m (ms j) B_t(b)).toReal`;
* `(m (ms j) B_t(b)).toReal ≤ (ν B̄_{t+2ε}(y)).toReal + ε`,

where `ν = μ.comap Ψ`. They come from the open-set and closed-set portmanteau inequalities.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature

section Abstract

variable {A : ℕ → Type u} [∀ i, MetricSpace (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, BorelSpace (A i)] {Z : Type w} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {n : ℕ} {m : ∀ i, Measure (A i)} {Ψi : ∀ i, A i → Z} {ms : ℕ → ℕ} {μ : Measure Z}

theorem LimitBGInput.ball_ne_top (hI : LimitBGInput n m) (i : ℕ) (a : A i) (s : ℝ) :
    m i (ball a s) ≠ ⊤ := by
  rcases le_or_gt s 0 with hs | hs
  · rw [Metric.ball_eq_empty.2 hs, measure_empty]; exact ENNReal.zero_ne_top
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hI.ball_le i a s hs.le)

theorem map_ball_le_ball (hΨi : ∀ i, Isometry (Ψi i)) (i : ℕ) {w : Z} {s ε : ℝ} (b : A i)
    (hb : dist (Ψi i b) w ≤ ε) :
    (m i).map (Ψi i) (ball w s) ≤ m i (ball b (s + ε)) := by
  rw [Measure.map_apply (hΨi i).continuous.measurable measurableSet_ball]
  refine measure_mono fun y hy ↦ ?_
  rw [mem_preimage, mem_ball] at hy
  rw [mem_ball, ← (hΨi i).dist_eq]
  have := dist_triangle (Ψi i y) w (Ψi i b)
  rw [dist_comm w] at this
  linarith

theorem ball_le_map_closedBall (hΨi : ∀ i, Isometry (Ψi i)) (i : ℕ) {w : Z} {t ε : ℝ} (b : A i)
    (hb : dist (Ψi i b) w ≤ ε) :
    m i (ball b t) ≤ (m i).map (Ψi i) (closedBall w (t + ε)) := by
  rw [Measure.map_apply (hΨi i).continuous.measurable isClosed_closedBall.measurableSet]
  refine measure_mono fun y hy ↦ ?_
  rw [mem_ball] at hy
  rw [mem_preimage, mem_closedBall]
  have := dist_triangle (Ψi i y) (Ψi i b) w
  rw [(hΨi i).dist_eq] at this
  linarith

/-- **A6** (for `μ` at the centre `w`). -/
theorem limit_links_aux (hΨi : ∀ i, Isometry (Ψi i)) (hms : StrictMono ms)
    (hI : LimitBGInput n m) (hL : IsPushforwardLimit m Ψi ms μ) {w : Z} (hw : NearPoint Ψi w)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ b : A (ms j), dist (Ψi (ms j) b) w ≤ ε →
      (μ (ball w (t - 2 * ε))).toReal - ε ≤ (m (ms j) (ball b t)).toReal ∧
      (m (ms j) (ball b t)).toReal ≤ (μ (closedBall w (t + 2 * ε))).toReal + ε := by
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  -- lower bound
  have hlow : ∀ᶠ j in atTop, ∀ b : A (ms j), dist (Ψi (ms j) b) w ≤ ε →
      (μ (ball w (t - 2 * ε))).toReal - ε ≤ (m (ms j) (ball b t)).toReal := by
    by_cases hs : μ (ball w (t - 2 * ε)) = 0
    · refine Eventually.of_forall fun j b _ ↦ ?_
      rw [hs]
      simp only [ENNReal.toReal_zero]
      linarith [ENNReal.toReal_nonneg (a := m (ms j) (ball b t))]
    · have hfin := limit_ball_ne_top hΨi hms hI hL hw (t - 2 * ε)
      have hlt : μ (ball w (t - 2 * ε)) - ENNReal.ofReal ε < μ (ball w (t - 2 * ε)) :=
        ENNReal.sub_lt_self hfin hs hε0
      have hlt' := lt_of_lt_of_le hlt (hL.open_le _ isOpen_ball Metric.isBounded_ball)
      filter_upwards [eventually_lt_of_lt_liminf hlt'] with j hj b hb
      have h1 := map_ball_le_ball (m := m) hΨi (ms j) (s := t - 2 * ε) b hb
      have h2 : m (ms j) (ball b (t - 2 * ε + ε)) ≤ m (ms j) (ball b t) :=
        measure_mono (ball_subset_ball (by linarith))
      have h3 : μ (ball w (t - 2 * ε)) ≤ m (ms j) (ball b t) + ENNReal.ofReal ε :=
        tsub_le_iff_right.1 (hj.le.trans (h1.trans h2))
      have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hI.ball_ne_top _ b t,
        ENNReal.ofReal_ne_top⟩) h3
      rw [ENNReal.toReal_add (hI.ball_ne_top _ b t) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.le] at h4
      linarith
  -- upper bound
  have hup : ∀ᶠ j in atTop, ∀ b : A (ms j), dist (Ψi (ms j) b) w ≤ ε →
      (m (ms j) (ball b t)).toReal ≤ (μ (closedBall w (t + 2 * ε))).toReal + ε := by
    have hfin := limit_closedBall_ne_top hΨi hms hI hL hw (t + ε)
    have hlt : μ (closedBall w (t + ε)) < μ (closedBall w (t + ε)) + ENNReal.ofReal ε :=
      ENNReal.lt_add_right hfin hε0
    have hlt' := lt_of_le_of_lt
      (hL.le_closed _ isClosed_closedBall Metric.isBounded_closedBall) hlt
    filter_upwards [eventually_lt_of_limsup_lt hlt'] with j hj b hb
    have h1 := ball_le_map_closedBall (m := m) hΨi (ms j) (t := t) b hb
    have h3 : m (ms j) (ball b t) ≤ μ (closedBall w (t + ε)) + ENNReal.ofReal ε := (h1.trans hj.le)
    have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h3
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h4
    have h5 : (μ (closedBall w (t + ε))).toReal ≤ (μ (closedBall w (t + 2 * ε))).toReal :=
      ENNReal.toReal_mono (limit_closedBall_ne_top hΨi hms hI hL hw _)
        (measure_mono (closedBall_subset_closedBall (by linarith)))
    linarith
  filter_upwards [hlow, hup] with j h1 h2 b hb
  exact ⟨h1 b hb, h2 b hb⟩

end Abstract

section Comap

variable {A : ℕ → Type u} [∀ i, MetricSpace (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, BorelSpace (A i)] {X : Type v} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
  [BorelSpace X] {Z : Type w} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {n : ℕ} {m : ∀ i, Measure (A i)} {Ψi : ∀ i, A i → Z} {Ψ : X → Z} {ms : ℕ → ℕ} {μ : Measure Z}

/-- **A6** for `ν = μ.comap Ψ`. -/
theorem limit_links (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ) (hms : StrictMono ms)
    (hI : LimitBGInput n m) (hL : IsPushforwardLimit m Ψi ms μ) (hconc : μ (range Ψ)ᶜ = 0)
    (hnear : ∀ y : X, NearPoint Ψi (Ψ y)) (y : X) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ b : A (ms j), dist (Ψi (ms j) b) (Ψ y) ≤ ε →
      ((μ.comap Ψ) (ball y (t - 2 * ε))).toReal - ε ≤ (m (ms j) (ball b t)).toReal ∧
      (m (ms j) (ball b t)).toReal ≤ ((μ.comap Ψ) (closedBall y (t + 2 * ε))).toReal + ε := by
  simp only [comap_ball_eq hΨ hconc, comap_closedBall_eq hΨ hconc]
  exact limit_links_aux hΨi hms hI hL (hnear y) t hε

end Comap

end RicciGeometry
