module

public import RicciGeometry.Comparison.LimitMeasureBGCore

/-!
# Bishop–Gromov package for the limit measure, bounds and doubling

* `LowerInput` — the noncollapsing lower bound for the `m i` on the balls near a base point;
* `limit_closedBall_lower` — `c rⁿ ≤ μ (B̄_r(w))` uniformly for `w` in a bounded region;
* `IsBGMeasure n ν x` — the Bishop–Gromov package of a measure `ν` on the limit space `X`: ratio
  monotonicity, `ν (B_r) ≤ V(r)`, `c rⁿ ≤ ν (B̄_r(y))` near `x`;
* `isBGMeasure_comap` — `ν = μ.comap Ψ` for a limit measure `μ` carried by `range Ψ` is a
  `IsBGMeasure`;
* `IsBGMeasure.isUnifLocDoublingMeasure`.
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

/-- Noncollapsing lower bound on the `m i` near a point `x₀` of `Z`: for every `D` there are
`c > 0` and `i₀` with `c sⁿ ≤ m i (B_s(b))` whenever `i ≥ i₀`, `dist (Ψi i b) x₀ ≤ D`, `0 < s ≤ 1`. -/
def LowerInput (n : ℕ) (m : ∀ i, Measure (A i)) (Ψi : ∀ i, A i → Z) (x₀ : Z) : Prop :=
  ∀ D : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ b : A i, dist (Ψi i b) x₀ ≤ D →
    ∀ s : ℝ, 0 < s → s ≤ 1 → ENNReal.ofReal (c * s ^ n) ≤ m i (ball b s)

/-- **A3** for the limit measure. -/
theorem limit_closedBall_lower (hΨi : ∀ i, Isometry (Ψi i)) (hms : StrictMono ms)
    (hL : IsPushforwardLimit m Ψi ms μ) {x₀ : Z} (hlow : LowerInput n m Ψi x₀) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Z, NearPoint Ψi w → dist w x₀ ≤ D → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * r ^ n) ≤ μ (closedBall w r) := by
  obtain ⟨c, hc, i₀, hi₀⟩ := hlow (D + 1)
  refine ⟨c, hc, fun w hw hD r hr hr1 ↦ ?_⟩
  have hbd : ∀ ε : ℝ, 0 < ε → ε < r → ε ≤ 1 →
      ENNReal.ofReal (c * (r - ε) ^ n) ≤ μ (closedBall w r) := by
    intro ε hε hεr hε1
    refine le_trans ?_ (hL.le_closed _ isClosed_closedBall Metric.isBounded_closedBall)
    refine le_limsup_of_frequently_le' ?_
    have hev : ∀ᶠ j in atTop, i₀ ≤ ms j ∧ ∃ b : A (ms j), dist (Ψi (ms j) b) w ≤ ε :=
      (hms.tendsto_atTop.eventually (eventually_ge_atTop i₀)).and
        (hms.tendsto_atTop.eventually (hw ε hε))
    refine (hev.mono fun j ⟨hj, b, hb⟩ ↦ ?_).frequently
    rw [Measure.map_apply (hΨi (ms j)).continuous.measurable isClosed_closedBall.measurableSet]
    have hsub : ball b (r - ε) ⊆ Ψi (ms j) ⁻¹' closedBall w r := by
      intro y hy
      rw [mem_ball] at hy
      rw [mem_preimage, mem_closedBall]
      have := dist_triangle (Ψi (ms j) y) (Ψi (ms j) b) w
      rw [(hΨi (ms j)).dist_eq] at this
      linarith
    refine le_trans ?_ (measure_mono hsub)
    refine hi₀ (ms j) hj b ?_ (r - ε) (by linarith) (by linarith)
    have := dist_triangle (Ψi (ms j) b) w x₀
    linarith
  have hcont : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (c * (r - ε) ^ n)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (c * (r - 0) ^ n))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal (c * (r - ε) ^ n) ≤ μ (closedBall w r) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr one_pos : (0 : ℝ) < min r 1)] with ε hε
    exact hbd ε hε.1 (lt_of_lt_of_le hε.2 (min_le_left _ _)) (hε.2.le.trans (min_le_right _ _))
  have := le_of_tendsto hcont hev
  rwa [sub_zero] at this

end Abstract

section Package

variable {X : Type v} [MetricSpace X] [MeasurableSpace X]

/-- **The Bishop–Gromov package** of a measure `ν` on the limit space `X` with base point `x`
(model `V = volModel n (lvbK n)`): A1 ratio monotonicity, A2 the upper bound, A3 the noncollapsing
lower bound near `x`. -/
structure IsBGMeasure (n : ℕ) (ν : Measure X) (x : X) : Prop where
  ratio_anti : ∀ (y : X) (r R : ℝ), 0 < r → r ≤ R →
    ν (ball y R) * ENNReal.ofReal (volModel n (lvbK n) r) ≤
      ν (ball y r) * ENNReal.ofReal (volModel n (lvbK n) R)
  ball_le : ∀ (y : X) (r : ℝ), 0 ≤ r → ν (ball y r) ≤ ENNReal.ofReal (volModel n (lvbK n) r)
  lower : ∀ D : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ y : X, dist x y ≤ D → ∀ r : ℝ, 0 < r → r ≤ 1 →
    ENNReal.ofReal (c * r ^ n) ≤ ν (closedBall y r)

variable {n : ℕ} {ν : Measure X} {x : X}

theorem IsBGMeasure.lower_ball (h : IsBGMeasure n ν x) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : X, dist x y ≤ D → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * r ^ n) ≤ ν (ball y r) := by
  obtain ⟨c, hc, hlow⟩ := h.lower D
  refine ⟨c / 2 ^ n, by positivity, fun y hy r hr hr1 ↦ ?_⟩
  refine le_trans ?_ (measure_mono (closedBall_subset_ball (half_lt_self hr) :
    closedBall y (r / 2) ⊆ ball y r))
  convert hlow y hy (r / 2) (by positivity) (by linarith) using 2
  rw [div_pow]; field_simp

/-- **A4.** The Bishop–Gromov package implies the uniform local doubling property. -/
theorem IsBGMeasure.isUnifLocDoublingMeasure (h : IsBGMeasure n ν x)
    (hn : 1 ≤ n) : IsUnifLocDoublingMeasure ν := by
  obtain ⟨C, hC0, hC⟩ := exists_lvbVol_three_le hn
  refine ⟨⟨C.toNNReal, ?_⟩⟩
  filter_upwards [hC, self_mem_nhdsWithin] with ε hε hpos y
  have hpos : (0 : ℝ) < ε := hpos
  have hv0 : ENNReal.ofReal (volModel n (lvbK n) ε) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lvbVol_pos hn hpos)).ne'
  have hvtop : ENNReal.ofReal (volModel n (lvbK n) ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := h.ratio_anti y ε (3 * ε) hpos (by linarith)
  have h2 : ENNReal.ofReal (volModel n (lvbK n) (3 * ε)) ≤
      (C.toNNReal : ℝ≥0∞) * ENNReal.ofReal (volModel n (lvbK n) ε) := by
    refine (ENNReal.ofReal_le_ofReal hε).trans ?_
    rw [ENNReal.ofReal_mul hC0]
    rfl
  have h3 : ν (ball y (3 * ε)) * ENNReal.ofReal (volModel n (lvbK n) ε) ≤
      ((C.toNNReal : ℝ≥0∞) * ν (ball y ε)) * ENNReal.ofReal (volModel n (lvbK n) ε) := by
    calc _ ≤ ν (ball y ε) * ENNReal.ofReal (volModel n (lvbK n) (3 * ε)) := h1
      _ ≤ ν (ball y ε) * ((C.toNNReal : ℝ≥0∞) * ENNReal.ofReal (volModel n (lvbK n) ε)) := by
          gcongr
      _ = _ := by ring
  have h4 : ν (ball y (3 * ε)) ≤ (C.toNNReal : ℝ≥0∞) * ν (ball y ε) :=
    (ENNReal.mul_le_mul_iff_left hv0 hvtop).1 (by simpa [mul_comm] using h3)
  calc ν (closedBall y (2 * ε)) ≤ ν (ball y (3 * ε)) :=
        measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ (C.toNNReal : ℝ≥0∞) * ν (ball y ε) := h4
    _ ≤ (C.toNNReal : ℝ≥0∞) * ν (closedBall y ε) := by
        gcongr; exact ball_subset_closedBall

end Package

section Comap

variable {A : ℕ → Type u} [∀ i, MetricSpace (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, BorelSpace (A i)] {X : Type v} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
  [BorelSpace X] {Z : Type w} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {n : ℕ} {m : ∀ i, Measure (A i)} {Ψi : ∀ i, A i → Z} {Ψ : X → Z} {ms : ℕ → ℕ} {μ : Measure Z}

/-- **A0–A3 for `ν = μ.comap Ψ`.** A limit measure `μ` carried by `range Ψ` pulls back to a
measure on `X` with the Bishop–Gromov package. -/
theorem isBGMeasure_comap (hΨi : ∀ i, Isometry (Ψi i)) (hΨ : Isometry Ψ)
    (hms : StrictMono ms) (hI : LimitBGInput n m) (hL : IsPushforwardLimit m Ψi ms μ)
    (hconc : μ (range Ψ)ᶜ = 0) (hnear : ∀ y : X, NearPoint Ψi (Ψ y)) {x : X}
    (hlow : LowerInput n m Ψi (Ψ x)) : IsBGMeasure n (μ.comap Ψ) x := by
  refine ⟨fun y r R hr hrR ↦ ?_, fun y r hr ↦ ?_, fun D ↦ ?_⟩
  · rw [comap_ball_eq hΨ hconc, comap_ball_eq hΨ hconc]
    exact limit_ratio_anti hΨi hms hI hL (hnear y) hr hrR
  · rw [comap_ball_eq hΨ hconc]
    exact limit_ball_le_vol hΨi hms hI hL (hnear y) hr
  · obtain ⟨c, hc, hcl⟩ := limit_closedBall_lower hΨi hms hL hlow D
    refine ⟨c, hc, fun y hy r hr hr1 ↦ ?_⟩
    rw [comap_closedBall_eq hΨ hconc]
    exact hcl (Ψ y) (hnear y) (by rw [hΨ.dist_eq, dist_comm]; exact hy) r hr hr1

end Comap

end RicciGeometry
