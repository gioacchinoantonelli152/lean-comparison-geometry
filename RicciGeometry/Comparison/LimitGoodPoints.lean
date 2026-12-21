module

public import RicciGeometry.Comparison.LimitMeasureBGDensity
public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Good points of the limit measure

For a measure `ν` on a proper metric space `X` satisfying the Bishop–Gromov package `IsBGMeasure n ν x`:

* `IsGoodPoint n ν y` — `y` is a Lebesgue density point of every rational sublevel set
  `{limitDensity ≤ q}` containing it, along every sequence of closed balls `B_{δ_j}(w_j)` with
  `y ∈ B_{K δ_j}(w_j)`, `δ_j ↓ 0`;
* `measure_setOf_not_isGoodPoint` — `ν`-almost every point is good, from Mathlib's
  `IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`;
* `IsGoodPoint.eventually_exists_near` — near a good point, at scale `r_j`, there are points of
  `{limitDensity ≤ q}` within `ε r_j` of any `z_j` with `dist y z_j ≤ D r_j`, for `q > limitDensity y`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

universe v

namespace RicciGeometry

open IntermediateCurvature

variable {X : Type v} [MetricSpace X] [MeasurableSpace X]

/-- **B1.** A point `y` is *good* for `ν` if it is a density point of each rational sublevel set
`{limitDensity ≤ q}` containing it, along closed balls `B_{δ_j}(w_j)` with `δ_j ↓ 0` and
`y ∈ B_{K δ_j}(w_j)` eventually. -/
def IsGoodPoint (n : ℕ) (ν : Measure X) (y : X) : Prop :=
  ∀ (q : ℚ≥0) (K : ℕ), y ∈ densitySublevel n ν (q : ℝ≥0) →
    ∀ (w : ℕ → X) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ j in atTop, y ∈ closedBall (w j) ((K : ℝ) * δ j)) →
      Tendsto (fun j ↦ ν (densitySublevel n ν (q : ℝ≥0) ∩ closedBall (w j) (δ j)) /
        ν (closedBall (w j) (δ j))) atTop (𝓝 1)

variable {n : ℕ} {ν : Measure X} {x : X}

theorem IsBGMeasure.isLocallyFiniteMeasure (h : IsBGMeasure n ν x) : IsLocallyFiniteMeasure ν :=
  ⟨fun y ↦ ⟨ball y 1, ball_mem_nhds y one_pos,
    lt_of_le_of_lt (h.ball_le y 1 zero_le_one) ENNReal.ofReal_lt_top⟩⟩

/-- **B2.** `ν`-almost every point is good. -/
theorem measure_setOf_not_isGoodPoint [ProperSpace X] [BorelSpace X] (h : IsBGMeasure n ν x)
    (hn : 1 ≤ n) : ν {y | ¬ IsGoodPoint n ν y} = 0 := by
  have := h.isUnifLocDoublingMeasure hn
  have := h.isLocallyFiniteMeasure
  have : Countable ℚ≥0 := NNRat.coe_injective.countable
  have hall : ∀ᵐ y ∂ν, ∀ (qK : ℚ≥0 × ℕ), y ∈ densitySublevel n ν (qK.1 : ℝ≥0) →
      ∀ (w : ℕ → X) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
        (∀ᶠ j in atTop, y ∈ closedBall (w j) ((qK.2 : ℝ) * δ j)) →
        Tendsto (fun j ↦ ν (densitySublevel n ν (qK.1 : ℝ≥0) ∩ closedBall (w j) (δ j)) /
          ν (closedBall (w j) (δ j))) atTop (𝓝 1) := by
    rw [ae_all_iff]
    intro qK
    have h1 := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := ν)
      (densitySublevel n ν (qK.1 : ℝ≥0)) (qK.2 : ℝ)
    rw [ae_restrict_iff' (isClosed_densitySublevel n ν _).measurableSet] at h1
    filter_upwards [h1] with y hy hmem w δ hδ hK
    exact hy hmem w δ hδ hK
  exact ae_iff.1 (hall.mono fun y hy q K hq w δ hδ hK ↦ hy (q, K) hq w δ hδ hK)

/-- **B3.** Near a good point `y`, at every scale `r_j ↓ 0`: for `z_j` with `dist y z_j ≤ D r_j`,
`ε > 0` and a rational `q > limitDensity y`, eventually the sublevel set `{limitDensity ≤ q}` has a
point within `ε r_j` of `z_j`. -/
theorem IsGoodPoint.eventually_exists_near (hn : 1 ≤ n) {y : X} (hy : IsGoodPoint n ν y)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) {D : ℝ} {z : ℕ → X}
    (hz : ∀ j, dist y (z j) ≤ D * r j) {ε : ℝ} (hε : 0 < ε) {q : ℚ≥0}
    (hq : limitDensity n ν y < ((q : ℝ≥0) : ℝ≥0∞)) :
    ∀ᶠ j in atTop, ∃ y' ∈ densitySublevel n ν (q : ℝ≥0), dist y' (z j) ≤ ε * r j := by
  have hmem : y ∈ densitySublevel n ν (q : ℝ≥0) :=
    (mem_densitySublevel_iff hn ν _ y).2 hq.le
  have hδ : Tendsto (fun j ↦ ε * r j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_nhds_of_tendsto_nhdsWithin hr).const_mul ε
    · filter_upwards [eventually_mem_of_tendsto_nhdsWithin hr] with j hj
      exact mul_pos hε hj
  have hr0 := eventually_mem_of_tendsto_nhdsWithin hr
  have h1 := hy q ⌈D / ε⌉₊ hmem z (fun j ↦ ε * r j) hδ (by
    filter_upwards [hr0] with j hj
    rw [mem_closedBall, dist_comm]
    have hj : 0 < r j := hj
    have : D ≤ (⌈D / ε⌉₊ : ℝ) * ε := by
      have := Nat.le_ceil (D / ε)
      rwa [div_le_iff₀ hε] at this
    calc dist (z j) y ≤ D * r j := by rw [dist_comm]; exact hz j
      _ ≤ ((⌈D / ε⌉₊ : ℝ) * ε) * r j := by gcongr
      _ = _ := by ring)
  filter_upwards [h1.eventually (lt_mem_nhds zero_lt_one), hr0] with j hj _
  have hne : ν (densitySublevel n ν (q : ℝ≥0) ∩ closedBall (z j) (ε * r j)) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.zero_div] at hj
    exact lt_irrefl _ hj
  obtain ⟨y', hy'⟩ : (densitySublevel n ν (q : ℝ≥0) ∩ closedBall (z j) (ε * r j)).Nonempty :=
    nonempty_iff_ne_empty.2 fun he ↦ hne (by rw [he, measure_empty])
  exact ⟨y', hy'.1, by simpa [dist_comm] using hy'.2⟩

end RicciGeometry
