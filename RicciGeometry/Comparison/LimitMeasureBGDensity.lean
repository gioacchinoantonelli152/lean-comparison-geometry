module

public import RicciGeometry.Comparison.LimitMeasureBGBounds

/-!
# Bishop–Gromov package for the limit measure, density and sublevel sets

For a measure `ν` on `X` and `V = volModel n (lvbK n)`:

* `limitDensity n ν y = ⨆ r > 0, ν (B_r(y)) / V(r)` and
  `densitySublevel n ν q = {y | ∀ r > 0, ν (B_r(y)) ≤ q V(r)}`;
* `isClosed_densitySublevel` — the sublevel sets are closed (lower semicontinuity of `y ↦ ν (B_r(y))`);
* `mem_densitySublevel_iff` — `y ∈ densitySublevel n ν q ↔ limitDensity n ν y ≤ q`;
* `limitDensity_le_one`, `limitDensity_pos` — from the Bishop–Gromov package `IsBGMeasure`;
* `tendsto_ratio_limitDensity` — `ν (B_r(y)) / V(r) → limitDensity n ν y` as `r ↓ 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

universe v

namespace RicciGeometry

open IntermediateCurvature

variable {X : Type v} [MetricSpace X] [MeasurableSpace X]

/-- The Bishop–Gromov density `⨆_{r>0} ν (B_r(y)) / V(r)`. -/
def limitDensity (n : ℕ) (ν : Measure X) (y : X) : ℝ≥0∞ :=
  ⨆ r > 0, ν (ball y r) / ENNReal.ofReal (volModel n (lvbK n) r)

/-- The sublevel set `{limitDensity ≤ q}`, written without suprema. -/
def densitySublevel (n : ℕ) (ν : Measure X) (q : ℝ≥0) : Set X :=
  {y | ∀ r > 0, ν (ball y r) ≤ q * ENNReal.ofReal (volModel n (lvbK n) r)}

/-- `y ↦ ν (B_r(y))` is lower semicontinuous: its sublevel sets are closed. -/
theorem isClosed_measure_ball_le (ν : Measure X) (r : ℝ) (c : ℝ≥0∞) :
    IsClosed {y : X | ν (ball y r) ≤ c} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  have hy' : c < ν (ball y r) := not_le.1 hy
  have hr : 0 < r := by
    by_contra h
    rw [Metric.ball_eq_empty.2 (not_lt.1 h), measure_empty] at hy'
    exact absurd hy' (not_lt.2 zero_le)
  set a : ℕ → ℝ := fun k ↦ r - r / (k + 1) with ha
  have hmono : Monotone fun k ↦ ball y (a k) := fun k l hkl ↦ by
    refine ball_subset_ball ?_
    simp only [ha]
    have : r / ((l : ℝ) + 1) ≤ r / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
    linarith
  have hU : ball y r = ⋃ k, ball y (a k) := by
    refine subset_antisymm (fun z hz ↦ ?_) (iUnion_subset fun k ↦ ball_subset_ball (by
      simp only [ha]; have : 0 ≤ r / ((k : ℝ) + 1) := by positivity
      linarith))
    rw [mem_ball] at hz
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (r - dist z y) / r from by
      apply div_pos <;> linarith)
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [mem_ball]
    simp only [ha]
    rw [lt_div_iff₀ hr] at hk
    have : r / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) * r := by ring
    linarith
  rw [hU, hmono.measure_iUnion] at hy'
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 hy'
  have hδ : 0 < r - a k := by simp only [ha]; have : 0 < r / ((k : ℝ) + 1) := by positivity
                              linarith
  refine ⟨r - a k, hδ, fun y' hy'' ↦ ?_⟩
  show ¬ ν (ball y' r) ≤ c
  refine not_le.2 (lt_of_lt_of_le hk (measure_mono fun z hz ↦ ?_))
  rw [mem_ball] at hz hy'' ⊢
  have := dist_triangle z y y'
  rw [dist_comm y y'] at this
  linarith

theorem isClosed_densitySublevel (n : ℕ) (ν : Measure X) (q : ℝ≥0) :
    IsClosed (densitySublevel n ν q) := by
  have : densitySublevel n ν q = ⋂ r ∈ Ioi (0 : ℝ),
      {y : X | ν (ball y r) ≤ q * ENNReal.ofReal (volModel n (lvbK n) r)} := by
    ext y; simp [densitySublevel]
  rw [this]
  exact isClosed_biInter fun r _ ↦ isClosed_measure_ball_le ν r _

theorem mem_densitySublevel_iff {n : ℕ} (hn : 1 ≤ n) (ν : Measure X) (q : ℝ≥0) (y : X) :
    y ∈ densitySublevel n ν q ↔ limitDensity n ν y ≤ q := by
  simp only [densitySublevel, limitDensity, Set.mem_ofPred_eq, iSup_le_iff, gt_iff_lt]
  refine forall_congr' fun r ↦ forall_congr' fun hr ↦ ?_
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (lvbVol_pos hn hr)).ne' ENNReal.ofReal_ne_top]

variable {n : ℕ} {ν : Measure X} {x : X}

theorem limitDensity_le_one (h : IsBGMeasure n ν x) (y : X) : limitDensity n ν y ≤ 1 := by
  refine iSup₂_le fun r hr ↦ ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact h.ball_le y r hr.le

theorem limitDensity_pos (h : IsBGMeasure n ν x) (y : X) : 0 < limitDensity n ν y := by
  obtain ⟨c, hc, hl⟩ := h.lower_ball (dist x y)
  have h1 := hl y le_rfl 1 one_pos le_rfl
  refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun r (_ : r > 0) ↦
    ν (ball y r) / ENNReal.ofReal (volModel n (lvbK n) r)) 1 one_pos)
  refine ENNReal.div_pos ?_ ENNReal.ofReal_ne_top
  refine ne_of_gt (lt_of_lt_of_le ?_ h1)
  simpa using hc

theorem ratio_antitone (h : IsBGMeasure n ν x) (hn : 1 ≤ n) (y : X) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    ν (ball y R) / ENNReal.ofReal (volModel n (lvbK n) R) ≤
      ν (ball y r) / ENNReal.ofReal (volModel n (lvbK n) r) := by
  have hR : 0 < R := hr.trans_le hrR
  have h0r : ENNReal.ofReal (volModel n (lvbK n) r) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lvbVol_pos hn hr)).ne'
  have h0R : ENNReal.ofReal (volModel n (lvbK n) R) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lvbVol_pos hn hR)).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0r) (Or.inl ENNReal.ofReal_ne_top),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff h0R ENNReal.ofReal_ne_top]
  exact h.ratio_anti y r R hr hrR

theorem tendsto_ratio_limitDensity (h : IsBGMeasure n ν x) (hn : 1 ≤ n) (y : X) :
    Tendsto (fun r : ℝ ↦ ν (ball y r) / ENNReal.ofReal (volModel n (lvbK n) r)) (𝓝[>] 0)
      (𝓝 (limitDensity n ν y)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨r₀, hr₀⟩ := lt_iSup_iff.1 ha
    obtain ⟨hr₀pos, hr₀a⟩ := lt_iSup_iff.1 hr₀
    filter_upwards [Ioo_mem_nhdsGT hr₀pos] with r hr
    exact lt_of_lt_of_le hr₀a (ratio_antitone h hn y hr.1 hr.2.le)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact lt_of_le_of_lt (le_iSup₂ (f := fun r (_ : r > 0) ↦
      ν (ball y r) / ENNReal.ofReal (volModel n (lvbK n) r)) r hr) hb

end RicciGeometry
