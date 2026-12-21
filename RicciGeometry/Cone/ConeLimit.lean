module

public import RicciGeometry.Cone.ConeConstruction
public import RicciGeometry.GromovHausdorff.Convergence
public import RicciGeometry.GromovHausdorff.LimitUnique

/-!
# Passing the cosine law and (37) to a pointed GH limit (lecture notes, §18.6)

Lecture notes, §18.6 (p. 127): after passing to a subsequence, `(M_j, p_j) → (X, x)`; Step 1
passes Lemma 18.11 / (37) to the limit and Step 2 ("This holds by approximation, thanks to
Lemma 18.10") passes the cosine identity to the limit. This file proves both passages for an
arbitrary sequence of pointed metric spaces converging in the diagonal-map form
`PointedGHCloseConverges` (equivalent to Definition 9.6 for proper spaces):

* `cos_eq_of_pointedGHCloseConverges` — if the comparison cosines at the base points are
  `τ`-constant along `η`-aligned triples of the annuli `{ε < d < 1}` for all large `i`, then in the
  limit they are constant along aligned triples of the punctured unit ball;
* `extend_of_pointedGHCloseConverges` — if (37) holds with every `τ` for all large `i`, then in a
  proper limit every point `a` of the punctured unit ball lies on a segment from the base point
  to a point at distance `1`;
* `isConeLimitData_of_pointedGHCloseConverges` — together with a geodesic limit, the hypotheses
  `IsConeLimitData` of the cone construction (`RicciGeometry/Cone/ConeConstruction.lean`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature

section Lift

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {Y : Type v} [MetricSpace Y]

/-- `s` lifts `w` along the approximations `f i` (eventually in `B̄_{T i}(x i)`, with
`d(f i (s i), w) ≤ ε i`). -/
def IsLift (x : ∀ i, X i) (T ε : ℕ → ℝ) (f : ∀ i, X i → Y) (s : ∀ i, X i) (w : Y) : Prop :=
  ∀ᶠ i in atTop, s i ∈ closedBall (x i) (T i) ∧ dist (f i (s i)) w ≤ ε i

variable {x : ∀ i, X i} {y : Y} {T ε : ℕ → ℝ} {f : ∀ i, X i → Y}

theorem exists_isLift (hT : Tendsto T atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ᶠ i in atTop, ∀ w ∈ closedBall y (T i - ε i), ∃ a ∈ closedBall (x i) (T i),
      dist (f i a) w ≤ ε i) (w : Y) : ∃ s : ∀ i, X i, IsLift x T ε f s w := by
  classical
  let P : ∀ i, Prop := fun i ↦ ∃ a ∈ closedBall (x i) (T i), dist (f i a) w ≤ ε i
  refine ⟨fun i ↦ if h : P i then Classical.choose h else x i, ?_⟩
  have h1 : ∀ᶠ i in atTop, dist y w + 1 ≤ T i := hT.eventually (eventually_ge_atTop _)
  have h2 : ∀ᶠ i in atTop, ε i < 1 := hε.eventually (gt_mem_nhds one_pos)
  filter_upwards [hf, h1, h2] with i hi h1i h2i
  have hP : P i := hi w (by rw [mem_closedBall, dist_comm]; linarith)
  simp only [hP, ↓reduceDIte]
  exact Classical.choose_spec hP

theorem isLift_base (hT : Tendsto T atTop atTop) (hf : ∀ᶠ i in atTop, dist (f i (x i)) y ≤ ε i) :
    IsLift x T ε f x y := by
  filter_upwards [hf, hT.eventually (eventually_ge_atTop 0)] with i hi hTi
  exact ⟨mem_closedBall_self hTi, hi⟩

theorem tendsto_dist_of_isLift (hε : Tendsto ε atTop (𝓝 0))
    (hd : ∀ᶠ i in atTop, DistortionLE (f i) (closedBall (x i) (T i)) (ε i)) {s s' : ∀ i, X i}
    {w w' : Y} (hs : IsLift x T ε f s w) (hs' : IsLift x T ε f s' w') :
    Tendsto (fun i ↦ dist (s i) (s' i)) atTop (𝓝 (dist w w')) := by
  refine tendsto_of_abs_sub_le (e := fun i ↦ 3 * ε i) (by simpa using hε.const_mul 3) ?_
  filter_upwards [hd, hs, hs'] with i hdi ⟨hsT, hsw⟩ ⟨hsT', hsw'⟩
  have k1 := hdi _ hsT _ hsT'
  have k2 : |dist (f i (s i)) (f i (s' i)) - dist w w'| ≤
      dist (f i (s i)) w + dist (f i (s' i)) w' := by
    have := dist_dist_dist_le (f i (s i)) (f i (s' i)) w w'
    rwa [Real.dist_eq] at this
  calc |dist (s i) (s' i) - dist w w'|
      ≤ |dist (f i (s i)) (f i (s' i)) - dist (s i) (s' i)| +
          |dist (f i (s i)) (f i (s' i)) - dist w w'| := by
        exact (abs_sub_le _ (dist (f i (s i)) (f i (s' i))) _).trans_eq
          (by rw [abs_sub_comm (dist (s i) (s' i))])
    _ ≤ ε i + (ε i + ε i) := add_le_add k1 (k2.trans (add_le_add hsw hsw'))
    _ = 3 * ε i := by ring

end Lift

section Limit

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {x : ∀ i, X i} {Y : Type v} [MetricSpace Y]
  {y : Y}

theorem tendsto_cosAngle {u v w : ℕ → ℝ} {a b c : ℝ} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) (hw : Tendsto w atTop (𝓝 c)) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun i ↦ (u i ^ 2 + v i ^ 2 - w i ^ 2) / (2 * u i * v i)) atTop
      (𝓝 ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))) :=
  (((hu.pow 2).add (hv.pow 2)).sub (hw.pow 2)).div ((tendsto_const_nhds.mul hu).mul hv)
    (by positivity)

theorem eq_of_forall_abs_sub_le {A B : ℝ} (h : ∀ τ > 0, |A - B| ≤ τ) : A = B := by
  by_contra hne
  have hpos : 0 < |A - B| := abs_pos.2 (sub_ne_zero.2 hne)
  have := h (|A - B| / 2) (by positivity)
  linarith

/-- **Lemma 18.10 in the limit** (p. 128, "This holds by approximation, thanks to Lemma 18.10"). -/
theorem cos_eq_of_pointedGHCloseConverges (h : PointedGHCloseConverges x y)
    (h1810 : ∀ τ > 0, ∀ ε > 0, ∃ η > 0, ∀ᶠ i in atTop, ∀ a b c : X i,
      ε < dist (x i) a → dist (x i) a < 1 → ε < dist (x i) b → dist (x i) b < 1 →
      ε < dist (x i) c → dist (x i) c < 1 → |dist (x i) c - (dist (x i) a + dist a c)| < η →
      |cosAngle (x i) b a - cosAngle (x i) b c| ≤ τ)
    (a b c : Y) (ha : PuncturedUnit y a) (hb : PuncturedUnit y b) (hc : PuncturedUnit y c)
    (hal : dist y a + dist a c = dist y c) : cosAngle y b a = cosAngle y b c := by
  obtain ⟨T, ε, f, hT, hε, hev⟩ := h
  have hf0 : ∀ᶠ i in atTop, dist (f i (x i)) y ≤ ε i := hev.mono fun i hi ↦ hi.1
  have hd : ∀ᶠ i in atTop, DistortionLE (f i) (closedBall (x i) (T i)) (ε i) :=
    hev.mono fun i hi ↦ hi.2.1
  have hs : ∀ᶠ i in atTop, ∀ w ∈ closedBall y (T i - ε i), ∃ a ∈ closedBall (x i) (T i),
      dist (f i a) w ≤ ε i := hev.mono fun i hi ↦ hi.2.2
  have h0 := isLift_base hT hf0
  obtain ⟨sa, ha'⟩ := exists_isLift hT hε hs a
  obtain ⟨sb, hb'⟩ := exists_isLift hT hε hs b
  obtain ⟨sc, hc'⟩ := exists_isLift hT hε hs c
  have txa := tendsto_dist_of_isLift hε hd h0 ha'
  have txb := tendsto_dist_of_isLift hε hd h0 hb'
  have txc := tendsto_dist_of_isLift hε hd h0 hc'
  have tba := tendsto_dist_of_isLift hε hd hb' ha'
  have tbc := tendsto_dist_of_isLift hε hd hb' hc'
  have tac := tendsto_dist_of_isLift hε hd ha' hc'
  refine eq_of_forall_abs_sub_le fun τ hτ ↦ ?_
  set ε₀ := min (dist y a) (min (dist y b) (dist y c)) / 2 with hε₀
  have hε₀0 : 0 < ε₀ := by
    have := lt_min ha.1 (lt_min hb.1 hc.1)
    positivity
  have hε₀a : ε₀ < dist y a := by
    have := min_le_left (dist y a) (min (dist y b) (dist y c)); linarith [ha.1]
  have hε₀b : ε₀ < dist y b := by
    have := (min_le_right (dist y a) (min (dist y b) (dist y c))).trans (min_le_left _ _)
    linarith [hb.1]
  have hε₀c : ε₀ < dist y c := by
    have := (min_le_right (dist y a) (min (dist y b) (dist y c))).trans (min_le_right _ _)
    linarith [hc.1]
  obtain ⟨η, hη, hP⟩ := h1810 τ hτ ε₀ hε₀0
  have tal : Tendsto (fun i ↦ |dist (x i) (sc i) - (dist (x i) (sa i) + dist (sa i) (sc i))|)
      atTop (𝓝 |dist y c - (dist y a + dist a c)|) := (txc.sub (txa.add tac)).abs
  rw [hal, sub_self, abs_zero] at tal
  have e1 := txa.eventually (lt_mem_nhds hε₀a)
  have e2 := txa.eventually (gt_mem_nhds ha.2)
  have e3 := txb.eventually (lt_mem_nhds hε₀b)
  have e4 := txb.eventually (gt_mem_nhds hb.2)
  have e5 := txc.eventually (lt_mem_nhds hε₀c)
  have e6 := txc.eventually (gt_mem_nhds hc.2)
  have e7 := tal.eventually (gt_mem_nhds hη)
  have hlim : Tendsto (fun i ↦ |cosAngle (x i) (sb i) (sa i) - cosAngle (x i) (sb i) (sc i)|)
      atTop (𝓝 |cosAngle y b a - cosAngle y b c|) := by
    refine ((tendsto_cosAngle txb txa tba hb.1 ha.1).sub
      (tendsto_cosAngle txb txc tbc hb.1 hc.1)).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [hP, e1, e2, e3, e4, e5, e6, e7] with i hi k1 k2 k3 k4 k5 k6 k7
  exact hi _ _ _ k1 k2 k3 k4 k5 k6 k7

/-- **(37) in the limit** (Step 1, p. 127): every point of the punctured unit ball of a proper
limit lies on a segment from the base point to a point at distance `1`. -/
theorem extend_of_pointedGHCloseConverges [ProperSpace Y] (h : PointedGHCloseConverges x y)
    (h37 : ∀ τ > 0, ∀ ε > 0, ∀ᶠ i in atTop, ∀ a : X i, ε < dist (x i) a → dist (x i) a < 1 →
      ∃ w : X i, |dist (x i) a + dist a w - dist (x i) w| + |dist a w - (1 - dist (x i) a)| < τ)
    (a : Y) (ha : PuncturedUnit y a) : ∃ w : Y, dist y w = 1 ∧ dist y a + dist a w = 1 := by
  obtain ⟨T, ε, f, hT, hε, hev⟩ := h
  have hf0 : ∀ᶠ i in atTop, dist (f i (x i)) y ≤ ε i := hev.mono fun i hi ↦ hi.1
  have hd : ∀ᶠ i in atTop, DistortionLE (f i) (closedBall (x i) (T i)) (ε i) :=
    hev.mono fun i hi ↦ hi.2.1
  have hs : ∀ᶠ i in atTop, ∀ w ∈ closedBall y (T i - ε i), ∃ a ∈ closedBall (x i) (T i),
      dist (f i a) w ≤ ε i := hev.mono fun i hi ↦ hi.2.2
  have h0 := isLift_base hT hf0
  obtain ⟨sa, ha'⟩ := exists_isLift hT hε hs a
  have txa := tendsto_dist_of_isLift hε hd h0 ha'
  set g : Y → ℝ := fun w ↦ |dist y a + dist a w - dist y w| + |dist a w - (1 - dist y a)|
    with hg
  have hgc : Continuous g := by
    simp only [hg]
    fun_prop
  -- approximate minimizers
  have happrox : ∀ τ > 0, τ ≤ 1 → ∃ w ∈ closedBall y 4, g w ≤ τ := by
    intro τ hτ hτ1
    have hε₀ : 0 < dist y a / 2 := by linarith [ha.1]
    have e0 := h37 (τ / 2) (by linarith) (dist y a / 2) hε₀
    have e1 := txa.eventually (lt_mem_nhds (show dist y a / 2 < dist y a by linarith [ha.1]))
    have e2 := txa.eventually (gt_mem_nhds ha.2)
    have e3 : ∀ᶠ i in atTop, ε i ≤ τ / 64 := hε.eventually (ge_mem_nhds (by linarith))
    have e4 : ∀ᶠ i in atTop, (4 : ℝ) ≤ T i := hT.eventually (eventually_ge_atTop _)
    obtain ⟨i, hi0, hi1, hi2, hi3, hi4, ⟨hxT, hx⟩, ⟨haT, haf⟩, hdi⟩ :=
      (e0.and (e1.and (e2.and (e3.and (e4.and (h0.and (ha'.and hd))))))).exists
    obtain ⟨w, hw⟩ := hi0 (sa i) hi1 hi2
    have hw2 := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hw
    obtain ⟨hw2a, hw2b⟩ := abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg
      (dist (x i) (sa i) + dist (sa i) w - dist (x i) w))) hw)
    have hε0 : 0 ≤ ε i := le_trans dist_nonneg hx
    have hwT : w ∈ closedBall (x i) (T i) := by
      rw [mem_closedBall, dist_comm]
      linarith [dist_triangle (x i) (sa i) w]
    have k1 := hdi _ hwT _ haT
    have k2 := hdi _ hwT _ hxT
    have k3 := hdi _ haT _ hxT
    rw [abs_le] at k1 k2 k3
    obtain ⟨k1a, k1b⟩ := k1
    obtain ⟨k2a, k2b⟩ := k2
    obtain ⟨k3a, k3b⟩ := k3
    have q9 := dist_triangle (f i (sa i)) a y
    have c1 := dist_comm (f i w) y
    have c2 := dist_comm w (x i)
    have c3 := dist_comm w (sa i)
    have c4 := dist_comm (sa i) (x i)
    have c5 := dist_comm (f i w) a
    have c6 := dist_comm (f i (sa i)) a
    have c7 := dist_comm (f i (x i)) y
    have c8 := dist_comm (f i (sa i)) y
    have c9 := dist_comm a y
    have c10 := dist_comm (f i (sa i)) (f i (x i))
    have c11 := dist_comm (f i w) (f i (sa i))
    have c12 := dist_comm (f i w) (f i (x i))
    -- distances in the limit
    have q1 := dist_triangle (f i w) (f i (sa i)) a
    have q2 := dist_triangle (f i w) a (f i (sa i))
    have q3 := dist_triangle (f i w) (f i (x i)) y
    have q4 := dist_triangle (f i w) y (f i (x i))
    have q5 := dist_triangle (f i (sa i)) (f i (x i)) y
    have q6 := dist_triangle (f i (sa i)) y (f i (x i))
    have q7 := dist_triangle y (f i (sa i)) a
    have q8 := dist_triangle (f i (sa i)) y a
    refine ⟨f i w, ?_, ?_⟩
    · rw [mem_closedBall, dist_comm]
      have := dist_triangle (x i) (sa i) w
      linarith
    · have r1 : |dist y a + dist a (f i w) - dist y (f i w)| ≤
          |dist (x i) (sa i) + dist (sa i) w - dist (x i) w| + 12 * ε i := by
        have := abs_sub_abs_le_abs_sub (dist y a + dist a (f i w) - dist y (f i w))
          (dist (x i) (sa i) + dist (sa i) w - dist (x i) w)
        have : |(dist y a + dist a (f i w) - dist y (f i w)) -
            (dist (x i) (sa i) + dist (sa i) w - dist (x i) w)| ≤ 12 * ε i := by
          rw [abs_le]
          constructor <;>
            linarith
        linarith
      have r2 : |dist a (f i w) - (1 - dist y a)| ≤
          |dist (sa i) w - (1 - dist (x i) (sa i))| + 12 * ε i := by
        have := abs_sub_abs_le_abs_sub (dist a (f i w) - (1 - dist y a))
          (dist (sa i) w - (1 - dist (x i) (sa i)))
        have : |(dist a (f i w) - (1 - dist y a)) - (dist (sa i) w - (1 - dist (x i) (sa i)))| ≤
            12 * ε i := by
          rw [abs_le]
          constructor <;>
            linarith
        linarith
      simp only [hg]
      linarith
  -- an exact minimizer
  obtain ⟨w₀, hw₀K, hmin⟩ := (isCompact_closedBall y 4).exists_isMinOn
    ⟨y, mem_closedBall_self (by norm_num)⟩ hgc.continuousOn
  have hg0 : g w₀ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun τ hτ ↦ ?_) (by simp only [hg]; positivity)
    obtain ⟨w, hwK, hw⟩ := happrox (min τ 1) (lt_min hτ one_pos) (min_le_right _ _)
    have : g w₀ ≤ g w := hmin hwK
    linarith [min_le_left τ 1]
  simp only [hg] at hg0
  have hA := abs_nonneg (dist y a + dist a w₀ - dist y w₀)
  have hB := abs_nonneg (dist a w₀ - (1 - dist y a))
  have hA0 : |dist y a + dist a w₀ - dist y w₀| = 0 := by linarith
  have hB0 : |dist a w₀ - (1 - dist y a)| = 0 := by linarith
  rw [abs_eq_zero, sub_eq_zero] at hA0 hB0
  exact ⟨w₀, by linarith, by linarith⟩

/-- **The limit space satisfies the hypotheses of the cone construction** (pp. 127–128). -/
theorem isConeLimitData_of_pointedGHCloseConverges [ProperSpace Y] (hY : IsGeodesicSpace Y)
    (h : PointedGHCloseConverges x y)
    (h1810 : ∀ τ > 0, ∀ ε > 0, ∃ η > 0, ∀ᶠ i in atTop, ∀ a b c : X i,
      ε < dist (x i) a → dist (x i) a < 1 → ε < dist (x i) b → dist (x i) b < 1 →
      ε < dist (x i) c → dist (x i) c < 1 → |dist (x i) c - (dist (x i) a + dist a c)| < η →
      |cosAngle (x i) b a - cosAngle (x i) b c| ≤ τ)
    (h37 : ∀ τ > 0, ∀ ε > 0, ∀ᶠ i in atTop, ∀ a : X i, ε < dist (x i) a → dist (x i) a < 1 →
      ∃ w : X i, |dist (x i) a + dist a w - dist (x i) w| + |dist a w - (1 - dist (x i) a)| < τ) :
    IsConeLimitData y :=
  ⟨hY, cos_eq_of_pointedGHCloseConverges h h1810, extend_of_pointedGHCloseConverges h h37⟩

end Limit

end RicciGeometry
