module

public import RicciGeometry.Comparison.LimitMeasureBGModel
public import RicciGeometry.Comparison.Corollary1621Comap

/-!
# Bishop–Gromov package for the limit measure, core

Abstract setting (no manifolds): measures `m i` on metric spaces `A i`, isometric embeddings
`Ψi i : A i → Z`, push-forwards `ν_j := (m (ms j)).map (Ψi (ms j))`, and a measure `μ` on `Z` with the
portmanteau inequalities along `ms` (`IsPushforwardLimit`, the output of
`MeasuredCompactness.exists_subseq_vague_limit`).

* `LimitBGInput n m` — the Bishop–Gromov inputs on `m i`: `m i (B_s) ≤ V(s)` and the ratio
  monotonicity `m i (B_R) V(r) ≤ m i (B_r) V(R)` for `r ≤ R`, `V = volModel n (lvbK n)`;
* `limit_ball_le_vol`, `limit_ratio_anti` for `μ` at centres `w` that are approximated by
  the images `Ψi i (A i)` (`NearPoint`);
* `comap_ball_eq`, `comap_closedBall_eq` — for `ν := μ.comap Ψ` with `μ` carried by `range Ψ`:
  `ν (B_r(y)) = μ (B_r(Ψ y))`, and the same for closed balls.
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

/-- `μ` satisfies the portmanteau inequalities for the push-forwards of `m (ms j)` to `Z`
(bounded open sets: `liminf`; bounded closed sets: `limsup`). -/
structure IsPushforwardLimit (m : ∀ i, Measure (A i)) (Ψi : ∀ i, A i → Z) (ms : ℕ → ℕ)
    (μ : Measure Z) : Prop where
  open_le : ∀ U : Set Z, IsOpen U → Bornology.IsBounded U →
    μ U ≤ liminf (fun j ↦ (m (ms j)).map (Ψi (ms j)) U) atTop
  le_closed : ∀ F : Set Z, IsClosed F → Bornology.IsBounded F →
    limsup (fun j ↦ (m (ms j)).map (Ψi (ms j)) F) atTop ≤ μ F

/-- `w : Z` is approximated by the images of the `A i`. -/
def NearPoint (Ψi : ∀ i, A i → Z) (w : Z) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, ∃ b : A i, dist (Ψi i b) w ≤ ε

/-- Bishop–Gromov inputs on the measures `m i` for the model `V = volModel n (lvbK n)`. -/
structure LimitBGInput (n : ℕ) (m : ∀ i, Measure (A i)) : Prop where
  ball_le : ∀ i (a : A i) (s : ℝ), 0 ≤ s →
    m i (ball a s) ≤ ENNReal.ofReal (volModel n (lvbK n) s)
  ratio : ∀ i (a : A i) (r R : ℝ), 0 < r → r ≤ R →
    m i (ball a R) * ENNReal.ofReal (volModel n (lvbK n) r) ≤
      m i (ball a r) * ENNReal.ofReal (volModel n (lvbK n) R)

variable {n : ℕ} {m : ∀ i, Measure (A i)} {Ψi : ∀ i, A i → Z} {ms : ℕ → ℕ} {μ : Measure Z}

/-- **A2.** `μ (B_r(w)) ≤ V(r)`. -/
theorem limit_ball_le_vol (hΨi : ∀ i, Isometry (Ψi i)) (hms : StrictMono ms)
    (hI : LimitBGInput n m) (hL : IsPushforwardLimit m Ψi ms μ) {w : Z} (hw : NearPoint Ψi w)
    {r : ℝ} (hr : 0 ≤ r) : μ (ball w r) ≤ ENNReal.ofReal (volModel n (lvbK n) r) := by
  have h : ∀ ε > 0, μ (ball w r) ≤ ENNReal.ofReal (volModel n (lvbK n) (r + 1 * ε)) := by
    intro ε hε
    have := measure_ball_le_of_near hΨi m (fun s ↦ ENNReal.ofReal (volModel n (lvbK n) s))
      (fun i a s hs ↦ hI.ball_le i a s hs) hms.tendsto_atTop hL.open_le w hr hε.le (hw ε hε)
    simpa using this
  exact ge_of_tendsto (tendsto_ofReal_lvbVol_shift n r 1 |>.congr' (by simp))
    (eventually_nhdsWithin_of_forall fun ε hε ↦ h ε hε) |>.trans_eq (by simp)

theorem limit_ball_ne_top (hΨi : ∀ i, Isometry (Ψi i)) (hms : StrictMono ms)
    (hI : LimitBGInput n m) (hL : IsPushforwardLimit m Ψi ms μ) {w : Z} (hw : NearPoint Ψi w)
    (r : ℝ) : μ (ball w r) ≠ ⊤ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 hr, measure_empty]; exact ENNReal.zero_ne_top
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (limit_ball_le_vol hΨi hms hI hL hw hr.le)

theorem limit_closedBall_ne_top (hΨi : ∀ i, Isometry (Ψi i)) (hms : StrictMono ms)
    (hI : LimitBGInput n m) (hL : IsPushforwardLimit m Ψi ms μ) {w : Z} (hw : NearPoint Ψi w)
    (r : ℝ) : μ (closedBall w r) ≠ ⊤ :=
  ne_top_of_le_ne_top (limit_ball_ne_top hΨi hms hI hL hw (max r 0 + 1))
    (measure_mono (closedBall_subset_ball (by linarith [le_max_left r 0])))

/-- The finite-level chain behind A1. -/
theorem limit_ratio_aux (hΨi : ∀ i, Isometry (Ψi i)) (hms : StrictMono ms)
    (hI : LimitBGInput n m) (hL : IsPushforwardLimit m Ψi ms μ) {w : Z}
    (hw : NearPoint Ψi w) {r' R ε : ℝ} (hr' : 0 < r') (hε : 0 < ε) (hrR : r' ≤ R + ε) :
    μ (ball w R) * ENNReal.ofReal (volModel n (lvbK n) r') ≤
      μ (closedBall w (r' + ε)) * ENNReal.ofReal (volModel n (lvbK n) (R + ε)) := by
  set c1 := ENNReal.ofReal (volModel n (lvbK n) r') with hc1
  set c2 := ENNReal.ofReal (volModel n (lvbK n) (R + ε)) with hc2
  set P : ℕ → Set Z → ℝ≥0∞ := fun j S ↦ (m (ms j)).map (Ψi (ms j)) S with hP
  have hev : ∀ᶠ j in atTop, P j (ball w R) * c1 ≤ P j (closedBall w (r' + ε)) * c2 := by
    filter_upwards [hms.tendsto_atTop.eventually (hw ε hε)] with j ⟨b, hb⟩
    have h1 : P j (ball w R) ≤ m (ms j) (ball b (R + ε)) := by
      simp only [hP]
      rw [Measure.map_apply (hΨi _).continuous.measurable measurableSet_ball]
      refine measure_mono fun y hy ↦ ?_
      rw [mem_preimage, mem_ball] at hy
      rw [mem_ball, ← (hΨi _).dist_eq]
      have := dist_triangle (Ψi (ms j) y) w (Ψi (ms j) b)
      rw [dist_comm w] at this
      linarith
    have h2 : m (ms j) (ball b r') ≤ P j (closedBall w (r' + ε)) := by
      simp only [hP]
      rw [Measure.map_apply (hΨi _).continuous.measurable isClosed_closedBall.measurableSet]
      refine measure_mono fun y hy ↦ ?_
      rw [mem_ball] at hy
      rw [mem_preimage, mem_closedBall]
      have := dist_triangle (Ψi (ms j) y) (Ψi (ms j) b) w
      rw [(hΨi _).dist_eq] at this
      linarith
    calc P j (ball w R) * c1 ≤ m (ms j) (ball b (R + ε)) * c1 := by gcongr
      _ ≤ m (ms j) (ball b r') * c2 := hI.ratio _ b r' (R + ε) hr' hrR
      _ ≤ P j (closedBall w (r' + ε)) * c2 := by gcongr
  have hc1top : c1 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc2top : c2 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlo := hL.open_le (ball w R) isOpen_ball Metric.isBounded_ball
  have hup := hL.le_closed (closedBall w (r' + ε)) isClosed_closedBall Metric.isBounded_closedBall
  have key : c1 * liminf (fun j ↦ P j (ball w R)) atTop ≤
      c2 * limsup (fun j ↦ P j (closedBall w (r' + ε))) atTop := by
    rw [← ENNReal.liminf_mul_const_of_ne_top hc1top, ← ENNReal.limsup_mul_const_of_ne_top hc2top]
    exact (liminf_le_liminf hev).trans liminf_le_limsup
  calc μ (ball w R) * c1 = c1 * μ (ball w R) := mul_comm _ _
    _ ≤ c1 * liminf (fun j ↦ P j (ball w R)) atTop := by gcongr
    _ ≤ c2 * limsup (fun j ↦ P j (closedBall w (r' + ε))) atTop := key
    _ ≤ c2 * μ (closedBall w (r' + ε)) := by gcongr
    _ = μ (closedBall w (r' + ε)) * c2 := mul_comm _ _

/-- **A1.** Ratio monotonicity for the limit measure: `μ (B_R(w)) V(r) ≤ μ (B_r(w)) V(R)`,
`0 < r ≤ R`. -/
theorem limit_ratio_anti (hΨi : ∀ i, Isometry (Ψi i)) (hms : StrictMono ms)
    (hI : LimitBGInput n m) (hL : IsPushforwardLimit m Ψi ms μ) {w : Z}
    (hw : NearPoint Ψi w) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μ (ball w R) * ENNReal.ofReal (volModel n (lvbK n) r) ≤
      μ (ball w r) * ENNReal.ofReal (volModel n (lvbK n) R) := by
  have hR : 0 ≤ R := hr.le.trans hrR
  have hfR := limit_ball_ne_top hΨi hms hI hL hw R
  have hfr := limit_ball_ne_top hΨi hms hI hL hw r
  have hf : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      μ (ball w R) * ENNReal.ofReal (volModel n (lvbK n) (r + (-2) * ε)) ≤
        μ (ball w r) * ENNReal.ofReal (volModel n (lvbK n) (R + ε)) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r / 2)] with ε hε
    have h := limit_ratio_aux hΨi hms hI hL hw (r' := r + (-2) * ε) (R := R) (ε := ε)
      (by linarith [hε.2]) hε.1 (by linarith [hε.1])
    have hsub : closedBall w (r + -2 * ε + ε) ⊆ ball w r :=
      closedBall_subset_ball (by linarith [hε.1])
    refine h.trans ?_
    gcongr
  refine le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul (tendsto_ofReal_lvbVol_shift n r (-2)) (Or.inr hfR))
    (ENNReal.Tendsto.const_mul (by simpa using tendsto_ofReal_lvbVol_shift n R 1) (Or.inr hfr)) hf

end Abstract

section Comap

variable {X : Type v} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  {Z : Type w} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Ψ : X → Z}

theorem comap_apply_preimage (hΨ : Isometry Ψ) {μ : Measure Z} (hconc : μ (range Ψ)ᶜ = 0)
    (S : Set Z) : μ.comap Ψ (Ψ ⁻¹' S) = μ S := by
  rw [(measurableEmbedding_of_isometry hΨ).comap_apply, image_preimage_eq_inter_range,
    measure_inter_conull hconc]

theorem comap_ball_eq (hΨ : Isometry Ψ) {μ : Measure Z} (hconc : μ (range Ψ)ᶜ = 0) (y : X)
    (r : ℝ) : μ.comap Ψ (ball y r) = μ (ball (Ψ y) r) := by
  rw [← hΨ.preimage_ball, comap_apply_preimage hΨ hconc]

theorem comap_closedBall_eq (hΨ : Isometry Ψ) {μ : Measure Z} (hconc : μ (range Ψ)ᶜ = 0) (y : X)
    (r : ℝ) : μ.comap Ψ (closedBall y r) = μ (closedBall (Ψ y) r) := by
  rw [← hΨ.preimage_closedBall, comap_apply_preimage hΨ hconc]

end Comap

end RicciGeometry
