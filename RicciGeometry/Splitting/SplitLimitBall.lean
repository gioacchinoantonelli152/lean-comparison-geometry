module

public import RicciGeometry.Splitting.SplitLimitChain
public import RicciGeometry.GromovHausdorff.Pointed

/-!
# The unit ball of the limit is a ball of `Z × ℝᵏ` (conclusion of the proof of Theorem 17.1)

Under `SplitLimitHyp o u L` on a complete space `Y`, with `Z` the completion of the level set
`u⁻¹(0)` with its chain metric (`RicciGeometry/Splitting/SplitLimitChain.lean`):

* `SplitLimitHyp.exists_levelPt_of_dist_lt` — the unit ball of `Z` around the base point consists
  of points of `u⁻¹(0) ∩ B_1(o)`, with the metric of `Y` (no new points inside the unit ball);
* **`SplitLimitHyp.exists_isometryEquiv_eball`** — `Z` is a complete length space and the open
  unit ball `B_1(o)` is isometric, base point to base point, to the open unit ball of
  `Z × ℝᵏ` (`ℓ²` product) around `(z, 0)`; the isometry is `b ↦ (π b, u(b))`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {Y : Type u} [MetricSpace Y] {k : ℕ}

theorem EBall.dist_eq_of_metric {o : Y} {r : ℝ} (a b : EBall o r) : dist a b = dist a.1 b.1 := by
  show (edist a.1 b.1).toReal = _
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]

theorem mem_eball_iff_dist_lt {X : Type*} [PseudoMetricSpace X] {o x : X} {r : ℝ} :
    x ∈ eball o (ENNReal.ofReal r) ↔ dist o x < r := by
  rw [mem_eball', edist_lt_ofReal]

namespace SplitLimitHyp

variable {o : Y} {u : Y → 𝔼 k} {L : ℝ} (H : SplitLimitHyp o u L)
include H

theorem continuousAt {q : Y} (hq : dist o q < 8) : ContinuousAt u q := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hL := H.L_nonneg
  refine ⟨min (8 - dist o q) (ε / (L + 1)), lt_min (by linarith) (by positivity), fun x hx ↦ ?_⟩
  have h1 : dist x q < 8 - dist o q := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : dist x q < ε / (L + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  have hox : dist o x < 8 := by
    have := dist_triangle o q x
    rw [dist_comm q x] at this
    linarith
  rw [dist_eq_norm]
  refine (H.lip x q hox hq).trans_lt ?_
  rw [lt_div_iff₀ (by linarith)] at h2
  nlinarith [dist_nonneg (x := x) (y := q)]

/-- **No new points in the unit ball of `Z`.** -/
theorem exists_levelPt_of_dist_lt [CompleteSpace Y]
    (ξ : UniformSpace.Completion (LevelPt o u))
    (hξ : dist ((LevelPt.base o u H.base : LevelPt o u) : UniformSpace.Completion (LevelPt o u)) ξ
      < 1) :
    ∃ a : LevelPt o u, dist o a.pt < 1 ∧ ξ = (a : UniformSpace.Completion (LevelPt o u)) := by
  set z : UniformSpace.Completion (LevelPt o u) := ↑(LevelPt.base o u H.base)
  set r := dist z ξ with hr
  set θ := (1 - r) / 3 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hr0 : 0 ≤ r := dist_nonneg
  choose a ha using fun m : ℕ ↦ UniformSpace.Completion.denseRange_coe.exists_dist_lt ξ
    (show 0 < θ / (m + 1) by positivity)
  have hθm : ∀ m : ℕ, θ / (m + 1) ≤ θ := fun m ↦ div_le_self hθ0.le (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  have hN : ∀ m, dist o (a m).pt ≤ r + θ := by
    intro m
    have h1 : dist o (a m).pt ≤ dist (LevelPt.base o u H.base) (a m) :=
      LevelPt.dist_pt_le (LevelPt.base o u H.base) (a m)
    have h2 : dist (LevelPt.base o u H.base) (a m) = dist z (a m) :=
      (UniformSpace.Completion.dist_eq _ _).symm
    have h3 := dist_triangle z ξ (a m)
    have := ha m
    have := hθm m
    linarith
  have hgood : ∀ m m', dist (a m).pt (a m').pt = dist (a m) (a m') := by
    intro m m'
    refine (LevelPt.dist_eq_of_good ?_).symm
    have := dist_triangle (a m).pt o (a m').pt
    rw [dist_comm (a m).pt o] at this
    linarith [hN m, hN m']
  have hcauchy : CauchySeq fun m ↦ (a m).pt := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN'⟩ := exists_nat_gt (2 * θ / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [hgood, ← UniformSpace.Completion.dist_eq]
    have h1 := dist_triangle (a n : UniformSpace.Completion (LevelPt o u)) ξ (a N)
    have h2 := ha n
    have h3 := ha N
    rw [dist_comm] at h2
    have hn' : θ / (n + 1) ≤ θ / (N + 1) := by
      gcongr
    have hNε : 2 * (θ / (N + 1)) < ε := by
      rw [div_lt_iff₀ hε] at hN'
      have : (0 : ℝ) < N + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ this]
      nlinarith
    linarith
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hoq : dist o q ≤ r + θ :=
    le_of_tendsto ((tendsto_const_nhds (x := o)).dist hq) (Eventually.of_forall hN)
  have hoq1 : dist o q < 1 := by rw [hθ] at hoq; linarith
  have huq : u q = 0 := by
    have ht := (H.continuousAt (by linarith : dist o q < 8)).tendsto.comp hq
    have h0 : (u ∘ fun m ↦ (a m).pt) = fun _ ↦ 0 := funext fun m ↦ (a m).zero
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  set qp : LevelPt o u := LevelPt.ofNear H.base huq (by linarith)
  refine ⟨qp, hoq1, ?_⟩
  have t1 : Tendsto (fun m ↦ (a m : UniformSpace.Completion (LevelPt o u))) atTop (𝓝 ξ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim0 : Tendsto (fun m : ℕ ↦ θ / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul θ
      simp only [mul_zero, mul_one_div] at this
      exact this
    refine squeeze_zero (g := fun m : ℕ ↦ θ / ((m : ℝ) + 1)) (fun _ ↦ dist_nonneg)
      (fun m ↦ ?_) hlim0
    rw [dist_comm]; exact (ha m).le
  have t2 : Tendsto (fun m ↦ (a m : UniformSpace.Completion (LevelPt o u))) atTop
      (𝓝 (qp : UniformSpace.Completion (LevelPt o u))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd : ∀ m, dist (a m : UniformSpace.Completion (LevelPt o u)) qp = dist (a m).pt q := by
      intro m
      rw [UniformSpace.Completion.dist_eq]
      refine LevelPt.dist_eq_of_good ?_
      have := dist_triangle (a m).pt o q
      rw [dist_comm (a m).pt o] at this
      show dist o (a m).pt + dist o q + dist (a m).pt q < 4
      linarith [hN m]
    simp_rw [hd]
    exact (tendsto_iff_dist_tendsto_zero).1 hq
  exact tendsto_nhds_unique t1 t2

/-- The point `π b` of the level set. -/
def lp {b : Y} (hb : dist o b < 1) : LevelPt o u :=
  LevelPt.ofNear H.base (H.projFull_spec hb).2 (lt_trans (H.projFull_spec hb).1 one_lt_two)

theorem lp_pt {b : Y} (hb : dist o b < 1) : (H.lp hb).pt = H.projFull b := rfl

theorem dist_lp {b b' : Y} (hb : dist o b < 1) (hb' : dist o b' < 1) :
    dist (H.lp hb) (H.lp hb') = dist (H.projFull b) (H.projFull b') := by
  refine LevelPt.dist_eq_of_good ?_
  rw [lp_pt, lp_pt]
  have h1 := (H.projFull_spec hb).1
  have h2 := (H.projFull_spec hb').1
  have := dist_triangle (H.projFull b) o (H.projFull b')
  rw [dist_comm (H.projFull b) o] at this
  linarith

theorem dist_sq_base {b : Y} (hb : dist o b < 1) :
    dist o b ^ 2 = dist o (H.projFull b) ^ 2 + ‖u b‖ ^ 2 := by
  have h := H.dist_sq_projFull (x := o) (y := b) (by simp) hb
  rwa [H.projFull_eq_self (by simp) H.base, H.base, zero_sub, norm_neg] at h

/-- **Theorem 17.1 in the limit** (notes pp. 111–112, all `k`): `Z` (the completion of the
level set with its chain metric) is a complete length space and `B_1(o)` is isometric to the
unit ball of `Z × ℝᵏ` around `(z, 0)`, base point to base point. -/
theorem exists_isometryEquiv_eball [CompleteSpace Y] :
    ∃ (Z : Type u) (_ : MetricSpace Z), CompleteSpace Z ∧ IsLengthSpace Z ∧ ∃ z : Z,
      ∃ e : EBall o 1 ≃ᵢ EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1,
        e (EBall.center o one_pos) = EBall.center _ one_pos := by
  set Z := UniformSpace.Completion (LevelPt o u)
  set z : Z := ↑(LevelPt.base o u H.base)
  have hlen : IsLengthSpace Z := isLengthSpace_of_approxMidpoint H.hasApproxMidpoints.completion
  have hdz : ∀ {b : Y} (hb : dist o b < 1),
      dist z (H.lp hb : Z) = dist o (H.projFull b) := by
    intro b hb
    rw [UniformSpace.Completion.dist_eq]
    refine (LevelPt.dist_eq_of_good ?_)
    show dist o o + dist o (H.projFull b) + dist o (H.projFull b) < 4
    have := (H.projFull_spec hb).1
    rw [dist_self]; linarith
  let G : ∀ b : Y, dist o b < 1 → WithLp 2 (Z × 𝔼 k) := fun b hb ↦
    WithLp.toLp 2 ((H.lp hb : Z), u b)
  have hGc : ∀ (b : Y) (hb : dist o b < 1), dist (WithLp.toLp 2 (z, (0 : 𝔼 k))) (G b hb) =
      dist o b := by
    intro b hb
    simp only [G]
    rw [dist_withLp_two]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hdz hb, dist_zero_left, ← H.dist_sq_base hb, Real.sqrt_sq dist_nonneg]
  have hGd : ∀ (b b' : Y) (hb : dist o b < 1) (hb' : dist o b' < 1),
      dist (G b hb) (G b' hb') = dist b b' := by
    intro b b' hb hb'
    simp only [G]
    rw [dist_withLp_two]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [UniformSpace.Completion.dist_eq, H.dist_lp, dist_eq_norm (u b),
      ← H.dist_sq_projFull hb hb', Real.sqrt_sq dist_nonneg]
  have hmemB : ∀ b : EBall o 1, dist o b.1 < 1 := fun b ↦ mem_eball_iff_dist_lt.1 b.2
  have hF : ∀ b : EBall o 1, G b.1 (hmemB b) ∈
      eball (WithLp.toLp 2 (z, (0 : 𝔼 k))) (ENNReal.ofReal 1) := by
    intro b
    rw [mem_eball_iff_dist_lt, hGc]
    exact hmemB b
  let F : EBall o 1 → EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) 1 := fun b ↦ ⟨_, hF b⟩
  have hFi : Isometry F := by
    refine Isometry.of_dist_eq fun b b' ↦ ?_
    rw [EBall.dist_eq_of_metric, EBall.dist_eq_of_metric]
    exact hGd _ _ _ _
  have hsurj : Function.Surjective F := by
    rintro ⟨w, hw⟩
    have hw' := mem_eball_iff_dist_lt.1 hw
    rw [dist_withLp_two] at hw'
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hw'
    set ξ := w.fst
    set v := w.snd
    have hsq : dist z ξ ^ 2 + ‖v‖ ^ 2 < 1 := by
      rw [dist_zero_left] at hw'
      have h0 : 0 ≤ dist z ξ ^ 2 + ‖v‖ ^ 2 := by positivity
      have := (Real.sqrt_lt' one_pos).1 hw'
      rwa [one_pow] at this
    have hξ : dist z ξ < 1 := by nlinarith [dist_nonneg (x := z) (y := ξ), norm_nonneg v]
    obtain ⟨a, ha1, ha⟩ := H.exists_levelPt_of_dist_lt ξ hξ
    have hza : dist z (a : Z) = dist o a.pt := by
      rw [UniformSpace.Completion.dist_eq]
      refine LevelPt.dist_eq_of_good ?_
      show dist o o + dist o a.pt + dist o a.pt < 4
      rw [dist_self]; linarith
    rw [ha, hza] at hsq
    obtain ⟨b, hb1, hub, hpb, -⟩ := H.exists_preimage a.zero hsq
    refine ⟨⟨b, mem_eball_iff_dist_lt.2 hb1⟩, ?_⟩
    have hlp : H.lp hb1 = a := LevelPt.ext (by rw [lp_pt, hpb])
    apply Subtype.ext
    show G b _ = w
    simp only [G]
    rw [show H.lp (hmemB ⟨b, mem_eball_iff_dist_lt.2 hb1⟩) = H.lp hb1 from rfl, hlp, hub, ← ha]
    show WithLp.toLp 2 ((WithLp.ofLp w).1, (WithLp.ofLp w).2) = w
    rw [Prod.mk.eta, WithLp.toLp_ofLp]
  refine ⟨Z, inferInstance, inferInstance, hlen, z,
    { Equiv.ofBijective F ⟨hFi.injective, hsurj⟩ with isometry_toFun := hFi }, ?_⟩
  have hGo : ∀ hb : dist o o < 1, G o hb = WithLp.toLp 2 (z, (0 : 𝔼 k)) := by
    intro hb
    have hlp : H.lp hb = LevelPt.base o u H.base :=
      LevelPt.ext (by
        rw [lp_pt]
        exact H.projFull_eq_self (by simp) H.base)
    simp only [G]
    rw [hlp, H.base]
  apply Subtype.ext
  exact hGo _

end SplitLimitHyp

end RicciGeometry
