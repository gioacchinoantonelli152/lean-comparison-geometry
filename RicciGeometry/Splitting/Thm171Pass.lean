module

public import RicciGeometry.Splitting.Thm171Extract
public import RicciGeometry.Splitting.SplitLimit

/-!
# Lemmas 17.2 and 17.3 pass to the limit (proof of Theorem 17.1, pp. 110–111)

For a sequence `(X j, x j)` converging by approximations to a proper geodesic `(Y, y)`
(`GHApproxSeq`), maps `U j : X j → ℝᵏ` (`L`-Lipschitz on `B_8(x_j)`, `U j (x j) = 0`) converging
along lifts to `u : Y → ℝᵏ` (output of `GHApproxSeq.exists_limit_map`), and the metric forms of
Lemma 17.2 (for `U` and for each coordinate) and Lemma 17.3 along the sequence with tolerances
tending to `0`, the limit satisfies `SplitLimitHyp y u L`:

* `pass_base`, `pass_lip` — `u(y) = 0` and `u` is `L`-Lipschitz on `B_8(y)`;
* `pass_pyth`, `pass_pythi` — the Pythagorean identity in `B_2(y)` ("Lemma 17.2 pushed to the
  limit", p. 112);
* `pass_surj` — the exact form of Lemma 17.3 (p. 111: "Passing to a subsequence, `y_j → y`");
* **`splitLimitHyp_of_seq`**.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {X : ℕ → Type u} [∀ j, MetricSpace (X j)] {x : ∀ j, X j} {Y : Type v} [MetricSpace Y]
  {y : Y} {T ε : ℕ → ℝ} {f : ∀ j, X j → Y} {k : ℕ} {U : ∀ j, X j → 𝔼 k} {u : Y → 𝔼 k}

/-- Convergence of `U j` to `u` along every subsequence and every lift of a point of `B_8(y)`. -/
def LiftConv (x : ∀ j, X j) (y : Y) (f : ∀ j, X j → Y) (U : ∀ j, X j → 𝔼 k) (u : Y → 𝔼 k) :
    Prop :=
  ∀ w, dist y w < 8 → ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ s : ∀ j, X (σ j), (∀ᶠ j in atTop, dist (x (σ j)) (s j) < 8) →
      Tendsto (fun j ↦ dist (f (σ j) (s j)) w) atTop (𝓝 0) →
      Tendsto (fun j ↦ U (σ j) (s j)) atTop (𝓝 (u w))

theorem tendsto_coord {α : Type*} {l : Filter α} {g : α → EuclideanSpace ℝ (Fin k)}
    {v : EuclideanSpace ℝ (Fin k)} (h : Tendsto g l (𝓝 v)) (i : Fin k) :
    Tendsto (fun t ↦ g t i) l (𝓝 (v i)) := by
  have := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous.tendsto v).comp h
  simpa [Function.comp_def] using this

theorem LiftConv.tendsto_id (hconv : LiftConv x y f U u) {w : Y} (hw : dist y w < 8)
    {s : ∀ j, X j} (hs : ∀ᶠ j in atTop, dist (x j) (s j) < 8)
    (hsw : Tendsto (fun j ↦ dist (f j (s j)) w) atTop (𝓝 0)) :
    Tendsto (fun j ↦ U j (s j)) atTop (𝓝 (u w)) :=
  hconv w hw id strictMono_id s hs hsw

theorem eq_zero_of_abs_le_forall {Q : ℝ} (h : ∀ η > 0, |Q| ≤ η) : Q = 0 := by
  have : |Q| ≤ 0 := le_of_forall_pos_le_add fun η hη ↦ by simpa using h η hη
  exact abs_nonpos_iff.1 this

namespace GHApproxSeq

variable (G : GHApproxSeq x y T ε f)
include G

/-- A lift of `w ∈ B_R(y)` eventually in `B_R(x_j)`. -/
theorem exists_lift_lt {w : Y} {R : ℝ} (hw : dist y w < R) :
    ∃ s : ∀ j, X j, (∀ᶠ j in atTop, dist (x j) (s j) < R) ∧
      Tendsto (fun j ↦ dist (f j (s j)) w) atTop (𝓝 0) := by
  obtain ⟨s, hs1, hs2⟩ := G.exists_lift w
  exact ⟨s, (G.tendsto_dist_base hs1 hs2).eventually (gt_mem_nhds hw), hs2⟩

theorem pass_base (hconv : LiftConv x y f U u) (hU0 : ∀ j, U j (x j) = 0) : u y = 0 := by
  have h := hconv.tendsto_id (w := y) (by simp) (s := x)
    (Eventually.of_forall fun j ↦ by simp) G.tendsto_base
  simp only [hU0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem pass_lip (hconv : LiftConv x y f U u) {L : ℝ}
    (hUL : ∀ j a b, dist (x j) a < 8 → dist (x j) b < 8 → ‖U j a - U j b‖ ≤ L * dist a b)
    (a b : Y) (ha : dist y a < 8) (hb : dist y b < 8) : ‖u a - u b‖ ≤ L * dist a b := by
  obtain ⟨sa, hsa, hsa'⟩ := G.exists_lift_lt ha
  obtain ⟨sb, hsb, hsb'⟩ := G.exists_lift_lt hb
  have hUa := hconv.tendsto_id ha hsa hsa'
  have hUb := hconv.tendsto_id hb hsb hsb'
  have hd := G.tendsto_dist (G.eventually_mem_of_dist_lt hsa) (G.eventually_mem_of_dist_lt hsb)
    hsa' hsb'
  refine le_of_tendsto_of_tendsto (hUa.sub hUb).norm (hd.const_mul L) ?_
  filter_upwards [hsa, hsb] with j h1 h2
  exact hUL j _ _ h1 h2

theorem pass_pyth (hconv : LiftConv x y f U u)
    (hP : ∀ η > 0, ∃ θ > 0, ∀ᶠ j in atTop, ∀ a c e : X j, dist (x j) a < 2 →
      dist (x j) c < 2 → dist (x j) e < 2 → ‖U j a - U j c‖ ≤ θ →
      |‖U j c - U j e‖ - dist c e| ≤ θ → |dist a c ^ 2 + dist c e ^ 2 - dist a e ^ 2| ≤ η)
    (a c e : Y) (ha : dist y a < 2) (hc : dist y c < 2) (he : dist y e < 2) (hac : u a = u c)
    (hce : ‖u c - u e‖ = dist c e) : dist a c ^ 2 + dist c e ^ 2 = dist a e ^ 2 := by
  obtain ⟨sa, hsa, hsa'⟩ := G.exists_lift_lt ha
  obtain ⟨sc, hsc, hsc'⟩ := G.exists_lift_lt hc
  obtain ⟨se, hse, hse'⟩ := G.exists_lift_lt he
  have h8 : ∀ {s : ∀ j, X j}, (∀ᶠ j in atTop, dist (x j) (s j) < 2) →
      ∀ᶠ j in atTop, dist (x j) (s j) < 8 := fun h ↦ h.mono fun _ hj ↦ by linarith
  have hUa := hconv.tendsto_id (by linarith) (h8 hsa) hsa'
  have hUc := hconv.tendsto_id (by linarith) (h8 hsc) hsc'
  have hUe := hconv.tendsto_id (by linarith) (h8 hse) hse'
  have mem := fun {s : ∀ j, X j} (h : ∀ᶠ j in atTop, dist (x j) (s j) < 2) ↦
    G.eventually_mem_of_dist_lt h
  have dac := G.tendsto_dist (mem hsa) (mem hsc) hsa' hsc'
  have dce := G.tendsto_dist (mem hsc) (mem hse) hsc' hse'
  have dae := G.tendsto_dist (mem hsa) (mem hse) hsa' hse'
  have hlimQ : Tendsto (fun j ↦ dist (sa j) (sc j) ^ 2 + dist (sc j) (se j) ^ 2 -
      dist (sa j) (se j) ^ 2) atTop (𝓝 (dist a c ^ 2 + dist c e ^ 2 - dist a e ^ 2)) :=
    ((dac.pow 2).add (dce.pow 2)).sub (dae.pow 2)
  refine sub_eq_zero.1 (eq_zero_of_abs_le_forall fun η hη ↦ ?_)
  obtain ⟨θ, hθ, hPη⟩ := hP η hη
  have t1 : Tendsto (fun j ↦ ‖U j (sa j) - U j (sc j)‖) atTop (𝓝 0) := by
    simpa [hac] using (hUa.sub hUc).norm
  have t2 : Tendsto (fun j ↦ |‖U j (sc j) - U j (se j)‖ - dist (sc j) (se j)|) atTop (𝓝 0) := by
    simpa [hce] using ((hUc.sub hUe).norm.sub dce).abs
  refine le_of_tendsto hlimQ.abs ?_
  filter_upwards [hPη, hsa, hsc, hse, t1.eventually (ge_mem_nhds hθ),
    t2.eventually (ge_mem_nhds hθ)] with j hj h1 h2 h3 h4 h5
  exact hj _ _ _ h1 h2 h3 h4 h5

theorem pass_pythi (hconv : LiftConv x y f U u) (i : Fin k)
    (hP : ∀ η > 0, ∃ θ > 0, ∀ᶠ j in atTop, ∀ a c e : X j, dist (x j) a < 2 →
      dist (x j) c < 2 → dist (x j) e < 2 → |U j a i - U j c i| ≤ θ →
      |(|U j c i - U j e i| - dist c e)| ≤ θ → |dist a c ^ 2 + dist c e ^ 2 - dist a e ^ 2| ≤ η)
    (a c e : Y) (ha : dist y a < 2) (hc : dist y c < 2) (he : dist y e < 2)
    (hac : u a i = u c i) (hce : |u c i - u e i| = dist c e) :
    dist a c ^ 2 + dist c e ^ 2 = dist a e ^ 2 := by
  obtain ⟨sa, hsa, hsa'⟩ := G.exists_lift_lt ha
  obtain ⟨sc, hsc, hsc'⟩ := G.exists_lift_lt hc
  obtain ⟨se, hse, hse'⟩ := G.exists_lift_lt he
  have h8 : ∀ {s : ∀ j, X j}, (∀ᶠ j in atTop, dist (x j) (s j) < 2) →
      ∀ᶠ j in atTop, dist (x j) (s j) < 8 := fun h ↦ h.mono fun _ hj ↦ by linarith
  have hUa := tendsto_coord (hconv.tendsto_id (by linarith) (h8 hsa) hsa') i
  have hUc := tendsto_coord (hconv.tendsto_id (by linarith) (h8 hsc) hsc') i
  have hUe := tendsto_coord (hconv.tendsto_id (by linarith) (h8 hse) hse') i
  have mem := fun {s : ∀ j, X j} (h : ∀ᶠ j in atTop, dist (x j) (s j) < 2) ↦
    G.eventually_mem_of_dist_lt h
  have dac := G.tendsto_dist (mem hsa) (mem hsc) hsa' hsc'
  have dce := G.tendsto_dist (mem hsc) (mem hse) hsc' hse'
  have dae := G.tendsto_dist (mem hsa) (mem hse) hsa' hse'
  have hlimQ : Tendsto (fun j ↦ dist (sa j) (sc j) ^ 2 + dist (sc j) (se j) ^ 2 -
      dist (sa j) (se j) ^ 2) atTop (𝓝 (dist a c ^ 2 + dist c e ^ 2 - dist a e ^ 2)) :=
    ((dac.pow 2).add (dce.pow 2)).sub (dae.pow 2)
  refine sub_eq_zero.1 (eq_zero_of_abs_le_forall fun η hη ↦ ?_)
  obtain ⟨θ, hθ, hPη⟩ := hP η hη
  have t1 : Tendsto (fun j ↦ |U j (sa j) i - U j (sc j) i|) atTop (𝓝 0) := by
    simpa [hac] using (hUa.sub hUc).abs
  have t2 : Tendsto (fun j ↦ |(|U j (sc j) i - U j (se j) i| - dist (sc j) (se j))|) atTop
      (𝓝 0) := by
    simpa [hce] using ((hUc.sub hUe).abs.sub dce).abs
  refine le_of_tendsto hlimQ.abs ?_
  filter_upwards [hPη, hsa, hsc, hse, t1.eventually (ge_mem_nhds hθ),
    t2.eventually (ge_mem_nhds hθ)] with j hj h1 h2 h3 h4 h5
  exact hj _ _ _ h1 h2 h3 h4 h5

theorem pass_surj [ProperSpace Y] (hconv : LiftConv x y f U u)
    (hS : ∀ η > 0, ∀ᶠ j in atTop, ∀ a : X j, dist (x j) a < 2 → ∀ v : 𝔼 k, ‖v - U j a‖ ≤ 4 →
      ∃ b, dist (x j) b < 8 ∧ |‖U j a - U j b‖ - dist a b| ≤ η ∧ ‖U j b - v‖ ≤ η)
    (a : Y) (ha : dist y a < 2) (v : 𝔼 k) (hv : ‖v - u a‖ < 4) :
    ∃ b, dist y b < 8 ∧ ‖u a - u b‖ = dist a b ∧ u b = v := by
  obtain ⟨sa, hsa, hsa'⟩ := G.exists_lift_lt ha
  have hUa := hconv.tendsto_id (by linarith) (hsa.mono fun _ hj ↦ by linarith) hsa'
  have hv4 : ∀ᶠ j in atTop, ‖v - U j (sa j)‖ ≤ 4 :=
    ((tendsto_const_nhds.sub hUa).norm).eventually (ge_mem_nhds hv)
  -- the good indices
  have hP : ∀ m : ℕ, ∀ᶠ j in atTop, (∀ a : X j, dist (x j) a < 2 → ∀ v : 𝔼 k,
      ‖v - U j a‖ ≤ 4 → ∃ b, dist (x j) b < 8 ∧ |‖U j a - U j b‖ - dist a b| ≤ 1 / (m + 1) ∧
        ‖U j b - v‖ ≤ 1 / (m + 1)) ∧ dist (x j) (sa j) < 2 ∧ ‖v - U j (sa j)‖ ≤ 4 ∧
      (dist (f j (x j)) y ≤ ε j ∧ DistortionLE (f j) (closedBall (x j) (T j)) (ε j)) ∧
      ε j ≤ 1 ∧ 9 ≤ T j := by
    intro m
    filter_upwards [hS (1 / (m + 1)) (by positivity), hsa, hv4,
      G.hev.mono fun _ h ↦ (⟨h.1, h.2.1⟩ : _ ∧ _), G.hε.eventually (ge_mem_nhds one_pos),
      G.hT.eventually (eventually_ge_atTop 9)] with j h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨ρ, hρ, hρP⟩ := extraction_forall_of_eventually hP
  have hb : ∀ m, ∃ b : X (ρ m), dist (x (ρ m)) b < 8 ∧
      |‖U (ρ m) (sa (ρ m)) - U (ρ m) b‖ - dist (sa (ρ m)) b| ≤ 1 / (m + 1) ∧
      ‖U (ρ m) b - v‖ ≤ 1 / (m + 1) :=
    fun m ↦ (hρP m).1 _ (hρP m).2.1 v (hρP m).2.2.1
  choose b hb8 hb1 hb2 using hb
  -- the points `f (b m)` stay in a compact ball
  have hbx : ∀ m, dist (x (ρ m)) (b m) ≤ dist (x (ρ m)) (sa (ρ m)) +
      ‖v - U (ρ m) (sa (ρ m))‖ + 2 / (m + 1) := by
    intro m
    have e1 := dist_triangle (x (ρ m)) (sa (ρ m)) (b m)
    have e2 := (abs_le.1 (hb1 m)).1
    have e3 : ‖U (ρ m) (sa (ρ m)) - U (ρ m) (b m)‖ ≤ ‖v - U (ρ m) (sa (ρ m))‖ + 1 / (m + 1) := by
      have := norm_sub_le_norm_sub_add_norm_sub (U (ρ m) (sa (ρ m))) v (U (ρ m) (b m))
      rw [norm_sub_rev (U (ρ m) (sa (ρ m))) v, norm_sub_rev v (U (ρ m) (b m))] at this
      linarith [hb2 m]
    have : (2 : ℝ) / (m + 1) = 1 / (m + 1) + 1 / (m + 1) := by ring
    linarith
  have hfy : ∀ m, dist y (f (ρ m) (b m)) ≤ 2 * ε (ρ m) + (dist (x (ρ m)) (sa (ρ m)) +
      ‖v - U (ρ m) (sa (ρ m))‖ + 2 / (m + 1)) := by
    intro m
    obtain ⟨-, -, -, ⟨hf0, hfd⟩, -, hT9⟩ := hρP m
    have hxb := hfd (x (ρ m)) (mem_closedBall_self (by linarith))
      (b m) (by rw [mem_closedBall, dist_comm]; linarith [hb8 m])
    rw [abs_le] at hxb
    have := dist_triangle y (f (ρ m) (x (ρ m))) (f (ρ m) (b m))
    rw [dist_comm y (f (ρ m) (x (ρ m)))] at this
    linarith [hbx m]
  have hK : ∀ m, f (ρ m) (b m) ∈ closedBall y 11 := by
    intro m
    obtain ⟨-, h2, h3, -, h5, -⟩ := hρP m
    have : (2 : ℝ) / (m + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
    rw [mem_closedBall, dist_comm]
    linarith [hfy m]
  obtain ⟨w, -, τ, hτ, hw⟩ := tendsto_subseq_of_bounded isBounded_closedBall hK
  set σ := ρ ∘ τ with hσdef
  have hσ : StrictMono σ := hρ.comp hτ
  have hm0 : Tendsto (fun m : ℕ ↦ 1 / ((τ m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hτ.tendsto_atTop
  -- the base lifts along `σ`
  have hsaσ' : Tendsto (fun m ↦ dist (f (σ m) (sa (σ m))) a) atTop (𝓝 0) :=
    hsa'.comp hσ.tendsto_atTop
  have hsaσ : ∀ᶠ m in atTop, dist (x (σ m)) (sa (σ m)) < 2 := hσ.tendsto_atTop.eventually hsa
  have hUaσ : Tendsto (fun m ↦ U (σ m) (sa (σ m))) atTop (𝓝 (u a)) :=
    hUa.comp hσ.tendsto_atTop
  have hxsa : Tendsto (fun m ↦ dist (x (σ m)) (sa (σ m))) atTop (𝓝 (dist y a)) :=
    (G.comp hσ).tendsto_dist_base ((G.comp hσ).eventually_mem_of_dist_lt hsaσ) hsaσ'
  -- `w ∈ B_8(y)`
  have hbw : Tendsto (fun m ↦ dist (f (σ m) (b (τ m))) w) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero).1 hw
  have hyw : dist y w ≤ dist y a + ‖v - u a‖ := by
    have hbound : Tendsto (fun m ↦ 2 * ε (σ m) + (dist (x (σ m)) (sa (σ m)) +
        ‖v - U (σ m) (sa (σ m))‖ + 2 * (1 / ((τ m : ℝ) + 1)))) atTop
        (𝓝 (2 * 0 + (dist y a + ‖v - u a‖ + 2 * 0))) :=
      ((G.hε.comp hσ.tendsto_atTop).const_mul 2).add
        ((hxsa.add (tendsto_const_nhds.sub hUaσ).norm).add (hm0.const_mul 2))
    have hdw : Tendsto (fun m ↦ dist y (f (σ m) (b (τ m)))) atTop (𝓝 (dist y w)) :=
      tendsto_const_nhds.dist hw
    simp only [mul_zero, add_zero, zero_add] at hbound
    refine le_of_tendsto_of_tendsto' hdw hbound fun m ↦ ?_
    have := hfy (τ m)
    simp only [hσdef, Function.comp_apply]
    have e : (2 : ℝ) / (τ m + 1) = 2 * (1 / (τ m + 1)) := by ring
    rw [e] at this
    exact this
  have hyw8 : dist y w < 8 := by linarith
  have hUw : Tendsto (fun m ↦ U (σ m) (b (τ m))) atTop (𝓝 (u w)) :=
    hconv w hyw8 σ hσ (fun m ↦ b (τ m)) (Eventually.of_forall fun m ↦ hb8 (τ m)) hbw
  refine ⟨w, hyw8, ?_, ?_⟩
  · -- `|u(a) - u(w)| = d(a, w)`
    have hd := (G.comp hσ).tendsto_dist ((G.comp hσ).eventually_mem_of_dist_lt hsaσ)
      ((G.comp hσ).eventually_mem_of_dist_lt (Eventually.of_forall fun m ↦ hb8 (τ m)))
      hsaσ' hbw
    have hlim := ((hUaσ.sub hUw).norm.sub hd).abs
    have h0 : |‖u a - u w‖ - dist a w| ≤ 0 := by
      refine le_of_tendsto_of_tendsto' hlim hm0 fun m ↦ ?_
      exact hb1 (τ m)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  · have hlim := (hUw.sub (tendsto_const_nhds (x := v))).norm
    have h0 : ‖u w - v‖ ≤ 0 := le_of_tendsto_of_tendsto' hlim hm0 fun m ↦ hb2 (τ m)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- **The limit satisfies the limit forms of Lemmas 17.2 and 17.3.** -/
theorem splitLimitHyp_of_seq [ProperSpace Y] (hYg : IsGeodesicSpace Y)
    (hconv : LiftConv x y f U u) {L : ℝ} (hL : 0 ≤ L)
    (hUL : ∀ j a b, dist (x j) a < 8 → dist (x j) b < 8 → ‖U j a - U j b‖ ≤ L * dist a b)
    (hU0 : ∀ j, U j (x j) = 0)
    (hP : ∀ η > 0, ∃ θ > 0, ∀ᶠ j in atTop, ∀ a c e : X j, dist (x j) a < 2 →
      dist (x j) c < 2 → dist (x j) e < 2 → ‖U j a - U j c‖ ≤ θ →
      |‖U j c - U j e‖ - dist c e| ≤ θ → |dist a c ^ 2 + dist c e ^ 2 - dist a e ^ 2| ≤ η)
    (hPi : ∀ i : Fin k, ∀ η > 0, ∃ θ > 0, ∀ᶠ j in atTop, ∀ a c e : X j, dist (x j) a < 2 →
      dist (x j) c < 2 → dist (x j) e < 2 → |U j a i - U j c i| ≤ θ →
      |(|U j c i - U j e i| - dist c e)| ≤ θ → |dist a c ^ 2 + dist c e ^ 2 - dist a e ^ 2| ≤ η)
    (hS : ∀ η > 0, ∀ᶠ j in atTop, ∀ a : X j, dist (x j) a < 2 → ∀ v : 𝔼 k, ‖v - U j a‖ ≤ 4 →
      ∃ b, dist (x j) b < 8 ∧ |‖U j a - U j b‖ - dist a b| ≤ η ∧ ‖U j b - v‖ ≤ η) :
    SplitLimitHyp y u L where
  geod := hYg
  base := G.pass_base hconv hU0
  L_nonneg := hL
  lip := G.pass_lip hconv hUL
  pyth := G.pass_pyth hconv hP
  pythi := fun i ↦ G.pass_pythi hconv i (hPi i)
  surj := G.pass_surj hconv hS

end GHApproxSeq

end RicciGeometry
