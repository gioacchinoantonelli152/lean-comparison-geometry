module

public import RicciGeometry.Cone.PointedBalls
public import RicciGeometry.GromovHausdorff.SubBall
public import RicciGeometry.GromovHausdorff.LimitUnique

/-!
# Limit-closedness of ball flatness

Lecture notes, proof of Corollary 16.20 (p. 100): "closeness of balls to Euclidean balls is
closed under pointed Gromov–Hausdorff limits".

Conventions: `d_pGH` is `pghEDist` of the open balls (`EBall`); convergence is the weak
diagonal form `PointedGHCloseConverges` (implied by Definition 9.6, `PointedGHConverges`, by
`PointedGHConverges.pointedGHCloseConverges`); the spaces `A i` have approximate segments
(geodesic spaces, e.g. rescaled pointed components).

* `ghClose_of_weak_recentred` — a weak map is `GHClose` on balls around any point `z`, onto the
  ball around any `w` with `d(f z, w)` small;
* `tendsto_pghEDist_eball_of_weak` — weak convergence gives convergence of the pointed GH distance
  of the open balls (centred at the base points);
* **`pghEDist_eball_lt_of_weak_flat`** — if, for large `i`, every ball `B_s(z) ⊆ B_{c₀}(a_i)`
  (`d(a_i, z) + s < c₀`) is `ε s`-close to `B_s(e)` and `(A i, a i) → (B, b)` weakly, then every ball
  `B_s(w)`, `d(b, w) + s < c₀`, is `2 ε s`-close to `B_s(e)` (constant `2` honest: `≤ ε s +` an
  arbitrarily small error);
* `exists_isometryEquiv_euclidean_of_pghEDist_eq_zero` — a proper space all of whose balls
  around `y` have `d_pGH = 0` to Euclidean balls is isometric to `𝔼 n`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped ENNReal Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Recentred

variable {A : Type u} {B : Type v} [MetricSpace A] [MetricSpace B]

/-- A weak map `f` (distortion `≤ ε` on `B̄_T(a)`, `ε`-dense on `B̄_{T-ε}(b)`, `d(f a, b) ≤ ε`) is
`GHClose` at radius `s` around any `z` and `w` with `d(f z, w) ≤ ε`, provided
`d(a, z) + s + 4 ε ≤ T`, when `A` has approximate segments. -/
theorem ghClose_of_weak_recentred (hA : HasApproxSegments A) {f : A → B} {a z : A} {b w : B}
    {T ε s η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) (hs : 0 ≤ s) (hb : dist (f a) b ≤ ε)
    (hdist : DistortionLE f (closedBall a T) ε)
    (hdense : ∀ u ∈ closedBall b (T - ε), ∃ p ∈ closedBall a T, dist (f p) u ≤ ε)
    (hz : dist a z + s + 4 * ε ≤ T) (hw : dist (f z) w ≤ ε) :
    GHClose f z w s (7 * ε + η) := by
  have haz : 0 ≤ dist a z := dist_nonneg
  have hzT : z ∈ closedBall a T := by rw [mem_closedBall, dist_comm]; linarith
  have hsub : closedBall z s ⊆ closedBall a T := fun p hp ↦ by
    rw [mem_closedBall] at hp ⊢
    linarith [dist_triangle p z a, dist_comm z a]
  refine ⟨by linarith, fun p hp q hq ↦ (hdist p (hsub hp) q (hsub hq)).trans (by linarith),
    fun u hu ↦ ?_⟩
  rw [mem_closedBall] at hu
  have haT : a ∈ closedBall a T := mem_closedBall_self (by linarith)
  have hbw : dist b w ≤ dist a z + 3 * ε := by
    have h1 := hdist.dist_map_le haT hzT
    have h2 := dist_triangle4 b (f a) (f z) w
    rw [dist_comm b (f a)] at h2
    linarith
  have hub : u ∈ closedBall b (T - ε) := by
    rw [mem_closedBall]
    linarith [dist_triangle u w b, dist_comm w b, dist_comm u b]
  obtain ⟨p, hp, hpu⟩ := hdense u hub
  have hzp : dist z p ≤ s + 3 * ε := by
    have h1 := hdist.dist_le hzT hp
    have h2 := dist_triangle4 (f z) w u (f p)
    rw [dist_comm u (f p)] at h2
    rw [dist_comm w u] at h2
    linarith [dist_comm u w]
  obtain ⟨q, hq1, hq2⟩ := exists_inward hA (b := z) (y := p) (s := s) (R := s + 3 * ε) hs hη hzp
    (by linarith)
  have hqmem : q ∈ closedBall z s := by rw [mem_closedBall, dist_comm]; exact hq1
  refine ⟨q, hqmem, ?_⟩
  have h3 := hdist.dist_map_le (hsub hqmem) hp
  linarith [dist_triangle (f q) (f p) u]

end Recentred

section Tendsto

variable {A : ℕ → Type u} [∀ i, MetricSpace (A i)] {B : Type v} [MetricSpace B]

/-- **Weak convergence ⇒ convergence of the pointed GH distance of the open balls** (centres the
base points): for spaces with approximate segments, `d_pGH(B_R(a_i), B_R(b)) → 0`. -/
theorem tendsto_pghEDist_eball_of_weak {a : ∀ i, A i} {b : B} (h : PointedGHCloseConverges a b)
    (hA : ∀ i, HasApproxSegments (A i)) (hB : HasApproxSegments B) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i ↦ pghEDist (EBall (a i) R) (EBall b R) (EBall.center (a i) hR)
      (EBall.center b hR)) atTop (𝓝 0) := by
  obtain ⟨T, ε, f, hT, hε, hf⟩ := h
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨τ, hτ, hτe⟩ : ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ ≤ e := by
    rcases eq_or_ne e ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨e.toReal, ENNReal.toReal_pos he.ne' hne, by rw [ENNReal.ofReal_toReal hne]⟩
  set η : ℝ := min (τ / 20) (R / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hητ : η ≤ τ / 20 := min_le_left _ _
  have hηR : η ≤ R / 2 := min_le_right _ _
  have hε' : ∀ᶠ i in atTop, ε i < η / 7 := hε.eventually (gt_mem_nhds (by linarith))
  have hT' : ∀ᶠ i in atTop, R + η ≤ T i := hT.eventually (eventually_ge_atTop _)
  filter_upwards [hf, hε', hT'] with i hi hεi hTi
  obtain ⟨hb, hdist, hdense⟩ := hi
  have hε0 : 0 ≤ ε i := le_trans dist_nonneg hb
  have hgh := ghClose_of_weak (hA i) hε0 hη0 hR.le (by linarith) hb hdist hdense
  refine (pghEDist_eball_le_of_ghClose (hA i) hB hR (by linarith) (by linarith) hgh).trans ?_
  exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hτe

end Tendsto

section Flat

variable {A : ℕ → Type u} [∀ i, MetricSpace (A i)] {B : Type v} [MetricSpace B] {Q : Type w}
  [MetricSpace Q]

/-- **S5: limit-closedness of ball flatness.** Let `(A i, a i) → (B, b)` weakly, the spaces having
approximate segments, and `e ∈ Q`. If, for all large `i`, every ball `B_s(z)` of `A i` with
`d(a i, z) + s < c₀` has `d_pGH((B_s(z), z), (B_s(e), e)) < ε s`, then every ball `B_s(w)` of `B`
with `d(b, w) + s < c₀` has `d_pGH((B_s(w), w), (B_s(e), e)) < 2 ε s`. -/
theorem pghEDist_eball_lt_of_weak_flat {a : ∀ i, A i} {b : B} (h : PointedGHCloseConverges a b)
    (hA : ∀ i, HasApproxSegments (A i)) (hB : HasApproxSegments B) {e : Q} {c₀ ε : ℝ}
    (hε : 0 < ε)
    (hflat : ∀ᶠ i in atTop, ∀ z : A i, ∀ (s : ℝ) (hs : 0 < s), dist (a i) z + s < c₀ →
      pghEDist (EBall z s) (EBall e s) (EBall.center z hs) (EBall.center e hs) <
        ENNReal.ofReal (ε * s))
    (x : B) {s : ℝ} (hs : 0 < s) (hxs : dist b x + s < c₀) :
    pghEDist (EBall x s) (EBall e s) (EBall.center x hs) (EBall.center e hs) <
      ENNReal.ofReal (2 * ε * s) := by
  obtain ⟨T, ε', f, hT, hε', hf⟩ := h
  set θ : ℝ := c₀ - dist b x - s with hθ
  have hθ0 : 0 < θ := by linarith
  have hεs : 0 < ε * s := mul_pos hε hs
  set τ : ℝ := min 1 (min (ε * s / 100) (min (s / 20) (θ / 10))) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (lt_min (by positivity) (lt_min (by linarith) (by linarith)))
  have hτ0' : τ ≤ 1 := min_le_left _ _
  have hτ1 : τ ≤ ε * s / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ s / 20 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ3 : τ ≤ θ / 10 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ∀ᶠ i in atTop, ε' i < τ / 7 := hε'.eventually (gt_mem_nhds (by linarith))
  have hT1 : ∀ᶠ i in atTop, max c₀ (dist b x + 1) ≤ T i :=
    hT.eventually (eventually_ge_atTop _)
  obtain ⟨i, hfi, hεi, hTi, hflati⟩ := (hf.and (hε1.and (hT1.and hflat))).exists
  obtain ⟨hb0, hdist, hdense⟩ := hfi
  have hε0 : 0 ≤ ε' i := dist_nonneg.trans hb0
  have hc0 : c₀ ≤ T i := (le_max_left _ _).trans hTi
  have hb1 : dist b x + 1 ≤ T i := (le_max_right _ _).trans hTi
  have haT : a i ∈ closedBall (a i) (T i) := mem_closedBall_self (by linarith [dist_nonneg (x := b) (y := x)])
  -- a preimage `z` of `x`
  have hxb : x ∈ closedBall b (T i - ε' i) := by
    rw [mem_closedBall, dist_comm]
    linarith [show ε' i < 1 by linarith]
  obtain ⟨z, hzT, hzx⟩ := hdense x hxb
  have haz : dist (a i) z ≤ dist b x + 3 * ε' i := by
    have h1 := hdist.dist_map_le haT hzT
    have h2 := dist_triangle4 (f i (a i)) b x (f i z)
    rw [dist_comm x (f i z)] at h2
    have h3 := hdist.dist_le haT hzT
    linarith
  have hzc : dist (a i) z + s < c₀ := by linarith
  have hflz := hflati z s hs hzc
  have hgh := ghClose_of_weak_recentred (hA i) (z := z) (w := x) (η := τ) hε0 hτ0 hs.le hb0
    hdist hdense (by linarith) hzx
  have hs1 : 7 * ε' i + τ ≤ s := by linarith
  have hclose := pghEDist_eball_le_of_ghClose (hA i) hB hs (by linarith) hs1 hgh
  have hclose' : pghEDist (EBall x s) (EBall z s) (EBall.center x hs) (EBall.center z hs) ≤
      ENNReal.ofReal (10 * (7 * ε' i + τ)) := by
    rw [pghEDist_comm]; exact hclose
  refine lt_of_le_of_lt (pghEDist_triangle (EBall.center x hs) (EBall.center z hs)
    (EBall.center e hs)) ?_
  refine lt_of_lt_of_le (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hclose') hclose' hflz) ?_
  rw [← ENNReal.ofReal_add (by linarith) hεs.le]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

end Flat

section Euclidean

variable {Y : Type u} [MetricSpace Y] [ProperSpace Y]

/-- **A proper space whose balls around `y` are all at pointed distance `0` from the Euclidean
balls is isometric to `𝔼 n`.** (Pointed approximations at all radii and errors, then uniqueness of
limits of constant sequences.) -/
theorem exists_isometryEquiv_euclidean_of_pghEDist_eq_zero (n : ℕ) (y : Y)
    (h : ∀ (R : ℝ) (hR : 0 < R), pghEDist (EBall y R) (EBall (0 : 𝔼 n) R) (EBall.center y hR)
      (EBall.center 0 hR) = 0) : Nonempty (Y ≃ᵢ 𝔼 n) := by
  have hf : ∀ i : ℕ, ∃ f : Y → 𝔼 n, IsPointedApprox f y 0 ((i : ℝ) + 1) (8 * (1 / ((i : ℝ) + 1))) :=
    fun i ↦ exists_isPointedApprox_of_pghEDist_lt hasApproxSegments_of_normedSpace
      (R := (i : ℝ) + 2) (S := (i : ℝ) + 1) (δ := 1 / ((i : ℝ) + 1)) (by positivity) (by positivity)
      (by positivity) (by linarith) (by rw [h _ (by positivity)]; exact ENNReal.ofReal_pos.2 (by positivity))
  choose f hf using hf
  have h0 : Tendsto (fun i : ℕ ↦ 8 * (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (8 : ℝ)
  have hconv : PointedConverges (Z := fun _ : ℕ ↦ Y) (fun _ ↦ y) (0 : 𝔼 n) :=
    ⟨fun i ↦ (i : ℝ) + 1, fun i ↦ 8 * (1 / ((i : ℝ) + 1)), f,
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop, h0,
      Eventually.of_forall hf⟩
  obtain ⟨e, -⟩ := exists_isometryEquiv_of_pointedConverges hconv
  exact ⟨e⟩

end Euclidean

end RicciGeometry
