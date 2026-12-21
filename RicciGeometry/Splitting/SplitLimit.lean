module

public import IntermediateCurvature.Metric.GHApprox
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The splitting of a limit ball (lecture notes, conclusion of the proof of Theorem 17.1)

Lecture notes, pp. 110–112: in the pointed limit `(X, x)` of the contradiction sequence, the limit
`u_∞` of the splitting maps satisfies Lemmas 17.2 and 17.3 exactly, and `B̄_1^X(x)` is shown to be
isometric to a ball of `ℝ × Z`, `Z = u_∞⁻¹(0)` ("for simplicity, we give the proof with `k = 1`").

This file proves the conclusion for every `k`, for an abstract pointed
metric space `(Y, o)` and a map `u : Y → ℝᵏ` satisfying the limit forms of Lemmas 17.2 and 17.3
(`SplitLimitHyp`): `Y` geodesic, `u(o) = 0`, `u` Lipschitz on `B_8(o)`, the Pythagorean identity
for triples of `B_2(o)` (for `u` and for each coordinate `u_i`, the latter being Lemma 17.2 for
the `(1, δ)`-splitting map `u_i`), and the exact form of Lemma 17.3. All auxiliary points of the
argument stay in `B_2(o)` (radius budget at the level of the open unit ball).

* `SplitLimitHyp.norm_sub_le_dist` — `u` is `1`-Lipschitz along pairs whose segments stay in
  `B_2(o)` (subdivision of a segment and Lemma 17.2 at small scale);
* `SplitLimitHyp.dist_sq_coord` — the splitting of one coordinate on `B_1(o)` (notes, Case 2,
  with the fibre argument for both signs);
* `SplitLimitHyp.dist_sq_projFull` — **the product formula**
  `d(x, y)² = d(π x, π y)² + |u(x) - u(y)|²` on `B_1(o)`, `π` the composition of the coordinate
  projections onto `u⁻¹(0)`;
* `SplitLimitHyp.projFull_eq_of` and `SplitLimitHyp.exists_preimage` — `π` is the nearest-point
  projection and every pair `(a, v)` of the product ball is attained.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {Y : Type u} [MetricSpace Y] {k : ℕ}

/-- **The limit form of Lemmas 17.2 and 17.3** on a pointed metric space `(Y, o)` with a map
`u : Y → ℝᵏ`. -/
structure SplitLimitHyp (o : Y) (u : Y → 𝔼 k) (L : ℝ) : Prop where
  geod : IsGeodesicSpace Y
  base : u o = 0
  L_nonneg : 0 ≤ L
  lip : ∀ a b : Y, dist o a < 8 → dist o b < 8 → ‖u a - u b‖ ≤ L * dist a b
  pyth : ∀ x z w : Y, dist o x < 2 → dist o z < 2 → dist o w < 2 → u x = u z →
    ‖u z - u w‖ = dist z w → dist x z ^ 2 + dist z w ^ 2 = dist x w ^ 2
  pythi : ∀ i : Fin k, ∀ x z w : Y, dist o x < 2 → dist o z < 2 → dist o w < 2 →
    u x i = u z i → |u z i - u w i| = dist z w → dist x z ^ 2 + dist z w ^ 2 = dist x w ^ 2
  surj : ∀ x : Y, dist o x < 2 → ∀ v : 𝔼 k, ‖v - u x‖ < 4 →
    ∃ y, dist o y < 8 ∧ ‖u x - u y‖ = dist x y ∧ u y = v

/-- Orthogonal splitting off one coordinate. -/
theorem norm_sq_eq_sub_single_add (w : 𝔼 k) (i : Fin k) :
    ‖w‖ ^ 2 = ‖w - w i • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 + (w i) ^ 2 := by
  have h : inner ℝ (w - w i • EuclideanSpace.single i (1 : ℝ))
      (w i • EuclideanSpace.single i (1 : ℝ)) = 0 := by
    rw [inner_sub_left, inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right]
    simp
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [sub_add_cancel, ← pow_two, ← pow_two, ← pow_two] at this
  rw [this, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]

theorem abs_apply_le_norm (w : 𝔼 k) (i : Fin k) : |w i| ≤ ‖w‖ := by
  have h := norm_sq_eq_sub_single_add w i
  have h0 := sq_nonneg ‖w - w i • EuclideanSpace.single i (1 : ℝ)‖
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq_abs]
  linarith

theorem add_lt_two_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 + b ^ 2 < 2) :
    a + b < 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem eq_of_dist_sq_le {x y z : Y} {r : ℝ}
    (hp : dist x y ^ 2 + dist y z ^ 2 = dist x z ^ 2) (hyz : dist y z = |r|)
    (hxz : dist x z ≤ |r|) : x = y := by
  have h1 : dist x z ^ 2 ≤ |r| ^ 2 := pow_le_pow_left₀ dist_nonneg hxz 2
  rw [hyz] at hp
  have h0 : dist x y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

theorem move_apply_self (w : 𝔼 k) (i : Fin k) (s : ℝ) :
    (w + s • EuclideanSpace.single i (1 : ℝ)) i = w i + s := by
  simp

namespace SplitLimitHyp

variable {o : Y} {u : Y → 𝔼 k} {L : ℝ} (H : SplitLimitHyp o u L)
include H

/-- `1`-Lipschitz at small scale. -/
theorem norm_sub_le_dist_of_close {q q' : Y} (hq : dist o q + L * dist q q' < 2)
    (hq' : dist o q' < 2) : ‖u q - u q'‖ ≤ dist q q' := by
  have hL := H.L_nonneg
  have hd0 : 0 ≤ dist q q' := dist_nonneg
  have hLd : 0 ≤ L * dist q q' := mul_nonneg hL hd0
  have hoq : 0 ≤ dist o q := dist_nonneg
  have hlip : ‖u q - u q'‖ ≤ L * dist q q' :=
    H.lip q q' (by linarith) (by linarith)
  obtain ⟨c, -, hqc, huc⟩ := H.surj q (by linarith) (u q')
    (by rw [norm_sub_rev]; linarith)
  have hqc' : dist q c ≤ L * dist q q' := by rw [← hqc, huc]; exact hlip
  have hoc : dist o c < 2 := by
    have := dist_triangle o q c
    linarith
  have hp := H.pyth q' c q hq' hoc (by linarith) huc.symm
    (by rw [norm_sub_rev, hqc, dist_comm])
  have hcq : dist c q ≤ dist q' q := by
    nlinarith [dist_nonneg (x := c) (y := q), dist_nonneg (x := q') (y := q),
      sq_nonneg (dist q' c)]
  rw [huc.symm, hqc, dist_comm q c, dist_comm q q']
  exact hcq

/-- **`u` is `1`-Lipschitz** along pairs whose segment stays in `B_2(o)`:
`d(o, a) + d(o, b) + d(a, b) < 4`. -/
theorem norm_sub_le_dist {a b : Y} (h : dist o a + dist o b + dist a b < 4) :
    ‖u a - u b‖ ≤ dist a b := by
  have hL := H.L_nonneg
  obtain ⟨γ, h0, h1, hγ⟩ := H.geod a b
  set D := dist a b with hD
  have hD0 : 0 ≤ D := dist_nonneg
  set κ := (dist o a + dist o b + D) / 2 with hκ
  set θ := 2 - κ with hθ
  have hθ0 : 0 < θ := by rw [hθ, hκ]; linarith
  have hbound : ∀ t ∈ Icc 0 D, dist o (γ t) ≤ κ := by
    intro t ht
    have e1 : dist a (γ t) = t := by
      rw [← h0, hγ 0 ⟨le_rfl, hD0⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
    have e2 : dist (γ t) b = D - t := by
      rw [← h1, hγ t ht D ⟨hD0, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    have t1 := dist_triangle o a (γ t)
    have t2 := dist_triangle o b (γ t)
    rw [dist_comm b] at t2
    rw [hκ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (D * (L + 1) / θ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNpos : 0 < N := by exact_mod_cast hN0
  set h := D / N with hh
  have hh0 : 0 ≤ h := by positivity
  have hhθ : h * (L + 1) < θ := by
    rw [hh, div_mul_eq_mul_div, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hθ0] at hN
    linarith
  set q : ℕ → Y := fun i ↦ γ (i * h) with hq
  have hmem : ∀ i, i ≤ N → (i : ℝ) * h ∈ Icc 0 D := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    have : (i : ℝ) ≤ N := by exact_mod_cast hi
    calc (i : ℝ) * h ≤ N * h := by gcongr
      _ = D := by rw [hh]; field_simp
  have hstep : ∀ i < N, dist (q i) (q (i + 1)) = h := by
    intro i hi
    simp only [hq]
    rw [hγ _ (hmem i hi.le) _ (hmem (i + 1) hi), Nat.cast_succ]
    rw [show (i : ℝ) * h - (i + 1) * h = -h by ring, abs_neg, abs_of_nonneg hh0]
  have hloc : ∀ i < N, ‖u (q i) - u (q (i + 1))‖ ≤ h := by
    intro i hi
    have b1 := hbound _ (hmem i hi.le)
    have b2 := hbound _ (hmem (i + 1) hi)
    rw [← hstep i hi]
    refine H.norm_sub_le_dist_of_close ?_ (by simp only [hq]; linarith)
    rw [hstep i hi]
    simp only [hq]
    nlinarith
  have hq0 : q 0 = a := by simp [hq, h0]
  have hqN : q N = b := by
    simp only [hq]
    rw [show (N : ℝ) * h = D by rw [hh]; field_simp, h1]
  have := dist_le_range_sum_dist (fun i ↦ u (q i)) N
  rw [hq0, hqN] at this
  rw [← dist_eq_norm]
  calc dist (u a) (u b) ≤ ∑ i ∈ Finset.range N, dist (u (q i)) (u (q (i + 1))) := this
    _ ≤ ∑ _i ∈ Finset.range N, h := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [dist_eq_norm]
        exact hloc i (Finset.mem_range.1 hi)
    _ = D := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh]; field_simp

theorem abs_coord_le_dist_base {x : Y} (hx : dist o x < 2) (i : Fin k) :
    |u x i| ≤ dist o x := by
  have h := H.norm_sub_le_dist (a := x) (b := o) (by rw [dist_self, dist_comm x]; linarith)
  rw [H.base, sub_zero, dist_comm] at h
  exact (abs_apply_le_norm _ i).trans h

theorem norm_le_dist_base {x : Y} (hx : dist o x < 2) : ‖u x‖ ≤ dist o x := by
  have h := H.norm_sub_le_dist (a := x) (b := o) (by rw [dist_self, dist_comm x]; linarith)
  rwa [H.base, sub_zero, dist_comm] at h

/-- A move in the coordinate direction `i` (Lemma 17.3 with `v = u(x) + s e_i`). -/
theorem exists_move {x : Y} (hx : dist o x < 2) (i : Fin k) {s : ℝ} (hs : |s| < 4) :
    ∃ y, dist o y < 8 ∧ dist x y = |s| ∧
      u y = u x + s • EuclideanSpace.single i (1 : ℝ) := by
  have hn : ‖s • EuclideanSpace.single i (1 : ℝ)‖ = |s| := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  obtain ⟨y, hy8, hd, hu⟩ := H.surj x hx (u x + s • EuclideanSpace.single i (1 : ℝ))
    (by rw [add_sub_cancel_left, hn]; exact hs)
  refine ⟨y, hy8, ?_, hu⟩
  rw [← hd, hu, sub_add_cancel_left, norm_neg, hn]

/-- The squared distance to `o` of a coordinate projection. -/
theorem dist_sq_proj {i : Fin k} {x a : Y} (hx : dist o x < 1) (ha : dist x a = |u x i|)
    (hai : u a i = 0) : dist o a ^ 2 = dist o x ^ 2 - (u x i) ^ 2 ∧ dist o a < 2 := by
  have hs := H.abs_coord_le_dist_base (x := x) (by linarith) i
  have hNa : dist o a < 2 := by
    have := dist_triangle o x a
    linarith
  have hp := H.pythi i o a x (by simp) hNa (by linarith) (by rw [H.base, hai]; rfl)
    (by rw [hai, zero_sub, abs_neg, dist_comm, ha])
  rw [dist_comm a x, ha, sq_abs] at hp
  exact ⟨by linarith, hNa⟩

/-- The fibre over `a'`, case `s t ≤ 0`. -/
theorem dist_fiber_nonpos {i : Fin k} {a' c y : Y} {s t : ℝ} (hst : s * t ≤ 0)
    (hNa' : dist o a' ^ 2 + t ^ 2 < 1) (hs1 : |s| < 1) (hdc : dist a' c = |s|)
    (huci : u c i = s) (hNc : dist o c ^ 2 = dist o a' ^ 2 + s ^ 2) (hya' : dist a' y = |t|)
    (huyi : u y i = t) (hoy : dist o y < 1) : dist c y = |s - t| := by
  have hm : |s| * |t| = -(s * t) := by rw [← abs_mul, abs_of_nonpos hst]
  have habs : |s - t| = |s| + |t| := by
    have h1 : |s - t| ^ 2 = (|s| + |t|) ^ 2 := by
      rw [sq_abs, add_sq, sq_abs, sq_abs]
      linear_combination (-2 : ℝ) * hm
    have h2 := abs_nonneg (s - t)
    have h3 : 0 ≤ |s| + |t| := by positivity
    exact (pow_left_inj₀ h2 h3 two_ne_zero).1 h1
  have hup : dist c y ≤ |s - t| := by
    have := dist_triangle c a' y
    rw [dist_comm c a', hdc, hya'] at this
    linarith
  refine le_antisymm hup ?_
  have ht1 : |t| < 1 := by
    have : |t| ^ 2 < 1 := by rw [sq_abs]; nlinarith [sq_nonneg (dist o a')]
    nlinarith [abs_nonneg t]
  have hc' : dist o c + |t| < 2 := by
    have hs2 : s ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    have hN : dist o c ^ 2 < (2 - |t|) ^ 2 := by
      have e1 : (2 - |t|) ^ 2 = 4 - 4 * |t| + |t| ^ 2 := by ring
      have e2 : 0 ≤ (1 - |t|) ^ 2 := sq_nonneg _
      have e3 : (1 - |t|) ^ 2 = 1 - 2 * |t| + |t| ^ 2 := by ring
      have e4 := sq_abs t
      rw [hNc, e1]
      linarith
    by_contra hcon
    push Not at hcon
    have := pow_le_pow_left₀ (by linarith) (show 2 - |t| ≤ dist o c by linarith) 2
    linarith
  have hsum : dist o c + dist o y + dist c y < 4 := by linarith
  have := H.norm_sub_le_dist hsum
  calc |s - t| = |(u c - u y) i| := by simp [huci, huyi]
    _ ≤ ‖u c - u y‖ := abs_apply_le_norm _ _
    _ ≤ dist c y := this

/-- The fibre over `a'`, case `0 < s t`, `|s| ≤ |t|`. -/
theorem dist_fiber_le {i : Fin k} {a' c y : Y} {s t : ℝ} (hst : 0 < s * t) (hle : |s| ≤ |t|)
    (hNa' : dist o a' ^ 2 + t ^ 2 < 1) (hs1 : |s| < 1) (hai' : u a' i = 0)
    (hdc : dist a' c = |s|) (huci : u c i = s) (hNc2 : dist o c < 2) (hya' : dist a' y = |t|)
    (huyi : u y i = t) (hoy : dist o y < 1) : dist c y = |s - t| := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hst
  have ht1 : |t| < 1 := by
    have : |t| ^ 2 < 1 := by rw [sq_abs]; nlinarith [sq_nonneg (dist o a')]
    nlinarith [abs_nonneg t]
  obtain ⟨y', -, hdy', huy'⟩ := H.exists_move (x := c) hNc2 i (s := t - s)
    (by have := abs_sub t s; linarith)
  have huy'i : u y' i = t := by rw [huy', move_apply_self, huci]; ring
  have hsame : |s| + |t - s| = |t| := by
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have htn : t < 0 := by nlinarith
      rw [abs_of_neg hneg, abs_of_neg htn] at hle ⊢
      rw [abs_of_nonpos (by linarith)]; ring
    · have htp : 0 < t := by nlinarith
      rw [abs_of_pos hpos, abs_of_pos htp] at hle ⊢
      rw [abs_of_nonneg (by linarith)]; ring
  have ha'y' : dist a' y' ≤ |t| := by
    have := dist_triangle a' c y'
    rw [hdc, hdy'] at this
    linarith
  have hNy' : dist o y' < 2 := by
    have h1 := dist_triangle o a' y'
    have h2 : dist o a' + |t| < 2 :=
      add_lt_two_of_sq dist_nonneg (abs_nonneg t) (by rw [sq_abs]; linarith)
    linarith
  have hoa' : dist o a' < 2 := by nlinarith [sq_nonneg t, dist_nonneg (x := o) (y := a')]
  have hp := H.pythi i y' y a' hNy' (by linarith) hoa' (by rw [huy'i, huyi])
    (by rw [huyi, hai', sub_zero, ← hya', dist_comm])
  have hyy := eq_of_dist_sq_le hp (by rw [dist_comm, hya']) (by rw [dist_comm]; exact ha'y')
  rw [hyy] at hdy'
  rw [hdy', abs_sub_comm]

/-- The fibre over `a'`, case `0 < s t`, `|t| < |s|`. -/
theorem dist_fiber_lt {i : Fin k} {a' c y : Y} {s t : ℝ} (hst : 0 < s * t) (hlt : |t| < |s|)
    (hNa'1 : dist o a' < 1) (hs1 : |s| < 1) (hai' : u a' i = 0)
    (hdc : dist a' c = |s|) (huci : u c i = s) (hNc2 : dist o c < 2) (hya' : dist a' y = |t|)
    (huyi : u y i = t) (hoy : dist o y < 1) : dist c y = |s - t| := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hst
  obtain ⟨c', -, hdc', huc'⟩ := H.exists_move (x := y) (by linarith) i (s := s - t)
    (by have := abs_sub s t; linarith)
  have huc'i : u c' i = s := by rw [huc', move_apply_self, huyi]; ring
  have hsame : |t| + |s - t| = |s| := by
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have htn : t < 0 := by nlinarith
      rw [abs_of_neg hneg, abs_of_neg htn] at hlt ⊢
      rw [abs_of_nonpos (by linarith)]; ring
    · have htp : 0 < t := by nlinarith
      rw [abs_of_pos hpos, abs_of_pos htp] at hlt ⊢
      rw [abs_of_nonneg (by linarith)]; ring
  have ha'c' : dist a' c' ≤ |s| := by
    have := dist_triangle a' y c'
    rw [hya', hdc'] at this
    linarith
  have hNc' : dist o c' < 2 := by
    have h1 := dist_triangle o a' c'
    linarith
  have hp := H.pythi i c' c a' hNc' hNc2 (by linarith) (by rw [huc'i, huci])
    (by rw [huci, hai', sub_zero, dist_comm, hdc])
  have hcc := eq_of_dist_sq_le hp (by rw [dist_comm, hdc]) (by rw [dist_comm]; exact ha'c')
  rw [← hcc, dist_comm, hdc']

/-- **The splitting of one coordinate** on `B_1(o)` (notes, p. 112, Cases 1–2; the fibre argument
is given for both signs of `u_i`). If `a`, `a'` are the projections of `x`, `y ∈ B_1(o)` onto
`{u_i = 0}`, then `d(x, y)² = d(a, a')² + (u_i(x) - u_i(y))²`. -/
theorem dist_sq_coord {i : Fin k} {x y a a' : Y} (hx : dist o x < 1) (hy : dist o y < 1)
    (ha : dist x a = |u x i|) (hai : u a i = 0) (ha' : dist y a' = |u y i|)
    (hai' : u a' i = 0) : dist x y ^ 2 = dist a a' ^ 2 + (u x i - u y i) ^ 2 := by
  set s := u x i with hsdef
  set t := u y i with htdef
  have hs : |s| ≤ dist o x := H.abs_coord_le_dist_base (x := x) (by linarith) i
  have hs1 : |s| < 1 := by linarith
  obtain ⟨hNa, hNa2⟩ := H.dist_sq_proj hx ha hai
  obtain ⟨hNa', hNa'2⟩ := H.dist_sq_proj hy ha' hai'
  have hNa'y : dist o a' ^ 2 + t ^ 2 < 1 := by
    rw [hNa']; nlinarith [dist_nonneg (x := o) (y := y)]
  have hNa'1 : dist o a' < 1 := by nlinarith [sq_nonneg t, dist_nonneg (x := o) (y := a')]
  -- the horizontal translate `c` of `a'` to the level `s`
  obtain ⟨c, -, hdc, huc⟩ := H.exists_move (x := a') (by linarith) i (s := s) (by linarith)
  have huci : u c i = s := by rw [huc, move_apply_self, hai', zero_add]
  have hNc2 : dist o c < 2 := by
    have := dist_triangle o a' c
    linarith
  have hNc : dist o c ^ 2 = dist o a' ^ 2 + s ^ 2 := by
    have hp := H.pythi i o a' c (by simp) (by linarith) hNc2 (by rw [H.base, hai']; rfl)
      (by rw [hai', huci, zero_sub, abs_neg, hdc])
    rw [hdc, sq_abs] at hp
    linarith
  -- Lemma H: `d(x, c) = d(a, a')`
  have H1 := H.pythi i a' a x (by linarith) hNa2 (by linarith) (by rw [hai', hai])
    (by rw [hai, zero_sub, abs_neg, dist_comm, ha])
  have H2 := H.pythi i x c a' (by linarith) hNc2 (by linarith) (by rw [huci])
    (by rw [huci, hai', sub_zero, dist_comm, hdc])
  have hxc : dist x c ^ 2 = dist a a' ^ 2 := by
    have e1 : dist a x = |s| := by rw [dist_comm, ha]
    have e2 : dist c a' = |s| := by rw [dist_comm, hdc]
    rw [e1] at H1
    rw [e2] at H2
    rw [dist_comm a' a, dist_comm a' x] at H1
    linarith
  -- the fibre: `d(c, y) = |s - t|`
  have hya' : dist a' y = |t| := by rw [dist_comm, ha']
  have hcy : dist c y = |s - t| := by
    rcases le_or_gt (s * t) 0 with hst | hst
    · exact H.dist_fiber_nonpos hst hNa'y hs1 hdc huci hNc hya' rfl hy
    · rcases le_or_gt |s| |t| with hle | hlt
      · exact H.dist_fiber_le hst hle hNa'y hs1 hai' hdc huci hNc2 hya' rfl hy
      · exact H.dist_fiber_lt hst hlt hNa'1 hs1 hai' hdc huci hNc2 hya' rfl hy
  -- the final Pythagorean identity
  have hp := H.pythi i x c y (by linarith) hNc2 (by linarith) (by rw [huci])
    (by rw [huci, hcy])
  rw [hcy, sq_abs, hxc] at hp
  linarith

/-- The coordinate projection of a point of `B_1(o)` onto `{u_i = 0}`. -/
theorem exists_proj (i : Fin k) {x : Y} (hx : dist o x < 1) :
    ∃ a, dist o a < 1 ∧ dist x a = |u x i| ∧
      u a = u x + (-u x i) • EuclideanSpace.single i (1 : ℝ) := by
  have hs := H.abs_coord_le_dist_base (x := x) (by linarith) i
  obtain ⟨a, -, hd, hu⟩ := H.exists_move (x := x) (by linarith) i (s := -u x i)
    (by rw [abs_neg]; linarith)
  rw [abs_neg] at hd
  have hai : u a i = 0 := by rw [hu, move_apply_self]; ring
  obtain ⟨hN, -⟩ := H.dist_sq_proj hx hd hai
  refine ⟨a, ?_, hd, hu⟩
  have : dist o a ^ 2 < 1 := by nlinarith [sq_nonneg (u x i), dist_nonneg (x := o) (y := x)]
  nlinarith [dist_nonneg (x := o) (y := a)]

/-- The coordinate projection `π_i` (the identity outside `B_1(o)`). -/
def proj (i : Fin k) (x : Y) : Y :=
  if hx : dist o x < 1 then Classical.choose (H.exists_proj i hx) else x

theorem proj_spec (i : Fin k) {x : Y} (hx : dist o x < 1) :
    dist o (H.proj i x) < 1 ∧ dist x (H.proj i x) = |u x i| ∧
      u (H.proj i x) = u x + (-u x i) • EuclideanSpace.single i (1 : ℝ) := by
  simp only [proj, hx, ↓reduceDIte]
  exact Classical.choose_spec (H.exists_proj i hx)

theorem proj_apply (i : Fin k) {x : Y} (hx : dist o x < 1) (j : Fin k) :
    u (H.proj i x) j = if j = i then 0 else u x j := by
  rw [(H.proj_spec i hx).2.2]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- The iterated coordinate projections `π_{m-1} ∘ ⋯ ∘ π_0`. -/
def iterProj : ℕ → Y → Y
  | 0, x => x
  | m + 1, x => if h : m < k then H.proj ⟨m, h⟩ (iterProj m x) else iterProj m x

theorem iterProj_spec {x : Y} (hx : dist o x < 1) (m : ℕ) :
    dist o (H.iterProj m x) < 1 ∧
      ∀ j : Fin k, u (H.iterProj m x) j = if j.val < m then 0 else u x j := by
  induction m with
  | zero => exact ⟨hx, fun j ↦ by simp [iterProj]⟩
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    by_cases h : m < k
    · simp only [iterProj, h, ↓reduceDIte]
      refine ⟨(H.proj_spec _ ih1).1, fun j ↦ ?_⟩
      rw [H.proj_apply _ ih1, ih2]
      by_cases hj : j = ⟨m, h⟩
      · subst hj; simp
      · have hjm : j.val ≠ m := fun e ↦ hj (Fin.ext e)
        simp only [hj, ↓reduceIte]
        by_cases hlt : j.val < m
        · simp [hlt, show j.val < m + 1 by omega]
        · simp [hlt, show ¬ j.val < m + 1 by omega]
    · simp only [iterProj, h, ↓reduceDIte]
      refine ⟨ih1, fun j ↦ ?_⟩
      rw [ih2]
      have := j.isLt
      simp [show j.val < m by omega, show j.val < m + 1 by omega]

theorem dist_sq_iterProj {x y : Y} (hx : dist o x < 1) (hy : dist o y < 1) (m : ℕ) :
    dist x y ^ 2 - ‖u x - u y‖ ^ 2 =
      dist (H.iterProj m x) (H.iterProj m y) ^ 2 -
        ‖u (H.iterProj m x) - u (H.iterProj m y)‖ ^ 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ih]
    by_cases h : m < k
    · simp only [iterProj, h, ↓reduceDIte]
      set X := H.iterProj m x
      set Y' := H.iterProj m y
      set i : Fin k := ⟨m, h⟩
      have hX := (H.iterProj_spec hx m).1
      have hY := (H.iterProj_spec hy m).1
      obtain ⟨-, hdX, huX⟩ := H.proj_spec i hX
      obtain ⟨-, hdY, huY⟩ := H.proj_spec i hY
      have hK := H.dist_sq_coord hX hY hdX (by rw [H.proj_apply i hX]; simp)
        hdY (by rw [H.proj_apply i hY]; simp)
      have hw := norm_sq_eq_sub_single_add (u X - u Y') i
      have hsub : (u X - u Y') i = u X i - u Y' i := by simp
      rw [hsub] at hw
      have he : u (H.proj i X) - u (H.proj i Y') =
          (u X - u Y') - (u X i - u Y' i) • EuclideanSpace.single i (1 : ℝ) := by
        rw [huX, huY]
        module
      rw [he]
      linarith
    · simp only [iterProj, h, ↓reduceDIte]

/-- The projection `π = π_{k-1} ∘ ⋯ ∘ π_0` onto `u⁻¹(0)`. -/
def projFull (x : Y) : Y := H.iterProj k x

theorem projFull_spec {x : Y} (hx : dist o x < 1) :
    dist o (H.projFull x) < 1 ∧ u (H.projFull x) = 0 := by
  obtain ⟨h1, h2⟩ := H.iterProj_spec hx k
  refine ⟨h1, ?_⟩
  ext j
  rw [projFull, h2]
  simp [j.isLt]

/-- **The product formula** on `B_1(o)`: `d(x, y)² = d(π x, π y)² + |u(x) - u(y)|²`. -/
theorem dist_sq_projFull {x y : Y} (hx : dist o x < 1) (hy : dist o y < 1) :
    dist x y ^ 2 = dist (H.projFull x) (H.projFull y) ^ 2 + ‖u x - u y‖ ^ 2 := by
  have h := H.dist_sq_iterProj hx hy k
  rw [← projFull, ← projFull, (H.projFull_spec hx).2, (H.projFull_spec hy).2, sub_zero,
    norm_zero] at h
  linarith

theorem proj_eq_self {i : Fin k} {x : Y} (hx : dist o x < 1) (h0 : u x = 0) :
    H.proj i x = x := by
  have := (H.proj_spec i hx).2.1
  rw [h0] at this
  simp only [PiLp.zero_apply, abs_zero] at this
  exact (dist_eq_zero.1 this).symm

theorem iterProj_eq_self {x : Y} (hx : dist o x < 1) (h0 : u x = 0) (m : ℕ) :
    H.iterProj m x = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < k
    · simp only [iterProj, h, ↓reduceDIte, ih]; exact H.proj_eq_self hx h0
    · simp only [iterProj, h, ↓reduceDIte, ih]

theorem projFull_eq_self {x : Y} (hx : dist o x < 1) (h0 : u x = 0) : H.projFull x = x :=
  H.iterProj_eq_self hx h0 k

/-- `π x` is at distance `|u(x)|` from `x`. -/
theorem dist_projFull {x : Y} (hx : dist o x < 1) : dist x (H.projFull x) = ‖u x‖ := by
  obtain ⟨h1, h2⟩ := H.projFull_spec hx
  have h := H.dist_sq_projFull hx h1
  rw [H.projFull_eq_self h1 h2, dist_self, h2, sub_zero] at h
  have := dist_nonneg (x := x) (y := H.projFull x)
  nlinarith [norm_nonneg (u x)]

/-- **Uniqueness of the projection**: a point `a ∈ u⁻¹(0) ∩ B_1(o)` at distance `|u(b)|` from
`b ∈ B_1(o)` is `π b`. -/
theorem projFull_eq_of {a b : Y} (ha : dist o a < 1) (ha0 : u a = 0) (hb : dist o b < 1)
    (hab : dist a b = ‖u b‖) : H.projFull b = a := by
  obtain ⟨h1, h2⟩ := H.projFull_spec hb
  have hp := H.pyth (H.projFull b) a b (by linarith) (by linarith) (by linarith)
    (by rw [h2, ha0]) (by rw [ha0, zero_sub, norm_neg, hab])
  rw [dist_comm (H.projFull b) b, H.dist_projFull hb, hab] at hp
  have : dist (H.projFull b) a ^ 2 = 0 := by linarith
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)

/-- **Every pair of the product ball is attained**: for `a ∈ u⁻¹(0)` and `v ∈ ℝᵏ` with
`d(o, a)² + |v|² < 1` there is `b ∈ B_1(o)` with `u(b) = v` and `π b = a`. -/
theorem exists_preimage {a : Y} (ha0 : u a = 0) {v : 𝔼 k}
    (hav : dist o a ^ 2 + ‖v‖ ^ 2 < 1) :
    ∃ b, dist o b < 1 ∧ u b = v ∧ H.projFull b = a ∧ dist o b ^ 2 = dist o a ^ 2 + ‖v‖ ^ 2 := by
  have hoa : dist o a < 1 := by nlinarith [norm_nonneg v, dist_nonneg (x := o) (y := a)]
  have hv : ‖v‖ < 1 := by nlinarith [norm_nonneg v, dist_nonneg (x := o) (y := a)]
  obtain ⟨b, -, hd, hub⟩ := H.surj a (by linarith) v (by rw [ha0, sub_zero]; linarith)
  rw [ha0, zero_sub, norm_neg, hub] at hd
  have hob : dist o b < 2 := by
    have := dist_triangle o a b
    linarith
  have hp := H.pyth o a b (by simp) (by linarith) hob (by rw [H.base, ha0])
    (by rw [ha0, hub, zero_sub, norm_neg, hd])
  rw [← hd] at hp
  have hN : dist o b ^ 2 = dist o a ^ 2 + ‖v‖ ^ 2 := by linarith
  have hob1 : dist o b < 1 := by
    nlinarith [dist_nonneg (x := o) (y := b)]
  refine ⟨b, hob1, hub, H.projFull_eq_of hoa ha0 hob1 (by rw [hub, hd]), hN⟩

end SplitLimitHyp

end RicciGeometry
