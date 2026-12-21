module

public import IntermediateCurvature.Metric.HopfRinow

/-!
# Restricted dyadic geodesics (metric part of the local Hopf-Rinow theorem)

A localization of
`IntermediateCurvature.exists_constSpeed_geodesic_of_midpoints`: the midpoint hypothesis is only
required for pairs satisfying a predicate `P` that is inherited by both halves of a midpoint
subdivision.

* `chain_good_dist_succ`, `chain_good_dist_eq`: the dyadic chain built from a midpoint function
  that is a midpoint on `P`-pairs has all consecutive pairs `P`-good and is isometric to
  `{0, d/2^n, ..., d}`;
* `exists_constSpeed_geodesic_of_good_midpoints`: in a complete pseudometric space, a `P`-good pair
  is joined by a constant-speed geodesic `[0,1] -> Y`.
-/

@[expose] public section

open Set Filter Topology Metric IntermediateCurvature
open scoped ENNReal NNReal

noncomputable section

namespace RicciGeometry

variable {Y : Type*} [PseudoMetricSpace Y]

section Chain

variable (P : Y → Y → Prop) {m : Y → Y → Y}

/-- All consecutive pairs of the dyadic chain of a good pair are good and `d(x,y)/2^n` apart. -/
theorem chain_good_dist_succ
    (hm : ∀ a b : Y, P a b → P a (m a b) ∧ P (m a b) b ∧ dist a (m a b) = dist a b / 2 ∧
      dist (m a b) b = dist a b / 2) (x y : Y) (hxy : P x y) (n : ℕ) :
    ∀ k < 2 ^ n, P (dyadicChain m x y n k) (dyadicChain m x y n (k + 1)) ∧
      dist (dyadicChain m x y n k) (dyadicChain m x y n (k + 1)) = dist x y / 2 ^ n := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    simpa [dyadicChain] using hxy
  | succ n ih =>
    intro k hk
    have hdiv : dist x y / 2 ^ (n + 1) = dist x y / 2 ^ n / 2 := by rw [pow_succ, div_div]
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hi : i < 2 ^ n := by rw [pow_succ] at hk; omega
      obtain ⟨hP, hd⟩ := ih i hi
      obtain ⟨h1, -, h3, -⟩ := hm _ _ hP
      rw [dyadicChain.succ_two_mul, dyadicChain.succ_two_mul_add_one]
      exact ⟨h1, by rw [h3, hd, hdiv]⟩
    · have hi : i < 2 ^ n := by rw [pow_succ] at hk; omega
      obtain ⟨hP, hd⟩ := ih i hi
      obtain ⟨-, h2, -, h4⟩ := hm _ _ hP
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, dyadicChain.succ_two_mul,
        dyadicChain.succ_two_mul_add_one]
      exact ⟨h2, by rw [h4, hd, hdiv]⟩

/-- The chain of a good pair at level `n` is isometric to `{0, d/2ⁿ, …, d}`. -/
theorem chain_good_dist_eq
    (hm : ∀ a b : Y, P a b → P a (m a b) ∧ P (m a b) b ∧ dist a (m a b) = dist a b / 2 ∧
      dist (m a b) b = dist a b / 2) (x y : Y) (hxy : P x y) (n : ℕ) {i j : ℕ}
    (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ n) :
    dist (dyadicChain m x y n i) (dyadicChain m x y n j) =
      |(j : ℝ) - i| * (dist x y / 2 ^ n) := by
  have key : ∀ {i j : ℕ}, i ≤ j → j ≤ 2 ^ n →
      dist (dyadicChain m x y n i) (dyadicChain m x y n j) = ((j : ℝ) - i) * (dist x y / 2 ^ n) :=
    fun hij hj => dist_eq_of_chain (N := 2 ^ n)
      (fun k hk => (chain_good_dist_succ P hm x y hxy n k hk).2.le)
      (by rw [dyadicChain.zero_right, dyadicChain.two_pow]; push_cast; field_simp; exact le_rfl)
      hij hj
  rcases le_total i j with hij | hji
  · rw [key hij hj, abs_of_nonneg (by simp [hij])]
  · rw [dist_comm, key hji hi, abs_of_nonpos (by simp [hji]), neg_sub]

end Chain

/-- **Geodesics from good midpoints.** Let `P` be a relation on a complete pseudometric space such
that every `P`-pair has an exact midpoint `z` with `P a z` and `P z b`. Then every `P`-pair `x, y`
is joined by a constant-speed geodesic `γ : [0,1] → Y`. -/
theorem exists_constSpeed_geodesic_of_good_midpoints [CompleteSpace Y] (P : Y → Y → Prop)
    (hmid : ∀ a b : Y, P a b → ∃ z, dist a z = dist a b / 2 ∧ dist z b = dist a b / 2 ∧
      P a z ∧ P z b) (x y : Y) (hxy : P x y) :
    ∃ γ : ℝ → Y, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y := by
  classical
  let m : Y → Y → Y := fun a b => if h : P a b then (hmid a b h).choose else a
  have hm' : ∀ a b : Y, P a b → P a (m a b) ∧ P (m a b) b ∧ dist a (m a b) = dist a b / 2 ∧
      dist (m a b) b = dist a b / 2 := by
    intro a b h
    have hs := (hmid a b h).choose_spec
    simp only [m, h, ↓reduceDIte]
    exact ⟨hs.2.2.1, hs.2.2.2, hs.1, hs.2.1⟩
  set D := dist x y
  let c := dyadicChain m x y
  let u : ℝ → ℕ → Y := fun t n => c n ⌊t * 2 ^ n⌋₊
  have hidx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, ⌊t * 2 ^ n⌋₊ ≤ 2 ^ n := by
    intro t ht n
    have : t * 2 ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
      push_cast; exact mul_le_of_le_one_left (by positivity) ht.2
    exact (Nat.floor_le_floor this).trans (by rw [Nat.floor_natCast])
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) 1, CauchySeq (u t) := by
    intro t ht
    refine cauchySeq_of_le_geometric_two (C := D) fun n => ?_
    set k := ⌊t * 2 ^ n⌋₊
    have hk1 : 2 * k ≤ ⌊t * 2 ^ (n + 1)⌋₊ := by
      apply Nat.le_floor
      have := Nat.floor_le (show 0 ≤ t * 2 ^ n by have := ht.1; positivity)
      push_cast; rw [pow_succ]; linarith
    have hk2 : ⌊t * 2 ^ (n + 1)⌋₊ ≤ 2 * k + 1 := by
      have : ⌊t * 2 ^ (n + 1)⌋₊ < 2 * k + 2 := by
        rw [Nat.floor_lt (by have := ht.1; positivity)]
        have := Nat.lt_floor_add_one (t * 2 ^ n)
        push_cast; rw [pow_succ]; linarith
      omega
    have hu : u t n = c (n + 1) (2 * k) := (dyadicChain.succ_two_mul m x y n k).symm
    rw [hu]
    show dist (c (n + 1) (2 * k)) (c (n + 1) ⌊t * 2 ^ (n + 1)⌋₊) ≤ D / 2 / 2 ^ n
    rw [chain_good_dist_eq P hm' x y hxy (n + 1) (hk1.trans (hidx t ht _)) (hidx t ht _)]
    have habs : |((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor
      · have : ((2 * k : ℕ) : ℝ) ≤ ((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hk1
        linarith
      · have : ((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hk2
        push_cast at this ⊢; linarith
    have hD : 0 ≤ D / 2 ^ (n + 1) := by positivity
    calc |((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ)| * (D / 2 ^ (n + 1))
        ≤ 1 * (D / 2 ^ (n + 1)) := mul_le_mul_of_nonneg_right habs hD
      _ = D / 2 / 2 ^ n := by rw [one_mul, pow_succ, mul_comm, ← div_div]
  -- the curve
  let γ : ℝ → Y := fun t => if t = 0 then x else if t = 1 then y else
    if ht : t ∈ Icc (0 : ℝ) 1 then (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose else x
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u t) atTop (𝓝 (γ t)) := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0
      have : u 0 = fun _ => x := funext fun n => by simp [u, c, dyadicChain.zero_right]
      rw [show γ 0 = x by simp [γ], this]; exact tendsto_const_nhds
    by_cases h1 : t = 1
    · subst h1
      have : u 1 = fun _ => y := funext fun n => by
        simp only [u, c, one_mul]
        rw [show ⌊(2 : ℝ) ^ n⌋₊ = 2 ^ n by exact_mod_cast Nat.floor_natCast (2 ^ n)]
        exact dyadicChain.two_pow m x y n
      rw [show γ 1 = y by simp [γ], this]; exact tendsto_const_nhds
    rw [show γ t = (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose by
      simp [γ, h0, h1, ht.1, ht.2]]
    exact (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose_spec
  refine ⟨γ, by simp [γ], by simp [γ], fun s hs t ht => ?_⟩
  have hT : Tendsto (fun n => dist (u s n) (u t n)) atTop (𝓝 (dist (γ s) (γ t))) :=
    (hlim s hs).dist (hlim t ht)
  have hE : ∀ n, dist (u s n) (u t n) =
      |(⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n - (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n| * D := by
    intro n
    simp only [u, c]
    rw [chain_good_dist_eq P hm' x y hxy n (hidx s hs n) (hidx t ht n), ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    ring
  have hT' : Tendsto (fun n => dist (u s n) (u t n)) atTop (𝓝 (|t - s| * D)) := by
    simp_rw [hE]
    exact (((tendsto_floor_mul_two_pow_div ht.1).sub
      (tendsto_floor_mul_two_pow_div hs.1)).abs).mul_const D
  rw [tendsto_nhds_unique hT hT', abs_sub_comm]

end RicciGeometry
