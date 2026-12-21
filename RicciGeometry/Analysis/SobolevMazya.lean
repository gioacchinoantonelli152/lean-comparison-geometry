module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Maz'ya's truncation argument (real-variable part)

Supporting lemmas for the local Sobolev inequality (route: Faber–Krahn on the level sets of `w`
plus Maz'ya's dyadic truncation, giving the strong `L^q` bound with gain `q = ν/(ν − 1) > 1`).
Levels `t_k = t₀ 2^k`; `m_k` stands for the (normalized) measure of `{w > t_k}`.

* `le_of_le_add_mul_rpow`: `S ≤ A + L S^{1/ν}` implies `S ≤ 2A + (2L)^{ν/(ν−1)}`.
* `sum_rpow_mul_le_mazya`: the dyadic Faber–Krahn inequalities
  `t_k m_{k+1} ≤ K m_k^{1/ν} (c I_k + t_k m_k)` give
  `∑_{k ≤ N} t_k^q m_k ≤ 2 t₀^q m₀ + (2 · 2^q K ∑_{k<N} (c I_k + t_k m_k))^q`.
* `rpow_le_layer`, `sum_indicator_le_two`, `sum_mul_indicator_le_two_mul`: pointwise layer-cake
  and overlap bounds for the dyadic levels.
-/

@[expose] public section

noncomputable section

open Finset

namespace RicciGeometry

/-- Absorption: `S ≤ A + L S^{1/ν}` with `ν > 1` implies `S ≤ 2A + (2L)^{ν/(ν−1)}`. -/
theorem le_of_le_add_mul_rpow {S A L ν : ℝ} (_hS : 0 ≤ S) (hA : 0 ≤ A) (hL : 0 ≤ L) (hν : 1 < ν)
    (h : S ≤ A + L * S ^ (1 / ν)) : S ≤ 2 * A + (2 * L) ^ (ν / (ν - 1)) := by
  by_cases h2 : S ≤ 2 * A
  · have : 0 ≤ (2 * L) ^ (ν / (ν - 1)) := Real.rpow_nonneg (by positivity) _
    linarith
  push Not at h2
  have hS0 : 0 < S := by linarith
  have hν0 : 0 < ν := by linarith
  have hsplit : S = S ^ (1 / ν) * S ^ (1 - 1 / ν) := by
    rw [← Real.rpow_add hS0]; norm_num
  have hpos : 0 < S ^ (1 / ν) := Real.rpow_pos_of_pos hS0 _
  have hlt : S ^ (1 - 1 / ν) ≤ 2 * L := by
    have h3 : S ^ (1 / ν) * S ^ (1 - 1 / ν) ≤ S ^ (1 / ν) * (2 * L) := by
      rw [← hsplit]; nlinarith
    exact le_of_mul_le_mul_left h3 hpos
  have he : (1 - 1 / ν) * (ν / (ν - 1)) = 1 := by
    field_simp
  calc S = (S ^ (1 - 1 / ν)) ^ (ν / (ν - 1)) := by
        rw [← Real.rpow_mul hS0.le, he, Real.rpow_one]
    _ ≤ (2 * L) ^ (ν / (ν - 1)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS0.le _) hlt (by
          have : 0 < ν - 1 := by linarith
          positivity)
    _ ≤ 2 * A + (2 * L) ^ (ν / (ν - 1)) := by linarith

/-- **Maz'ya's dyadic iteration** (real-variable form). -/
theorem sum_rpow_mul_le_mazya {ν : ℝ} (hν : 1 < ν) {t₀ : ℝ} (ht₀ : 0 < t₀) {N : ℕ}
    {m I : ℕ → ℝ} (hm : ∀ k, 0 ≤ m k) (hI : ∀ k, 0 ≤ I k) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hfk : ∀ k < N, t₀ * 2 ^ k * m (k + 1) ≤
      K * m k ^ (1 / ν) * (c * I k + t₀ * 2 ^ k * m k)) :
    ∑ k ∈ range (N + 1), (t₀ * 2 ^ k) ^ (ν / (ν - 1)) * m k ≤
      2 * (t₀ ^ (ν / (ν - 1)) * m 0) +
        (2 * (2 ^ (ν / (ν - 1)) * K * ∑ k ∈ range N, (c * I k + t₀ * 2 ^ k * m k))) ^
          (ν / (ν - 1)) := by
  set q := ν / (ν - 1) with hq
  have hν0 : 0 < ν := by linarith
  have hν1 : 0 < ν - 1 := by linarith
  have hq0 : 0 < q := by positivity
  set a : ℕ → ℝ := fun k ↦ (t₀ * 2 ^ k) ^ q * m k with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (hm k)
  set S := ∑ k ∈ range (N + 1), a k with hS
  have hS0 : 0 ≤ S := sum_nonneg fun k _ ↦ ha0 k
  have hqν : q - 1 = q / ν := by rw [hq]; field_simp; ring
  -- one step
  have hstep : ∀ k < N, a (k + 1) ≤
      2 ^ q * K * S ^ (1 / ν) * (c * I k + t₀ * 2 ^ k * m k) := by
    intro k hk
    set tk := t₀ * 2 ^ k with htk
    have htk0 : 0 < tk := by positivity
    have h1 : a (k + 1) = 2 ^ q * tk ^ (q - 1) * (tk * m (k + 1)) := by
      simp only [ha]
      rw [show t₀ * 2 ^ (k + 1) = 2 * tk by rw [htk]; ring, Real.mul_rpow (by norm_num) htk0.le]
      rw [show tk ^ q = tk ^ (q - 1) * tk by
        rw [← Real.rpow_add_one htk0.ne']; ring_nf]
      ring
    have h2 : tk ^ (q - 1) * m k ^ (1 / ν) = a k ^ (1 / ν) := by
      simp only [ha]
      rw [Real.mul_rpow (Real.rpow_nonneg htk0.le _) (hm k), ← Real.rpow_mul htk0.le, hqν]
      congr 2
      ring
    have h3 : a k ^ (1 / ν) ≤ S ^ (1 / ν) := by
      refine Real.rpow_le_rpow (ha0 k) ?_ (by positivity)
      exact single_le_sum (fun j _ ↦ ha0 j) (mem_range.2 (by omega))
    have hJ : 0 ≤ c * I k + tk * m k := by have := hI k; have := hm k; positivity
    rw [h1]
    calc 2 ^ q * tk ^ (q - 1) * (tk * m (k + 1))
        ≤ 2 ^ q * tk ^ (q - 1) * (K * m k ^ (1 / ν) * (c * I k + tk * m k)) := by
          exact mul_le_mul_of_nonneg_left (hfk k hk) (by positivity)
      _ = 2 ^ q * K * (tk ^ (q - 1) * m k ^ (1 / ν)) * (c * I k + tk * m k) := by ring
      _ = 2 ^ q * K * a k ^ (1 / ν) * (c * I k + tk * m k) := by rw [h2]
      _ ≤ 2 ^ q * K * S ^ (1 / ν) * (c * I k + tk * m k) := by gcongr
  set J := ∑ k ∈ range N, (c * I k + t₀ * 2 ^ k * m k) with hJd
  have hSum : S ≤ a 0 + 2 ^ q * K * J * S ^ (1 / ν) := by
    have hsplit : S = ∑ k ∈ range N, a (k + 1) + a 0 := by rw [hS, sum_range_succ']
    have : ∑ k ∈ range N, a (k + 1) ≤
        ∑ k ∈ range N, 2 ^ q * K * S ^ (1 / ν) * (c * I k + t₀ * 2 ^ k * m k) :=
      sum_le_sum fun k hk ↦ hstep k (mem_range.1 hk)
    rw [← mul_sum, ← hJd] at this
    have e : 2 ^ q * K * S ^ (1 / ν) * J = 2 ^ q * K * J * S ^ (1 / ν) := by ring
    linarith
  have hJ0 : 0 ≤ J := sum_nonneg fun k _ ↦ by have := hI k; have := hm k; positivity
  have := le_of_le_add_mul_rpow hS0 (ha0 0) (by positivity) hν hSum
  have e0 : a 0 = t₀ ^ q * m 0 := by simp only [ha, pow_zero, mul_one]
  rw [e0] at this
  calc ∑ k ∈ range (N + 1), (t₀ * 2 ^ k) ^ q * m k = S := rfl
    _ ≤ _ := this
    _ = _ := by ring

/-- **Layer cake, pointwise**: for `0 ≤ y ≤ t₀ 2^N`,
`y^q ≤ [y > 0] t₀^q + ∑_{k<N} [t₀ 2^k < y] (t₀ 2^{k+1})^q`. -/
theorem rpow_le_layer {q : ℝ} (hq : 0 < q) {t₀ : ℝ} (ht₀ : 0 < t₀) {N : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (hyN : y ≤ t₀ * 2 ^ N) :
    y ^ q ≤ (if 0 < y then t₀ ^ q else 0) +
      ∑ k ∈ range N, (if t₀ * 2 ^ k < y then (t₀ * 2 ^ (k + 1)) ^ q else 0) := by
  have hterm : ∀ k, 0 ≤ (if t₀ * 2 ^ k < y then (t₀ * 2 ^ (k + 1)) ^ q else 0) := fun k ↦ by
    split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  have hsum0 := sum_nonneg fun k (_ : k ∈ range N) ↦ hterm k
  rcases hy.eq_or_lt with h0 | h0
  · subst h0
    rw [Real.zero_rpow hq.ne', ite_eq_right (lt_irrefl 0), zero_add]
    exact hsum0
  by_cases hyt : y ≤ t₀
  · rw [ite_eq_left h0]
    have : y ^ q ≤ t₀ ^ q := Real.rpow_le_rpow hy hyt hq.le
    linarith
  push Not at hyt
  -- the level `k` with `t₀ 2^k < y ≤ t₀ 2^{k+1}`
  have hex : ∃ j, y ≤ t₀ * 2 ^ (j + 1) := by
    rcases N with _ | N
    · simp at hyN; linarith
    · exact ⟨N, hyN⟩
  classical
  set j := Nat.find hex with hj
  have hjy : y ≤ t₀ * 2 ^ (j + 1) := Nat.find_spec hex
  have hjlt : t₀ * 2 ^ j < y := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, pow_zero, mul_one]; exact hyt
    · have := Nat.find_min hex (show j - 1 < j by omega)
      push Not at this
      rwa [show j - 1 + 1 = j by omega] at this
  have hjN : j < N := by
    by_contra hc
    push Not at hc
    have : t₀ * 2 ^ N ≤ t₀ * 2 ^ j := by gcongr; norm_num
    linarith
  have hsingle : (if t₀ * 2 ^ j < y then (t₀ * 2 ^ (j + 1)) ^ q else 0) ≤
      ∑ k ∈ range N, (if t₀ * 2 ^ k < y then (t₀ * 2 ^ (k + 1)) ^ q else 0) :=
    single_le_sum (fun k _ ↦ hterm k) (mem_range.2 hjN)
  rw [ite_eq_left hjlt] at hsingle
  have : y ^ q ≤ (t₀ * 2 ^ (j + 1)) ^ q := Real.rpow_le_rpow hy hjy hq.le
  rw [ite_eq_left h0]
  have := Real.rpow_nonneg ht₀.le q
  linarith

/-- Dyadic overlap: at most two of the intervals `[t₀ 2^k, t₀ 2^{k+1}]` contain `y`. -/
theorem sum_indicator_le_two {t₀ : ℝ} (ht₀ : 0 < t₀) (N : ℕ) (y : ℝ) :
    ∑ k ∈ range N, (if t₀ * 2 ^ k ≤ y ∧ y ≤ t₀ * 2 ^ (k + 1) then (1 : ℝ) else 0) ≤ 2 := by
  classical
  by_cases hex : ∃ j, t₀ * 2 ^ j ≤ y ∧ y ≤ t₀ * 2 ^ (j + 1)
  · set j := Nat.find hex with hj
    have hjs := Nat.find_spec hex
    have hsub : (range N).filter (fun k ↦ t₀ * 2 ^ k ≤ y ∧ y ≤ t₀ * 2 ^ (k + 1)) ⊆ {j, j + 1} := by
      intro k hk
      rw [mem_filter] at hk
      have hjk : j ≤ k := Nat.find_min' hex hk.2
      have hk2 : k ≤ j + 1 := by
        by_contra hc
        push Not at hc
        have h1 : t₀ * 2 ^ (j + 2) ≤ t₀ * 2 ^ k := by gcongr; norm_num; omega
        have h2 : t₀ * 2 ^ (j + 1) < t₀ * 2 ^ (j + 2) := by gcongr <;> norm_num
        linarith [hk.2.1, hjs.2]
      rcases (show k = j ∨ k = j + 1 by omega) with h | h <;> simp [h]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    calc (((range N).filter _).card : ℝ) ≤ (({j, j + 1} : Finset ℕ).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ 2 := by exact_mod_cast card_le_two
  · push Not at hex
    rw [sum_eq_zero fun k _ ↦ by
      rw [ite_eq_right (by intro h; exact absurd h.2 (not_le.2 (hex k h.1)))]]
    norm_num

/-- Geometric tail: `∑_{k<N} [t₀ 2^k < y] t₀ 2^k ≤ 2y` for `y ≥ 0`. -/
theorem sum_mul_indicator_le_two_mul {t₀ : ℝ} (ht₀ : 0 < t₀) (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ k ∈ range N, (if t₀ * 2 ^ k < y then t₀ * 2 ^ k else 0) ≤ 2 * y := by
  have key : ∀ N, ∑ k ∈ range N, (if t₀ * 2 ^ k < y then t₀ * 2 ^ k else 0) ≤ 2 * y ∧
      ∑ k ∈ range N, (if t₀ * 2 ^ k < y then t₀ * 2 ^ k else 0) ≤ t₀ * (2 ^ N - 1) := by
    intro N
    induction N with
    | zero => simp; linarith
    | succ N ih =>
      rw [sum_range_succ]
      split_ifs with h
      · constructor
        · have : t₀ * (2 ^ N - 1) + t₀ * 2 ^ N ≤ 2 * y := by nlinarith
          linarith [ih.2]
        · rw [pow_succ]; nlinarith [ih.2]
      · rw [add_zero]
        refine ⟨ih.1, ih.2.trans ?_⟩
        gcongr
        · norm_num
        · exact Nat.le_succ N
  exact (key N).1

end RicciGeometry
