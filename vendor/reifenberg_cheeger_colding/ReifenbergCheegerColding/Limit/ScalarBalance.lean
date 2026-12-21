module

public import ReifenbergCheegerColding.Limit.ScalarEnvelopes
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology
namespace ReifenbergCheegerColding

/-- A dyadic scale can be chosen within a factor two above any number at least one. -/
theorem exists_dyadic_between (Y : ℝ) (hY : 1 ≤ Y) :
    ∃ k : ℕ, Y ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * Y := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hY (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, hn'.le, ?_⟩
  calc
    (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    _ ≤ 2 * Y := mul_le_mul_of_nonneg_left hn (by norm_num)

/-- Scalar dyadic envelopes imply power bounds, uniformly over the initial distance
and over the number being bounded. The initial comparison constants are arbitrary
positive numbers. -/
theorem exists_power_bounds_of_dyadic_envelopes
    (q α c₁ c₂ D : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hqα : (2 : ℝ) ^ α = q)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hD : 0 < D) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (x L : ℝ), 0 < x → x ≤ 2 →
        (∀ k : ℕ, c₁ * x / q ^ k - D / (2 : ℝ) ^ k ≤ L ∧
          L ≤ c₂ * q ^ k * x + D / (2 : ℝ) ^ k) →
        B * x ^ (1 / (1 - α)) ≤ L ∧ L ≤ A * x ^ (1 / (1 + α)) := by
  let p : ℝ := 1 / (1 + α)
  let m : ℝ := 1 / (1 - α)
  let h : ℝ := α / (1 - α)
  let M : ℝ := max 2 (2 * D / c₁)
  let A : ℝ := 4 * (c₂ + D)
  let B : ℝ := c₁ / (4 * M ^ h)
  have hp₀ : 0 < p := by dsimp [p]; positivity
  have hp₁ : p < 1 := by
    dsimp [p]
    exact (div_lt_one (by linarith : 0 < 1 + α)).2 (by linarith)
  have hm₀ : 0 < m := by dsimp [m]; exact one_div_pos.mpr (by linarith)
  have hγ₀ : 0 < 1 - α := sub_pos.mpr hα₁
  have hh₀ : 0 < h := div_pos hα₀ hγ₀
  have hM₂ : (2 : ℝ) ≤ M := le_max_left _ _
  have hM₀ : 0 < M := lt_of_lt_of_le (by norm_num) hM₂
  have hpα : p * α = 1 - p := by
    dsimp [p]
    field_simp [ne_of_gt (show 0 < 1 + α by linarith)]
    ring
  have hmγ : m * (1 - α) = 1 := by
    dsimp [m]
    exact one_div_mul_cancel hγ₀.ne'
  have hmα : m * α = h := by dsimp [m, h]; ring
  have hhm : h + 1 = m := by
    dsimp [h, m]
    field_simp [hγ₀.ne']
    ring
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by
    dsimp [B]
    exact div_pos hc₁ (mul_pos (by norm_num) (Real.rpow_pos_of_pos hM₀ h))
  have hpow (k : ℕ) : q ^ k = ((2 : ℝ) ^ k) ^ α := by
    rw [← hqα]
    exact Real.rpow_pow_comm (by norm_num) α k
  refine ⟨A, B, hA, hB, ?_⟩
  intro x L hx hx₂ henv
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hxm : 0 < x ^ m := Real.rpow_pos_of_pos hx m
  have hupper : L ≤ A * x ^ p := by
    let Y : ℝ := (2 / x) ^ p
    have hratio : 1 ≤ 2 / x := (le_div_iff₀ hx).2 (by simpa using hx₂)
    have hY₁ : 1 ≤ Y := Real.one_le_rpow hratio hp₀.le
    have hY₀ : 0 < Y := lt_of_lt_of_le zero_lt_one hY₁
    obtain ⟨k, hklo, hkhi⟩ := exists_dyadic_between Y hY₁
    have hP₀ : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hqbound : q ^ k ≤ 2 * Y ^ α := by
      calc
        q ^ k = ((2 : ℝ) ^ k) ^ α := hpow k
        _ ≤ (2 * Y) ^ α := Real.rpow_le_rpow hP₀.le hkhi hα₀.le
        _ = q * Y ^ α := by rw [Real.mul_rpow (by norm_num) hY₀.le, hqα]
        _ ≤ 2 * Y ^ α :=
          mul_le_mul_of_nonneg_right hq₂.le (Real.rpow_nonneg hY₀.le α)
    have hYαx : Y ^ α * x = (2 : ℝ) ^ (1 - p) * x ^ p := by
      calc
        Y ^ α * x = ((2 : ℝ) / x) ^ (1 - p) * x := by
          dsimp [Y]
          rw [← Real.rpow_mul (div_nonneg (by norm_num) hx.le), hpα]
        _ = (2 : ℝ) ^ (1 - p) * (x / x ^ (1 - p)) := by
          rw [Real.div_rpow (by norm_num) hx.le]
          ring
        _ = (2 : ℝ) ^ (1 - p) * x ^ p := by
          congr 1
          apply (div_eq_iff (Real.rpow_pos_of_pos hx (1 - p)).ne').2
          rw [← Real.rpow_add hx]
          have he : p + (1 - p) = 1 := by ring
          rw [he, Real.rpow_one]
    have htwo : (2 : ℝ) ^ (1 - p) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 - p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hYαx_le : Y ^ α * x ≤ 2 * x ^ p := by
      rw [hYαx]
      exact mul_le_mul_of_nonneg_right htwo hxp.le
    have hprod : x ^ p * Y = (2 : ℝ) ^ p := by
      dsimp [Y]
      rw [← Real.mul_rpow hx.le (div_nonneg (by norm_num) hx.le)]
      congr 1
      field_simp
    have hDY : D / Y ≤ D * x ^ p := by
      apply (div_le_iff₀ hY₀).2
      calc
        D = D * 1 := by ring
        _ ≤ D * (2 : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow (by norm_num) hp₀.le) hD.le
        _ = (D * x ^ p) * Y := by rw [mul_assoc, hprod]
    have htail : D / (2 : ℝ) ^ k ≤ D * x ^ p := by
      exact (div_le_div_of_nonneg_left hD.le hY₀ hklo).trans hDY
    calc
      L ≤ c₂ * q ^ k * x + D / (2 : ℝ) ^ k := (henv k).2
      _ ≤ c₂ * (2 * Y ^ α) * x + D * x ^ p := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqbound hc₂.le) hx.le)
          htail
      _ = (2 * c₂) * (Y ^ α * x) + D * x ^ p := by ring
      _ ≤ (2 * c₂) * (2 * x ^ p) + D * x ^ p := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hYαx_le (show 0 ≤ 2 * c₂ by positivity))
          le_rfl
      _ ≤ A * x ^ p := by
        dsimp [A]
        nlinarith only [mul_nonneg hD.le hxp.le]
  have hlower : B * x ^ m ≤ L := by
    let Y : ℝ := (M / x) ^ m
    have hratio : 1 ≤ M / x := (le_div_iff₀ hx).2 (by simpa using hx₂.trans hM₂)
    have hY₁ : 1 ≤ Y := Real.one_le_rpow hratio hm₀.le
    have hY₀ : 0 < Y := lt_of_lt_of_le zero_lt_one hY₁
    obtain ⟨k, hklo, hkhi⟩ := exists_dyadic_between Y hY₁
    let P : ℝ := (2 : ℝ) ^ k
    have hP₀ : 0 < P := pow_pos (by norm_num) k
    have hPα₀ : 0 < P ^ α := Real.rpow_pos_of_pos hP₀ α
    have hYα₀ : 0 < Y ^ α := Real.rpow_pos_of_pos hY₀ α
    have hqpow : q ^ k = P ^ α := hpow k
    have hPbound : P ^ α ≤ 2 * Y ^ α := by
      calc
        P ^ α ≤ (2 * Y) ^ α := Real.rpow_le_rpow hP₀.le hkhi hα₀.le
        _ = q * Y ^ α := by rw [Real.mul_rpow (by norm_num) hY₀.le, hqα]
        _ ≤ 2 * Y ^ α := mul_le_mul_of_nonneg_right hq₂.le hYα₀.le
    have hYγ : Y ^ (1 - α) = M / x := by
      dsimp [Y]
      rw [← Real.rpow_mul (div_nonneg hM₀.le hx.le), hmγ, Real.rpow_one]
    have hMbound : M ≤ x * P ^ (1 - α) := by
      have hle : M / x ≤ P ^ (1 - α) := by
        rw [← hYγ]
        exact Real.rpow_le_rpow hY₀.le hklo hγ₀.le
      have := (div_le_iff₀ hx).mp hle
      simpa only [mul_comm] using this
    have hDM : D ≤ c₁ * M / 2 := by
      have hle : 2 * D / c₁ ≤ M := le_max_right _ _
      have hle' := (div_le_iff₀ hc₁).mp hle
      nlinarith only [hle']
    have hPsplit : P ^ α * P ^ (1 - α) = P := by
      rw [← Real.rpow_add hP₀]
      have he : α + (1 - α) = 1 := by ring
      rw [he, Real.rpow_one]
    have htail : D / P ≤ (c₁ * x / P ^ α) / 2 := by
      apply (div_le_iff₀ hP₀).2
      calc
        D ≤ c₁ * M / 2 := hDM
        _ ≤ c₁ * (x * P ^ (1 - α)) / 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMbound hc₁.le) (by norm_num)
        _ = ((c₁ * x / P ^ α) / 2) * (P ^ α * P ^ (1 - α)) := by
          field_simp [hPα₀.ne']
        _ = ((c₁ * x / P ^ α) / 2) * P := by rw [hPsplit]
    have hlow : (c₁ * x / P ^ α) / 2 ≤ L := by
      have hle := (henv k).1
      rw [hqpow] at hle
      change c₁ * x / P ^ α - D / P ≤ L at hle
      linarith only [hle, htail]
    have hratio' : c₁ * x / (2 * Y ^ α) ≤ c₁ * x / P ^ α :=
      div_le_div_of_nonneg_left (mul_nonneg hc₁.le hx.le) hPα₀ hPbound
    have hYα : Y ^ α = M ^ h / x ^ h := by
      dsimp [Y]
      rw [← Real.rpow_mul (div_nonneg hM₀.le hx.le), hmα,
        Real.div_rpow hM₀.le hx.le]
    have hxm_eq : x ^ m = x ^ h * x := by
      rw [← Real.rpow_add_one hx.ne', hhm]
    calc
      B * x ^ m = (c₁ * x / (2 * Y ^ α)) / 2 := by
        dsimp [B]
        rw [hYα, hxm_eq]
        field_simp [(Real.rpow_pos_of_pos hM₀ h).ne', (Real.rpow_pos_of_pos hx h).ne']
        ring
      _ ≤ (c₁ * x / P ^ α) / 2 :=
        div_le_div_of_nonneg_right hratio' (by norm_num)
      _ ≤ L := hlow
  exact ⟨hlower, hupper⟩

/-- The scalar statement required by the corrected local Reifenberg argument.
The two power-bound coefficients precede every sequence. No smallness of the
separate initial comparison constants is assumed. -/
theorem scalar_recurrence_power_bounds_proof
    (C c₁ c₂ ε b : ℝ) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hε : 0 < ε) (hb : 0 < b) (_hb' : b < 1 / 10) (hsmall : C * ε < 1 / 100) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ s : ℕ → ℝ, (∀ i, 0 ≤ s i) → 0 < s 0 → s 0 ≤ 2 →
        (c₁ * s 0 ≤ s 1 ∧ s 1 ≤ c₂ * s 0) →
        (∀ i, 1 ≤ i → (1 + 2 * C * ε)⁻¹ * s i ≤ s (i + 1) ∧
          s (i + 1) ≤ (1 + 2 * C * ε) * s i) →
        (∀ i, 1 ≤ i → |s (i + 1) - s i| ≤
          6 * C * ε * (1 / 2 : ℝ) ^ i * b) →
        ∃ L : ℝ, 0 ≤ L ∧ Tendsto s atTop (𝓝 L) ∧
          B * s 0 ^ (1 / (1 - Real.logb 2 (1 + 2 * C * ε))) ≤ L ∧
          L ≤ A * s 0 ^ (1 / (1 + Real.logb 2 (1 + 2 * C * ε))) := by
  let q : ℝ := 1 + 2 * C * ε
  let α : ℝ := Real.logb 2 q
  let D : ℝ := 6 * C * ε * b
  have hCE : 0 < C * ε := mul_pos hC hε
  have hq₁ : 1 < q := by dsimp [q]; linarith only [hCE]
  have hq₂ : q < 2 := by dsimp [q]; linarith only [hsmall]
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  have hα₀ : 0 < α := Real.logb_pos (by norm_num) hq₁
  have hα₁ : α < 1 := by
    exact (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hq₀).2
      (by simpa only [Real.rpow_one] using hq₂)
  have hqα : (2 : ℝ) ^ α = q := Real.rpow_logb (by norm_num) (by norm_num) hq₀
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨A, B, hA, hB, hbounds⟩ :=
    exists_power_bounds_of_dyadic_envelopes q α c₁ c₂ D hq₁ hq₂ hα₀ hα₁ hqα hc₁ hc₂ hD
  refine ⟨A, B, hA, hB, ?_⟩
  intro s hs hs₀ hs₂ hinitial hmul hadd
  have hadd' : ∀ i, 1 ≤ i → |s (i + 1) - s i| ≤ D * (1 / 2 : ℝ) ^ i := by
    intro i hi
    calc
      _ ≤ 6 * C * ε * (1 / 2 : ℝ) ^ i * b := hadd i hi
      _ = D * (1 / 2 : ℝ) ^ i := by dsimp [D]; ring
  obtain ⟨L, hL, henv⟩ := exists_limit_with_dyadic_envelopes_from_one
    s q D c₁ c₂ hq₀ hinitial hmul hadd'
  have henv' : ∀ k : ℕ, c₁ * s 0 / q ^ k - D / (2 : ℝ) ^ k ≤ L ∧
      L ≤ c₂ * q ^ k * s 0 + D / (2 : ℝ) ^ k := by
    intro k
    constructor
    · calc
        c₁ * s 0 / q ^ k - D / (2 : ℝ) ^ k =
            (q⁻¹) ^ k * (c₁ * s 0) - D * (1 / 2 : ℝ) ^ k := by
          simp only [one_div]
          simp only [inv_pow, div_eq_mul_inv]
          ring
        _ ≤ L := (henv k).1
    · calc
        L ≤ q ^ k * (c₂ * s 0) + D * (1 / 2 : ℝ) ^ k := (henv k).2
        _ = c₂ * q ^ k * s 0 + D / (2 : ℝ) ^ k := by
          simp only [one_div]
          simp only [inv_pow, div_eq_mul_inv]
          ring
  have hbds := hbounds (s 0) L hs₀ hs₂ henv'
  exact ⟨L, ge_of_tendsto' hL hs, hL, hbds.1, hbds.2⟩

end ReifenbergCheegerColding
