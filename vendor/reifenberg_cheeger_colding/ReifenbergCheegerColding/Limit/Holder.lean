module

public import ReifenbergCheegerColding.Limit.MetricErrors
public import ReifenbergCheegerColding.Frozen.ScalarPowerBounds
public import ReifenbergCheegerColding.Metric.BiHolder
import Mathlib.Tactic.Linarith

public section
open Filter
open scoped Topology
namespace ReifenbergCheegerColding

/-- A supplied sequence of metric approximations with the local quantitative
bounds has an injective bi-Hölder limit. This does not construct the sequence. -/
theorem exists_biHolder_limit_of_metric_approximations
    {X Z : Type*} [MetricSpace X] [MetricSpace Z] [CompleteSpace Z]
    (C c₁ c₂ ε b : ℝ) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hε : 0 < ε) (hb : 0 < b) (hb' : b < 1 / 10) (hsmall : C * ε < 1 / 100)
    (hdiam : ∀ x y : X, dist x y ≤ 2)
    (f : ℕ → X → Z) (ρ : ℕ → X → X → ℝ)
    (hρ : ∀ i x y, 0 ≤ ρ i x y)
    (hρ₀ : ∀ x y, ρ 0 x y = dist x y)
    (hinitial : ∀ x y, c₁ * dist x y ≤ ρ 1 x y ∧ ρ 1 x y ≤ c₂ * dist x y)
    (hmul : ∀ i, 1 ≤ i → ∀ x y,
      (1 + 2 * C * ε)⁻¹ * ρ i x y ≤ ρ (i + 1) x y ∧
      ρ (i + 1) x y ≤ (1 + 2 * C * ε) * ρ i x y)
    (herr : ∀ i, 1 ≤ i → ∀ x y,
      |ρ i x y - dist (f i x) (f i y)| ≤ (C * ε * b) * (1 / 2 : ℝ) ^ i)
    (hzero : ∀ x, dist (f 1 x) (f 0 x) ≤ b / 100)
    (hmove : ∀ i, 1 ≤ i → ∀ x,
      dist (f (i + 1) x) (f i x) ≤ 2 * (C * ε * b) * (1 / 2 : ℝ) ^ i) :
    ∃ (F : X → Z) (β H K : ℝ),
      β = 1 - Real.logb 2 (1 + 2 * C * ε) ∧
      0 < β ∧ β < 1 ∧ 0 < H ∧ 0 < K ∧
      (∀ x, Tendsto (fun i => f i x) atTop (𝓝 (F x))) ∧
      (∀ i, 1 ≤ i → ∀ x,
        dist (F x) (f i x) ≤ 4 * (C * ε * b) * (1 / 2 : ℝ) ^ i) ∧
      (∀ x, dist (F x) (f 0 x) ≤ 2 * (C * ε * b) + b / 100) ∧
      Function.Injective F ∧
      (∀ x y, dist (F x) (F y) ≤ H * dist x y ^ β) ∧
      (∀ x y, dist x y ≤ K * dist (F x) (F y) ^ β) := by
  have hE : 0 ≤ C * ε * b := (mul_pos (mul_pos hC hε) hb).le
  obtain ⟨F, ⟨hF, htail, hinit⟩, _⟩ := existsUnique_limit_of_dyadic_increment_from_one
    f (2 * (C * ε * b)) (b / 100) hzero hmove
  have hρlim := tendsto_scalar_of_metric_errors f ρ F hF (C * ε * b) herr
  have hinc := dyadic_increment_of_metric_errors f ρ (C * ε * b) hE herr hmove
  obtain ⟨A, B, hA, hB, hscalar⟩ :=
    exists_holder_power_bounds_of_scalar_recurrence C c₁ c₂ ε b hC hc₁ hc₂ hε hb hb' hsmall
  let α := Real.logb 2 (1 + 2 * C * ε)
  have hCE : 0 < C * ε := mul_pos hC hε
  have hα₀ : 0 < α := Real.logb_pos (by norm_num) (by linarith only [hCE])
  have hα₁ : α < 1 := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2)
      (show 0 < 1 + 2 * C * ε by linarith only [hCE])).2
    rw [Real.rpow_one]
    linarith only [hsmall]
  have hβ : 0 < 1 - α := sub_pos.mpr hα₁
  have hp : 0 < 1 / (1 + α) := by positivity
  have hpair : ∀ x y : X, x ≠ y →
      B * dist x y ^ (1 / (1 - α)) ≤ dist (F x) (F y) ∧
      dist (F x) (F y) ≤ A * dist x y ^ (1 / (1 + α)) := by
    intro x y hne
    obtain ⟨L, _, hL, hlo, hhi⟩ := hscalar (fun i => ρ i x y)
      (fun i => hρ i x y) (by rw [hρ₀]; exact dist_pos.mpr hne)
      (by rw [hρ₀]; exact hdiam x y)
      (by simpa only [hρ₀] using hinitial x y) (fun i hi => hmul i hi x y)
      (fun i hi => by
        have hh := hinc i hi x y
        convert hh using 1; ring)
    have heq : L = dist (F x) (F y) := tendsto_nhds_unique hL (hρlim x y)
    simpa only [hρ₀, heq] using And.intro hlo hhi
  have hf : ∀ x y, dist (F x) (F y) ≤ A * dist x y ^ (1 / (1 + α)) := by
    intro x y
    by_cases hxy : x = y
    · subst y
      rw [dist_self, dist_self, Real.zero_rpow hp.ne', mul_zero]
    · exact (hpair x y hxy).2
  let K₀ := 1 / B ^ (1 - α)
  have hK₀ : 0 < K₀ := one_div_pos.mpr (Real.rpow_pos_of_pos hB _)
  have hg : ∀ x y, dist x y ≤ K₀ * dist (F x) (F y) ^ (1 - α) := by
    intro x y
    by_cases hxy : x = y
    · subst y
      rw [dist_self, dist_self, Real.zero_rpow hβ.ne', mul_zero]
    · have hh := Real.rpow_le_rpow
        (mul_nonneg hB.le (Real.rpow_nonneg dist_nonneg _)) (hpair x y hxy).1 hβ.le
      rw [Real.mul_rpow hB.le (Real.rpow_nonneg dist_nonneg _),
        ← Real.rpow_mul dist_nonneg, one_div_mul_cancel hβ.ne', Real.rpow_one] at hh
      change dist x y ≤ (1 / B ^ (1 - α)) * dist (F x) (F y) ^ (1 - α)
      rw [one_div, ← div_eq_inv_mul]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hB _)).mpr (by simpa only [mul_comm] using hh)
  have hβp : 1 - α ≤ 1 / (1 + α) := by
    apply (le_div_iff₀ (show 0 < 1 + α by linarith only [hα₀])).mpr
    nlinarith only [sq_nonneg α]
  let H := A * (2 : ℝ) ^ (1 / (1 + α) - (1 - α))
  have hH : 0 < H := mul_pos hA (Real.rpow_pos_of_pos (by norm_num) _)
  have hf' : ∀ x y, dist (F x) (F y) ≤ H * dist x y ^ (1 - α) := by
    intro x y
    calc
      dist (F x) (F y) ≤ A * dist x y ^ (1 / (1 + α)) := hf x y
      _ ≤ A * ((2 : ℝ) ^ (1 / (1 + α) - (1 - α)) * dist x y ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left
          (rpow_le_bound_mul_rpow dist_nonneg (hdiam x y) hβ.le hβp) hA.le
      _ = H * dist x y ^ (1 - α) := (mul_assoc _ _ _).symm
  refine ⟨F, 1 - α, H, K₀, rfl, hβ, ?_, hH, hK₀, hF, ?_, hinit, ?_, hf', hg⟩
  · linarith only [hα₀]
  · intro i hi x
    convert htail i hi x using 1; ring
  · intro x y hxy
    have hh := hg x y
    rw [hxy, dist_self, Real.zero_rpow hβ.ne', mul_zero] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)

end ReifenbergCheegerColding
