--
module

public import ReifenbergCheegerColding.Limit.ScalarBalance

@[expose] public section
open Filter
open scoped Topology
namespace ReifenbergCheegerColding

theorem exists_holder_power_bounds_of_scalar_recurrence :
    ∀ (C c₁ c₂ ε b : ℝ) (_hC : 0 < C) (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (_hε : 0 < ε) (_hb : 0 < b) (_hb' : b < 1 / 10) (_hsmall : C * ε < 1 / 100),
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ s : ℕ → ℝ, (∀ i, 0 ≤ s i) → 0 < s 0 → s 0 ≤ 2 →
        (c₁ * s 0 ≤ s 1 ∧ s 1 ≤ c₂ * s 0) →
        (∀ i, 1 ≤ i → (1 + 2 * C * ε)⁻¹ * s i ≤ s (i + 1) ∧
          s (i + 1) ≤ (1 + 2 * C * ε) * s i) →
        (∀ i, 1 ≤ i → |s (i + 1) - s i| ≤
          6 * C * ε * (1 / 2 : ℝ) ^ i * b) →
        ∃ L : ℝ, 0 ≤ L ∧ Tendsto s atTop (𝓝 L) ∧
          B * s 0 ^ (1 / (1 - Real.logb 2 (1 + 2 * C * ε))) ≤ L ∧
          L ≤ A * s 0 ^ (1 / (1 + Real.logb 2 (1 + 2 * C * ε))) :=
--
by exact ReifenbergCheegerColding.scalar_recurrence_power_bounds_proof
--
--
end ReifenbergCheegerColding
--
