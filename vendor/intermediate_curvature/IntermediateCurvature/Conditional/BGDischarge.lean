module

public import IntermediateCurvature.Conditional.Inputs
public import IntermediateCurvature.Geometry.BishopGromov2

/-!
# Discharge of the Bishop–Gromov inputs (BG5)

The conditional inputs `BishopInput` and `BGCompareInput` of `Conditional/Inputs.lean` are proved
here **unconditionally**, in every universe, for explicit universe-free constants depending only
on `n` (and `Λ`):

* `bishopConst n = volModelConst n = cosh(1)^{n-1} · |S^{n-1}| / n`;
* `bgCompareConst n Λ = 2ⁿ · cosh(√(4Λ))^{n-1}`.

Proofs: `Ric ≥ -δ²` (resp. `-κ`) is `Ric ≥ (n-1) κ'` with `κ' = -δ²/(n-1)` (resp. `-κ/(n-1)`)
`≤ 0`; then the absolute Bishop bound `measure_closedEBall_le_volModel` with
`volModel_le_const_mul_pow` (`κ' r² ≥ -δ² r² ≥ -1`), resp. the comparable-radii form
`measure_closedEBall_le_mul_measure_eball` with `volModel_div_le` at radius `2ρ₂`
(`-κ' (2ρ₂)² ≤ 4κρ₂² ≤ 4Λ`).
-/

@[expose] public section

open Set Metric Bundle Manifold MeasureTheory
open scoped ENNReal Manifold ContDiff

noncomputable section

universe u

namespace IntermediateCurvature.Conditional

/-- The constant `C_B(n)` of the absolute Bishop input. -/
def bishopConst (n : ℕ) : ℝ := volModelConst n

/-- The constant `D(n, Λ) = 2ⁿ cosh(√(4Λ))^{n-1}` of the comparable-radii input. -/
def bgCompareConst (n : ℕ) (Λ : ℝ) : ℝ := 2 ^ n * Real.cosh √(4 * Λ) ^ (n - 1)

lemma bishopConst_pos {n : ℕ} (hn : 0 < n) : 0 < bishopConst n := by
  unfold bishopConst volModelConst
  have := sphereArea_pos hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.cosh_pos (1 : ℝ)
  positivity

lemma bgCompareConst_pos (n : ℕ) (Λ : ℝ) : 0 < bgCompareConst n Λ := by
  unfold bgCompareConst
  have := Real.cosh_pos √(4 * Λ)
  positivity

/-- **`BishopInput` holds** (absolute Bishop bound on closed balls), in every universe. -/
theorem bishopInput : BishopInput.{u} bishopConst := by
  intro n hn
  refine ⟨bishopConst_pos (by omega), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hμ δ hδ hRic x r hr hδr
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set κ : ℝ := -δ ^ 2 / m with hκ
  have hκ0 : κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg δ)) hm'.le
  have hRic' : RicciGE (m + 1) M (m * κ) := by
    have : (m : ℝ) * κ = -δ ^ 2 := by rw [hκ]; field_simp
    rwa [this]
  have h1 := measure_closedEBall_le_volModel hm hκ0 hRic' hμ x hr.le
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  refine volModel_le_const_mul_pow (Nat.add_one_pos m) hr.le ?_
  have hδr2 : (δ * r) ^ 2 ≤ 1 := by
    have := mul_nonneg hδ hr.le
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hm']
  nlinarith

/-- **`BGCompareInput` holds** (Bishop–Gromov at comparable radii), in every universe. -/
theorem bgCompareInput : BGCompareInput.{u} bgCompareConst := by
  intro n hn Λ hΛ
  refine ⟨bgCompareConst_pos n Λ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hμ κ hκ hRic x ρ₁ ρ₂ h₁ h₁₂ hΛκ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h₂ : 0 < ρ₂ := h₁.trans_le h₁₂
  set κ' : ℝ := -κ / m with hκ'
  have hκ'0 : κ' ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ) hm'.le
  have hRic' : RicciGE (m + 1) M (m * κ') := by
    have : (m : ℝ) * κ' = -κ := by rw [hκ']; field_simp
    rwa [this]
  have h1 := measure_closedEBall_le_mul_measure_eball hm hκ'0 hRic' hμ x h₁ h₁₂
  refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hL : -κ' * (2 * ρ₂) ^ 2 ≤ 4 * Λ := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : -κ' * (2 * ρ₂) ^ 2 = 4 * (κ * ρ₂ ^ 2) / m := by rw [hκ']; ring
    rw [this, div_le_iff₀ hm']
    have := mul_nonneg hκ (sq_nonneg ρ₂)
    nlinarith
  have h2 := volModel_div_le (Nat.add_one_pos m) hκ'0 h₁ (by linarith) hL
  calc volModel (m + 1) κ' (2 * ρ₂) / volModel (m + 1) κ' ρ₁
      ≤ Real.cosh √(4 * Λ) ^ (m + 1 - 1) * (2 * ρ₂ / ρ₁) ^ (m + 1) := h2
    _ = bgCompareConst (m + 1) Λ * (ρ₂ / ρ₁) ^ (m + 1) := by
        rw [bgCompareConst, mul_div_assoc, mul_pow]; ring

end IntermediateCurvature.Conditional
