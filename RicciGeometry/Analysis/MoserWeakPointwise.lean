module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Pointwise algebra of the weak Caccioppoli inequality

`mw_pointwise` is the generalisation of `inner_caccioppoli_pointwise` to the truncated outer functions
of `MoserWeakOuter.lean`: with `P = Φ(v)`, `Φ' = p g`, `H' = (2p-1) g²` and `0 ≤ H ≤ ((2p-1)/p) g Φ`,
`‖Φ ∇η + η Φ' V‖² ≤ 10 Φ² |∇η|² + (4p²/(2p-1)) (2 η H ⟪V, ∇η⟫ + η² H' |V|²)`
(`4p²/(2p-1) = β²/(β-1)` for `β = 2p`).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace RicciGeometry

/-- The pointwise algebra of the truncated Caccioppoli inequality. -/
theorem mw_pointwise {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V)
    {e P g H p : ℝ} (hp : 1 ≤ p) (he : 0 ≤ e) (hP : 0 ≤ P) (hg : 0 ≤ g) (hH0 : 0 ≤ H)
    (hH : H ≤ ((2 * p - 1) / p) * g * P) :
    ‖P • u + (e * (p * g)) • v‖ ^ 2 ≤ 10 * (P ^ 2 * ‖u‖ ^ 2) +
      (4 * p ^ 2 / (2 * p - 1)) * (2 * e * H * ⟪v, u⟫ + e ^ 2 * ((2 * p - 1) * g ^ 2) * ‖v‖ ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hm : 0 < 2 * p - 1 := by linarith
  set X := e * g * ‖v‖ with hX
  set Y := P * ‖u‖ with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hc : |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have hc' : |⟪v, u⟫| ≤ ‖u‖ * ‖v‖ := by rw [real_inner_comm]; exact hc
  -- left side
  have hL : ‖P • u + (e * (p * g)) • v‖ ^ 2 ≤ Y ^ 2 + 2 * p * X * Y + p ^ 2 * X ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP, abs_of_nonneg (by positivity :
        0 ≤ e * (p * g))]
    have h1 : P * (e * (p * g)) * ⟪u, v⟫ ≤ P * (e * (p * g)) * (‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) (by positivity)
    have e1 : (P * ‖u‖) ^ 2 = Y ^ 2 := by rw [hY]
    have e2 : (e * (p * g) * ‖v‖) ^ 2 = p ^ 2 * X ^ 2 := by rw [hX]; ring
    have e3 : P * (e * (p * g)) * (‖u‖ * ‖v‖) = p * X * Y := by rw [hX, hY]; ring
    nlinarith
  -- right side
  have hcross : -(2 * (((2 * p - 1) / p)) * X * Y) ≤ 2 * e * H * ⟪v, u⟫ := by
    have h1 : -(‖u‖ * ‖v‖) ≤ ⟪v, u⟫ := by linarith [neg_abs_le ⟪v, u⟫]
    have h2 : 2 * e * H * (-(‖u‖ * ‖v‖)) ≤ 2 * e * H * ⟪v, u⟫ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : H * (e * (‖u‖ * ‖v‖)) ≤ ((2 * p - 1) / p) * g * P * (e * (‖u‖ * ‖v‖)) :=
      mul_le_mul_of_nonneg_right hH (by positivity)
    have e4 : ((2 * p - 1) / p) * g * P * (e * (‖u‖ * ‖v‖)) = ((2 * p - 1) / p) * X * Y := by
      rw [hX, hY]; ring
    nlinarith
  have hR : 10 * Y ^ 2 - 8 * p * X * Y + 4 * p ^ 2 * X ^ 2 ≤ 10 * (P ^ 2 * ‖u‖ ^ 2) +
      (4 * p ^ 2 / (2 * p - 1)) * (2 * e * H * ⟪v, u⟫ + e ^ 2 * ((2 * p - 1) * g ^ 2) * ‖v‖ ^ 2) := by
    have e5 : e ^ 2 * ((2 * p - 1) * g ^ 2) * ‖v‖ ^ 2 = (2 * p - 1) * X ^ 2 := by rw [hX]; ring
    have e6 : P ^ 2 * ‖u‖ ^ 2 = Y ^ 2 := by rw [hY]; ring
    rw [e5, e6]
    have hq : 0 ≤ 4 * p ^ 2 / (2 * p - 1) := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add_right hcross ((2 * p - 1) * X ^ 2)) hq
    have hm' := hm.ne'
    have hp' := hp0.ne'
    have hm2 : (-1 + p * 2) ≠ 0 := by intro h; linarith
    have hm3 : (p * 2 - 1) ≠ 0 := by intro h; linarith
    have e7 : (4 * p ^ 2 / (2 * p - 1)) * ((2 * p - 1) * X ^ 2 + -(2 * (((2 * p - 1) / p)) * X * Y))
        = -8 * p * X * Y + 4 * p ^ 2 * X ^ 2 := by field_simp; ring
    nlinarith
  nlinarith [sq_nonneg (9 * Y - 5 * p * X), sq_nonneg (p * X)]

end RicciGeometry
