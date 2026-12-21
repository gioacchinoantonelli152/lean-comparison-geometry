module

public import RicciGeometry.Analysis.Poincare

/-!
# Antitonicity of the Poincaré constant

`poincareConst n a ≤ poincareConst n b` for `b ≤ a ≤ 0`; so sub-balls of radius `≤ R` may use the
constant at `a = kR²`.
-/

@[expose] public section

namespace RicciGeometry

open IntermediateCurvature

theorem poincareConst_antitoneOn (n : ℕ) {a b : ℝ} (hab : b ≤ a) (ha : a ≤ 0) :
    poincareConst n a ≤ poincareConst n b := by
  have hc : Real.cosh √(-4 * a) ≤ Real.cosh √(-4 * b) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs : segConst (n - 1) a ≤ segConst (n - 1) b := by
    unfold segConst
    gcongr
  unfold poincareConst
  have h0 := Real.cosh_pos √(-4 * a)
  have h1 : 0 < segConst (n - 1) a := segConst_pos _ _
  have h2 : 0 < segConst (n - 1) b := h1.trans_le hs
  gcongr

end RicciGeometry
