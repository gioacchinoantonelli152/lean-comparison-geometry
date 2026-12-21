module

public import IntermediateCurvature.Conditional.Theorem12Reduced
public import IntermediateCurvature.Conditional.Prop44Rescale

/-!
# Conditional Theorem 1.2 from the paper's `r = 1` form of Proposition 4.4

**CONDITIONAL**. Same conclusion as `theorem_1_2_closedBall_of_prop22_inputs`,
with Proposition 4.4 assumed only in the paper's `r = 1` form (`Prop44InputUnit`); the scale-`r`
form is derived by rescaling (`prop44Input_of_unit`). OUTSTANDING premises: `Lemma41Input`,
`Prop44InputUnit`, `HarmonicSplittingInput` (Proposition 2.2).
-/

@[expose] public section

noncomputable section

universe u

namespace IntermediateCurvature.Conditional

/-- CONDITIONAL on Lemma 4.1, Proposition 4.4 at `r = 1` and Proposition 2.2 only. -/
theorem theorem_1_2_closedBall_of_unit_inputs (K : InputConstants)
    (hD : K.D = bgCompareConst) (hCB : K.CB = bishopConst)
    {εP : ℕ → ℕ → ℝ → ℝ} {CP : ℕ → ℝ}
    (hεH : K.εH = εH32 εP bgCompareConst) (hCH : K.CH = CH32 bgCompareConst)
    (h41 : Lemma41Input.{u} K.L K.δs) (h44 : Prop44InputUnit.{u} K.δc K.c K.c₀ K.C)
    (h22 : HarmonicSplittingInput.{u} εP CP) {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    0 < K.nu n m ∧ 0 < K.bigC n m ∧ VolumeGrowthBound.{u} n m (K.nu n m) (K.bigC n m) :=
  theorem_1_2_closedBall_of_prop22_inputs K hD hCB hεH hCH h41 (prop44Input_of_unit h44) h22 hn hm

end IntermediateCurvature.Conditional
