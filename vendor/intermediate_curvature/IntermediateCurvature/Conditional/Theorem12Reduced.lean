module

public import IntermediateCurvature.Conditional.Theorem12
public import IntermediateCurvature.Conditional.BGDischarge
public import IntermediateCurvature.Analysis.Cor32

/-!
# Conditional Theorem 1.2 with the Bishop–Gromov inputs discharged

**CONDITIONAL**. Same conclusion as `theorem_1_2_closedBall_of_inputs`, for
constants `K` whose Bishop–Gromov constants are the explicit `bgCompareConst` and `bishopConst`
(`Conditional/BGDischarge.lean`). The two Bishop–Gromov premises are proved; the remaining
OUTSTANDING premises are `Lemma41Input`, `Prop44Input`, `Cor32Input`; the latter is further
reduced to Proposition 2.2 (`HarmonicSplittingInput`) in `theorem_1_2_closedBall_of_prop22_inputs`.
-/

@[expose] public section

noncomputable section

universe u

namespace IntermediateCurvature.Conditional

/-- CONDITIONAL on Lemma 4.1, Proposition 4.4 and Corollary 3.2 only. -/
theorem theorem_1_2_closedBall_of_three_inputs (K : InputConstants)
    (hD : K.D = bgCompareConst) (hCB : K.CB = bishopConst)
    (h41 : Lemma41Input.{u} K.L K.δs) (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C)
    (h32 : Cor32Input.{u} K.εH K.CH) {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    0 < K.nu n m ∧ 0 < K.bigC n m ∧ VolumeGrowthBound.{u} n m (K.nu n m) (K.bigC n m) :=
  theorem_1_2_closedBall_of_inputs K
    ⟨h41, h44, h32, hD ▸ bgCompareInput, hCB ▸ bishopInput⟩ hn hm

/-- CONDITIONAL on Lemma 4.1, Proposition 4.4 and Proposition 2.2 (`HarmonicSplittingInput`) only:
Corollary 3.2 is derived from Prop 2.2 + Prop 3.1 + BG5 (`cor32Input_of_harmonicSplittingInput`). -/
theorem theorem_1_2_closedBall_of_prop22_inputs (K : InputConstants)
    (hD : K.D = bgCompareConst) (hCB : K.CB = bishopConst)
    {εP : ℕ → ℕ → ℝ → ℝ} {CP : ℕ → ℝ}
    (hεH : K.εH = εH32 εP bgCompareConst) (hCH : K.CH = CH32 bgCompareConst)
    (h41 : Lemma41Input.{u} K.L K.δs) (h44 : Prop44Input.{u} K.δc K.c K.c₀ K.C)
    (h22 : HarmonicSplittingInput.{u} εP CP) {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    0 < K.nu n m ∧ 0 < K.bigC n m ∧ VolumeGrowthBound.{u} n m (K.nu n m) (K.bigC n m) :=
  theorem_1_2_closedBall_of_three_inputs K hD hCB h41 h44
    (hεH ▸ hCH ▸ cor32Input_of_harmonicSplittingInput h22) hn hm

end IntermediateCurvature.Conditional
