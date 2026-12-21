module

public import IntermediateCurvature.Conditional.Theorem12Unit
public import IntermediateCurvature.Conditional.BGDischarge
public import IntermediateCurvature.Splitting.Prop22
public import IntermediateCurvature.Splitting.Lemma41

/-!
# Conditional Theorem 1.2: only Proposition 4.4 (at `r = 1`) outstanding

**CONDITIONAL**. `theorem_1_2_closedBall_of_unit_inputs` with the proved
inputs substituted:
* Lemma 4.1: `lemma41Input` (constants `L41`, `δs41`);
* Proposition 2.2: `harmonicSplittingInput` (constants `εP22`, `CP22`), hence Corollary 3.2 with
  `εH32 εP22 bgCompareConst`, `CH32 bgCompareConst`;
* Bishop–Gromov: `bgCompareConst`, `bishopConst`.

OUTSTANDING premise: `Prop44InputUnit` only. All constants are universe-free.
-/

@[expose] public section

noncomputable section

universe u

namespace IntermediateCurvature.Conditional

/-- The input constants with the proved inputs filled in, and the constants `δc c c₀ C` of
Proposition 4.4 left as parameters. -/
def finalConstants (δc : ℕ → ℕ → ℝ → ℝ → ℝ) (c c₀ : ℕ → ℝ) (C : ℕ → ℕ → ℝ) :
    InputConstants where
  L := L41
  δs := δs41
  δc := δc
  c := c
  c₀ := c₀
  C := C
  εH := εH32 εP22 bgCompareConst
  CH := CH32 bgCompareConst
  D := bgCompareConst
  CB := bishopConst

/-- CONDITIONAL on Proposition 4.4 at `r = 1` only: Theorem 1.2 (closed balls) with the
universe-free constants of `finalConstants`. -/
theorem theorem_1_2_closedBall_of_prop44 {δc : ℕ → ℕ → ℝ → ℝ → ℝ} {c c₀ : ℕ → ℝ}
    {C : ℕ → ℕ → ℝ} (h44 : Prop44InputUnit.{u} δc c c₀ C) {n m : ℕ} (hn : 2 ≤ n)
    (hm : m ≤ n - 2) :
    0 < (finalConstants δc c c₀ C).nu n m ∧ 0 < (finalConstants δc c c₀ C).bigC n m ∧
      VolumeGrowthBound.{u} n m ((finalConstants δc c c₀ C).nu n m)
        ((finalConstants δc c c₀ C).bigC n m) :=
  theorem_1_2_closedBall_of_unit_inputs (finalConstants δc c c₀ C) rfl rfl rfl rfl
    lemma41Input h44 harmonicSplittingInput hn hm

end IntermediateCurvature.Conditional
