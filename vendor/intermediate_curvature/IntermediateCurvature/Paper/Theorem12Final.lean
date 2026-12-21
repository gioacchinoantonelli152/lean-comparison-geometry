module

public import IntermediateCurvature.Conditional.Theorem12Prop44
public import IntermediateCurvature.Paper.Prop44

/-!
# Theorem 1.2 — unconditional assembly

All inputs of `theorem_1_2_closedBall_of_unit_inputs` are now proved:
* Lemma 4.1: `lemma41Input` (`L41`, `δs41`);
* Proposition 4.4 at `r = 1`: `prop44InputUnit` (`δc44`, `c44`, `c₀44`, `C44`);
* Proposition 2.2: `harmonicSplittingInput` (`εP22`, `CP22`);
* Bishop–Gromov: `bgCompareInput`, `bishopInput`.

The constants `thm12Nu n m`, `thm12C n m` are defined without reference to any universe and
depend only on `n, m`; the same constants serve in every universe.
-/

@[expose] public section

noncomputable section

open MeasureTheory

universe u v w

namespace IntermediateCurvature

/-- The fully instantiated input constants. -/
def thm12Constants : Conditional.InputConstants :=
  Conditional.finalConstants δc44 c44 c₀44 C44

/-- `ν(n,m)` of Theorem 1.2. -/
def thm12Nu (n m : ℕ) : ℝ := thm12Constants.nu n m

/-- `C(n,m)` of Theorem 1.2. -/
def thm12C (n m : ℕ) : ℝ := thm12Constants.bigC n m

/-- **Theorem 1.2** (closed balls), with the explicit universe-free constants. -/
theorem theorem_1_2_closedBall_explicit {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    0 < thm12Nu n m ∧ 0 < thm12C n m ∧ VolumeGrowthBound.{u} n m (thm12Nu n m) (thm12C n m) :=
  Conditional.theorem_1_2_closedBall_of_prop44 prop44InputUnit hn hm

/-- **Theorem 1.2** (closed balls), existential form. -/
theorem theorem_1_2_closedBall_final : ∀ n m : ℕ, 2 ≤ n → m ≤ n - 2 →
    ∃ ν C : ℝ, 0 < ν ∧ 0 < C ∧ VolumeGrowthBound.{u} n m ν C := fun _ _ hn hm =>
  ⟨_, _, theorem_1_2_closedBall_explicit hn hm⟩

/-- **Theorem 1.2**, the same constants in two arbitrary universes. -/
theorem theorem_1_2_uniform_final : ∀ n m : ℕ, 2 ≤ n → m ≤ n - 2 →
    ∃ ν C : ℝ, 0 < ν ∧ 0 < C ∧ VolumeGrowthBound.{v} n m ν C ∧ VolumeGrowthBound.{w} n m ν C :=
  fun _ _ hn hm =>
    ⟨thm12Nu _ _, thm12C _ _, (theorem_1_2_closedBall_explicit.{v} hn hm).1,
      (theorem_1_2_closedBall_explicit.{v} hn hm).2.1,
      (theorem_1_2_closedBall_explicit.{v} hn hm).2.2,
      (theorem_1_2_closedBall_explicit.{w} hn hm).2.2⟩

end IntermediateCurvature
