module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
namespace ReifenbergCheegerColding

/-- A common positive error cap for the analytic cutoff, composition, domain
separation and corrected radius arguments. All constants are chosen before
any geometry or actual error; this numerical lemma constructs no maps. -/
theorem exists_cocycle_cutoff_error_budget
    (P Dcut δcut : ℝ) (hP : 2 ≤ P) (hδcut : 0 < δcut) :
    ∃ K D δ : ℝ, 1 ≤ K ∧ 40 * Dcut ≤ K ∧ D = 7 * K ∧ 1 ≤ D ∧
      0 < δ ∧ δ ≤ 1 / 6 ∧ δ ≤ 1 / (16 * P) ∧
      40 * δ ≤ δcut ∧ K * δ ≤ 1 ∧
      δ ≤ 1 / (2 * P * (4 + 3 * D)) := by
  let K : ℝ := max 1 (40 * Dcut)
  let D : ℝ := 7 * K
  have hK : 1 ≤ K := le_max_left _ _
  have hD : 1 ≤ D := by dsimp [D]; linarith only [hK]
  have hPpos : 0 < P := by linarith only [hP]
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let δ : ℝ := min (1 / 6)
    (min (1 / (16 * P)) (min (δcut / 40)
      (min (1 / K) (1 / (2 * P * (4 + 3 * D))))))
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hcaps := (le_min_iff.mp (show δ ≤ min (1 / 6)
      (min (1 / (16 * P)) (min (δcut / 40)
        (min (1 / K) (1 / (2 * P * (4 + 3 * D)))))) from le_rfl))
  have hcaps2 := le_min_iff.mp hcaps.2
  have hcaps3 := le_min_iff.mp hcaps2.2
  have hcaps4 := le_min_iff.mp hcaps3.2
  refine ⟨K, D, δ, hK, le_max_right _ _, rfl, hD, hδpos,
    hcaps.1, hcaps2.1, ?_, ?_, hcaps4.2⟩
  · have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 40)).mp hcaps3.1
    simpa only [mul_comm δ 40] using h
  · have h := (le_div_iff₀ hKpos).mp hcaps4.1
    simpa only [mul_comm δ K] using h

end ReifenbergCheegerColding
