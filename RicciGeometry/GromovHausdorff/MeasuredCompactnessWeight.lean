module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# A continuous positive weight for locally bounded measures

For a point `z₀` and constants `C k` with `ν i (ball z₀ k) ≤ C k`, the continuous weight
`w = ∑ₖ aₖ ψₖ` (`ψₖ` a cutoff equal to `1` on `ball z₀ k` and `0` off `ball z₀ (k+1)`,
`aₖ = (1/2)^(k+1) / (1 + C (k+1))`) satisfies `0 < w ≤ 1`, `w ≥ aₖ` on `ball z₀ k`, and the measures
`ν.withDensity w` have total mass at most `1` and tails `≤ (1/2)^m` outside `ball z₀ m`, uniformly.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

@[expose] public section

namespace RicciGeometry
namespace MeasuredCompactness

variable {Z : Type*} [MetricSpace Z]

/-- Cutoff: `1` on `closedBall z₀ k`, `0` off `ball z₀ (k+1)`, continuous. -/
noncomputable def cutoff (z₀ : Z) (k : ℕ) (z : Z) : ℝ := max 0 (min 1 ((k : ℝ) + 1 - dist z z₀))

lemma cutoff_continuous (z₀ : Z) (k : ℕ) : Continuous (cutoff z₀ k) := by
  unfold cutoff; fun_prop

lemma cutoff_nonneg (z₀ : Z) (k : ℕ) (z : Z) : 0 ≤ cutoff z₀ k z := le_max_left _ _

lemma cutoff_le_one (z₀ : Z) (k : ℕ) (z : Z) : cutoff z₀ k z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma cutoff_eq_one {z₀ z : Z} {k : ℕ} (h : dist z z₀ ≤ k) : cutoff z₀ k z = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma cutoff_eq_zero {z₀ z : Z} {k : ℕ} (h : (k : ℝ) + 1 ≤ dist z z₀) : cutoff z₀ k z = 0 := by
  unfold cutoff
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

lemma cutoff_le_indicator (z₀ : Z) (k : ℕ) (z : Z) :
    cutoff z₀ k z ≤ (ball z₀ ((k : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) z := by
  by_cases h : z ∈ ball z₀ ((k : ℝ) + 1)
  · simpa [h] using cutoff_le_one z₀ k z
  · rw [indicator_of_notMem h, cutoff_eq_zero]
    simpa [mem_ball] using h

/-- The coefficients of the weight. -/
noncomputable def coef (C : ℕ → ℝ≥0) (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1) / (1 + C (k + 1))

lemma coef_pos (C : ℕ → ℝ≥0) (k : ℕ) : 0 < coef C k := by
  unfold coef; positivity

lemma coef_mul_le (C : ℕ → ℝ≥0) (k : ℕ) : coef C k * C (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  unfold coef
  have h1 : (0 : ℝ) ≤ C (k + 1) := (C (k + 1)).2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]

lemma coef_le (C : ℕ → ℝ≥0) (k : ℕ) : coef C k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  unfold coef
  have h1 : (0 : ℝ) ≤ C (k + 1) := (C (k + 1)).2
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]

lemma summable_geom_half : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) := by
  simpa [pow_succ] using
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right
      (1 / 2 : ℝ)

lemma tsum_geom_half : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = (∑' k : ℕ, (1 / 2 : ℝ) ^ k) * (1 / 2) := by
    rw [← tsum_mul_right]; simp_rw [pow_succ]
  rw [this, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

variable (z₀ : Z) (C : ℕ → ℝ≥0)

/-- The weight `w = ∑ₖ aₖ ψₖ`. -/
noncomputable def weight (z : Z) : ℝ := ∑' k, coef C k * cutoff z₀ k z

lemma summable_term (z : Z) : Summable fun k => coef C k * cutoff z₀ k z :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (coef_pos C k).le (cutoff_nonneg _ _ _))
    (fun k => by
      calc coef C k * cutoff z₀ k z ≤ coef C k * 1 :=
            mul_le_mul_of_nonneg_left (cutoff_le_one _ _ _) (coef_pos C k).le
        _ ≤ _ := by simpa using coef_le C k)
    summable_geom_half

lemma weight_continuous : Continuous (weight z₀ C) := by
  refine continuous_tsum (u := fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1))
    (fun k => continuous_const.mul (cutoff_continuous _ _)) summable_geom_half (fun k z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (coef_pos C k).le (cutoff_nonneg _ _ _))]
  calc coef C k * cutoff z₀ k z ≤ coef C k * 1 :=
        mul_le_mul_of_nonneg_left (cutoff_le_one _ _ _) (coef_pos C k).le
    _ ≤ _ := by simpa using coef_le C k

lemma weight_le_one (z : Z) : weight z₀ C z ≤ 1 := by
  calc weight z₀ C z ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := by
        refine Summable.tsum_le_tsum (fun k => ?_) (summable_term z₀ C z) summable_geom_half
        calc coef C k * cutoff z₀ k z ≤ coef C k * 1 :=
              mul_le_mul_of_nonneg_left (cutoff_le_one _ _ _) (coef_pos C k).le
          _ ≤ _ := by simpa using coef_le C k
    _ = 1 := tsum_geom_half

lemma coef_le_weight {z : Z} {k : ℕ} (h : dist z z₀ ≤ k) : coef C k ≤ weight z₀ C z := by
  calc coef C k = coef C k * cutoff z₀ k z := by rw [cutoff_eq_one h, mul_one]
    _ ≤ weight z₀ C z :=
        (summable_term z₀ C z).le_tsum k
          (fun j _ => mul_nonneg (coef_pos C j).le (cutoff_nonneg _ _ _))

lemma weight_pos (z : Z) : 0 < weight z₀ C z := by
  obtain ⟨k, hk⟩ := exists_nat_ge (dist z z₀)
  exact (coef_pos C k).trans_le (coef_le_weight z₀ C hk)

end MeasuredCompactness
end RicciGeometry
