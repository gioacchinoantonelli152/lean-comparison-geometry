module

public import RicciGeometry.GromovHausdorff.MeasuredCompactnessWeight

/-!
# Mass and tail bounds for the weighted measures

With `w = weight z₀ C` and `hC : ∀ k, ν (ball z₀ k) ≤ C k`, the measure `ν.withDensity (ofReal ∘ w)`
has mass `≤ 1` and mass `≤ (1/2)^m` outside `ball z₀ m`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

@[expose] public section

namespace RicciGeometry
namespace MeasuredCompactness

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] (z₀ : Z) (C : ℕ → ℝ≥0)

lemma tsum_ite_geom (m : ℕ) :
    ∑' k : ℕ, (if m ≤ k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) else 0)
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
  have hs := Summable.sum_add_tsum_nat_add' (f := fun k : ℕ =>
    (if m ≤ k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) else 0)) (k := m)
    CompleteLattice.summable
  rw [← hs]
  have h0 : ∑ i ∈ Finset.range m,
      (if m ≤ i then ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by simpa using hi)]
  rw [h0, zero_add]
  have h1 : ∀ j : ℕ, (if m ≤ j + m then ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + m + 1)) else 0)
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (j + 1)) := by
    intro j
    rw [if_pos (by omega)]
    congr 1
    rw [← pow_add]; congr 1; omega
  simp_rw [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    (summable_geom_half.mul_left _), tsum_mul_left, tsum_geom_half, mul_one]

lemma setLIntegral_term_le (ν : Measure Z) (hC : ∀ k : ℕ, ν (ball z₀ (k : ℝ)) ≤ C k) (m k : ℕ) :
    ∫⁻ z in (ball z₀ (m : ℝ))ᶜ, ENNReal.ofReal (coef C k * cutoff z₀ k z) ∂ν
      ≤ if m ≤ k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) else 0 := by
  split_ifs with h
  · calc ∫⁻ z in (ball z₀ (m : ℝ))ᶜ, ENNReal.ofReal (coef C k * cutoff z₀ k z) ∂ν
        ≤ ∫⁻ z, ENNReal.ofReal (coef C k * cutoff z₀ k z) ∂ν := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ z, (ball z₀ ((k : ℝ) + 1)).indicator (fun _ => ENNReal.ofReal (coef C k)) z ∂ν := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ ball z₀ ((k : ℝ) + 1)
          · rw [indicator_of_mem hz]
            exact ENNReal.ofReal_le_ofReal
              (by simpa using mul_le_mul_of_nonneg_left (cutoff_le_one z₀ k z) (coef_pos C k).le)
          · rw [indicator_of_notMem hz, cutoff_eq_zero]
            · simp
            · simpa [mem_ball] using hz
      _ = ENNReal.ofReal (coef C k) * ν (ball z₀ ((k : ℝ) + 1)) := by
          rw [lintegral_indicator_const measurableSet_ball]
      _ ≤ ENNReal.ofReal (coef C k) * (C (k + 1) : ℝ≥0∞) := by
          gcongr
          simpa using hC (k + 1)
      _ = ENNReal.ofReal (coef C k * C (k + 1)) := by
          rw [ENNReal.ofReal_mul (coef_pos C k).le, ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (coef_mul_le C k)
  · refine le_of_eq_of_le (b := ∫⁻ z in (ball z₀ (m : ℝ))ᶜ, (0 : ℝ≥0∞) ∂ν) ?_ (by simp)
    refine setLIntegral_congr_fun measurableSet_ball.compl fun z hz => ?_
    have hz' : (m : ℝ) ≤ dist z z₀ := by simpa [mem_ball] using hz
    have : (k : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : k + 1 ≤ m)
    rw [cutoff_eq_zero (by linarith)]; simp

/-- Tail bound for the weighted measure. -/
lemma setLIntegral_weight_tail_le (ν : Measure Z) (hC : ∀ k : ℕ, ν (ball z₀ (k : ℝ)) ≤ C k)
    (m : ℕ) :
    ∫⁻ z in (ball z₀ (m : ℝ))ᶜ, ENNReal.ofReal (weight z₀ C z) ∂ν
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
  have h1 : ∀ z, ENNReal.ofReal (weight z₀ C z)
      = ∑' k, ENNReal.ofReal (coef C k * cutoff z₀ k z) := fun z =>
    ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (coef_pos C k).le (cutoff_nonneg _ _ _)) (summable_term z₀ C z)
  simp_rw [h1]
  rw [lintegral_tsum (f := fun k z => ENNReal.ofReal (coef C k * cutoff z₀ k z)) (fun k =>
    ((continuous_const.mul (cutoff_continuous z₀ k)).measurable.ennreal_ofReal).aemeasurable)]
  calc _ ≤ ∑' k : ℕ, (if m ≤ k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) else 0) :=
        tsum_le_tsum (setLIntegral_term_le z₀ C ν hC m)
    _ = _ := tsum_ite_geom m

end MeasuredCompactness
end RicciGeometry
