module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

public section
open Filter
open scoped Topology
namespace ReifenbergCheegerColding

/-- Distance distortion and movement estimates imply a summable scalar increment
bound. The recurrence starts at index one. -/
theorem dyadic_increment_of_metric_errors
    {X Z : Type*} [MetricSpace Z] (f : ℕ → X → Z) (ρ : ℕ → X → X → ℝ)
    (E : ℝ) (hE : 0 ≤ E)
    (herr : ∀ i, 1 ≤ i → ∀ x y,
      |ρ i x y - dist (f i x) (f i y)| ≤ E * (1 / 2 : ℝ) ^ i)
    (hmove : ∀ i, 1 ≤ i → ∀ x,
      dist (f (i + 1) x) (f i x) ≤ 2 * E * (1 / 2 : ℝ) ^ i) :
    ∀ i, 1 ≤ i → ∀ x y,
      |ρ (i + 1) x y - ρ i x y| ≤ 6 * E * (1 / 2 : ℝ) ^ i := by
  intro i hi x y
  have ht := dist_triangle4 (ρ (i + 1) x y)
    (dist (f (i + 1) x) (f (i + 1) y)) (dist (f i x) (f i y)) (ρ i x y)
  have hp := dist_dist_dist_le (f (i + 1) x) (f (i + 1) y) (f i x) (f i y)
  have he0 := herr i hi x y
  have he1 := herr (i + 1) (by omega) x y
  have hx := hmove i hi x
  have hy := hmove i hi y
  have hnonneg : 0 ≤ E * (1 / 2 : ℝ) ^ i := mul_nonneg hE (pow_nonneg (by norm_num) _)
  simp only [Real.dist_eq] at ht hp
  rw [abs_sub_comm (dist (f i x) (f i y)) (ρ i x y)] at ht
  rw [pow_succ] at he1
  nlinarith only [ht, hp, he0, he1, hx, hy, hnonneg]

/-- Vanishing distance distortion identifies each scalar limit with the distance
between the actual limiting points. -/
theorem tendsto_scalar_of_metric_errors
    {X Z : Type*} [MetricSpace Z] (f : ℕ → X → Z) (ρ : ℕ → X → X → ℝ)
    (F : X → Z) (hF : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (F x))) (E : ℝ)
    (herr : ∀ i, 1 ≤ i → ∀ x y,
      |ρ i x y - dist (f i x) (f i y)| ≤ E * (1 / 2 : ℝ) ^ i) :
    ∀ x y, Tendsto (fun i => ρ i x y) atTop (𝓝 (dist (F x) (F y))) := by
  intro x y
  have he : Tendsto (fun i : ℕ => E * (1 / 2 : ℝ) ^ i) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul E
  have hd := (hF x).dist (hF y)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i => dist (f i x) (f i y) - E * (1 / 2 : ℝ) ^ i)
      atTop (𝓝 (dist (F x) (F y))) by simpa only [sub_zero] using hd.sub he)
    (show Tendsto (fun i => dist (f i x) (f i y) + E * (1 / 2 : ℝ) ^ i)
      atTop (𝓝 (dist (F x) (F y))) by simpa only [add_zero] using hd.add he)
  · filter_upwards [eventually_ge_atTop 1] with i hi
    have h := (abs_le.mp (herr i hi x y)).1
    linarith only [h]
  · filter_upwards [eventually_ge_atTop 1] with i hi
    have h := (abs_le.mp (herr i hi x y)).2
    linarith only [h]

end ReifenbergCheegerColding
