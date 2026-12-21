module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Portmanteau inequalities for weakly convergent sequences of finite measures

For finite measures `ρ j`, `ρ₀` with `∫ f dρ j → ∫ f dρ₀` for every bounded continuous `f`:
`limsup ρ j F ≤ ρ₀ F` for closed `F` and `ρ₀ U ≤ liminf ρ j U` for open `U`.
(Mathlib states the open case only for probability measures.)
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

@[expose] public section

namespace RicciGeometry
namespace MeasuredCompactness

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  (ρ : ℕ → Measure Z) [∀ i, IsFiniteMeasure (ρ i)] (ρ₀ : Measure Z) [IsFiniteMeasure ρ₀]

theorem limsup_measure_closed_le_of_tendsto_integral
    (h : ∀ f : Z →ᵇ ℝ, Tendsto (fun j => ∫ z, f z ∂ρ j) atTop (𝓝 (∫ z, f z ∂ρ₀)))
    {F : Set Z} (hF : IsClosed F) : limsup (fun j => ρ j F) atTop ≤ ρ₀ F := by
  have := FiniteMeasure.limsup_measure_closed_le_of_tendsto
    (μs := fun j => (⟨ρ j, inferInstance⟩ : FiniteMeasure Z))
    (μ := (⟨ρ₀, inferInstance⟩ : FiniteMeasure Z))
    (FiniteMeasure.tendsto_of_forall_integral_tendsto h) hF
  exact this

/-- The bounded continuous functions `1 - apprSeq` for the complement of an open set. -/
noncomputable def innerSeq {U : Set Z} (hU : IsOpen U) (n : ℕ) : Z →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => 1 - ((hU.isClosed_compl.apprSeq n z : ℝ≥0) : ℝ),
      continuous_const.sub (NNReal.continuous_coe.comp (hU.isClosed_compl.apprSeq n).continuous)⟩ 1
    (fun x y => by
      have hx := HasOuterApproxClosed.apprSeq_apply_le_one hU.isClosed_compl n x
      have hy := HasOuterApproxClosed.apprSeq_apply_le_one hU.isClosed_compl n y
      have hx' : ((hU.isClosed_compl.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hx
      have hy' : ((hU.isClosed_compl.apprSeq n y : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hy
      have hx0 := NNReal.coe_nonneg (hU.isClosed_compl.apprSeq n x)
      have hy0 := NNReal.coe_nonneg (hU.isClosed_compl.apprSeq n y)
      rw [Real.dist_eq]
      simp only [ContinuousMap.coe_mk]
      rw [abs_le]; constructor <;> linarith)

lemma innerSeq_apply {U : Set Z} (hU : IsOpen U) (n : ℕ) (z : Z) :
    innerSeq hU n z = 1 - ((hU.isClosed_compl.apprSeq n z : ℝ≥0) : ℝ) := rfl

lemma innerSeq_nonneg {U : Set Z} (hU : IsOpen U) (n : ℕ) (z : Z) : 0 ≤ innerSeq hU n z := by
  have hx := HasOuterApproxClosed.apprSeq_apply_le_one hU.isClosed_compl n z
  have hx' : ((hU.isClosed_compl.apprSeq n z : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hx
  rw [innerSeq_apply]; linarith

lemma innerSeq_le_one {U : Set Z} (hU : IsOpen U) (n : ℕ) (z : Z) : innerSeq hU n z ≤ 1 := by
  have hx0 := NNReal.coe_nonneg (hU.isClosed_compl.apprSeq n z)
  rw [innerSeq_apply]; linarith

lemma innerSeq_le_indicator {U : Set Z} (hU : IsOpen U) (n : ℕ) (z : Z) :
    ENNReal.ofReal (innerSeq hU n z) ≤ U.indicator (fun _ => (1 : ℝ≥0∞)) z := by
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz]
    simpa using innerSeq_le_one hU n z
  · rw [indicator_of_notMem hz]
    have : hU.isClosed_compl.apprSeq n z = 1 :=
      HasOuterApproxClosed.apprSeq_apply_eq_one hU.isClosed_compl n hz
    simp [innerSeq_apply, this]

lemma tendsto_innerSeq {U : Set Z} (hU : IsOpen U) (z : Z) :
    Tendsto (fun n => ENNReal.ofReal (innerSeq hU n z)) atTop
      (𝓝 (U.indicator (fun _ => (1 : ℝ≥0∞)) z)) := by
  have h := (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hU.isClosed_compl)) z
  have h2 : Tendsto (fun n => 1 - ((hU.isClosed_compl.apprSeq n z : ℝ≥0) : ℝ)) atTop
      (𝓝 (1 - (((Uᶜ).indicator (fun _ => (1 : ℝ≥0)) z : ℝ≥0) : ℝ))) :=
    tendsto_const_nhds.sub (NNReal.continuous_coe.continuousAt.tendsto.comp h)
  have h3 := ENNReal.tendsto_ofReal h2
  have e : U.indicator (fun _ => (1 : ℝ≥0∞)) z
      = ENNReal.ofReal (1 - (((Uᶜ).indicator (fun _ => (1 : ℝ≥0)) z : ℝ≥0) : ℝ)) := by
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz, indicator_of_notMem (by simpa using hz)]; simp
    · rw [indicator_of_notMem hz, indicator_of_mem (show z ∈ Uᶜ from hz)]; simp
  rw [e]
  exact h3

theorem le_liminf_measure_isOpen_of_tendsto_integral
    (h : ∀ f : Z →ᵇ ℝ, Tendsto (fun j => ∫ z, f z ∂ρ j) atTop (𝓝 (∫ z, f z ∂ρ₀)))
    {U : Set Z} (hU : IsOpen U) : ρ₀ U ≤ liminf (fun j => ρ j U) atTop := by
  have hlim : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (innerSeq hU n z) ∂ρ₀) atTop (𝓝 (ρ₀ U)) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := ρ₀) (fun _ => (1 : ℝ≥0∞))
      (fun n => (innerSeq hU n).continuous.measurable.ennreal_ofReal)
      (fun n => Eventually.of_forall fun z => by simpa using innerSeq_le_one hU n z)
      (by simp only [lintegral_const, one_mul]; exact measure_ne_top _ _)
      (Eventually.of_forall (tendsto_innerSeq hU))
    simpa [lintegral_indicator hU.measurableSet] using this
  refine le_of_tendsto' hlim fun n => ?_
  have hint : ∀ (μ : Measure Z) [IsFiniteMeasure μ],
      ∫⁻ z, ENNReal.ofReal (innerSeq hU n z) ∂μ = ENNReal.ofReal (∫ z, innerSeq hU n z ∂μ) :=
    fun μ _ => (ofReal_integral_eq_lintegral_ofReal ((innerSeq hU n).integrable μ)
      (Eventually.of_forall (innerSeq_nonneg hU n))).symm
  rw [hint ρ₀]
  have h1 := ENNReal.tendsto_ofReal (h (innerSeq hU n))
  rw [← h1.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
  rw [← hint (ρ j)]
  calc ∫⁻ z, ENNReal.ofReal (innerSeq hU n z) ∂ρ j
      ≤ ∫⁻ z, U.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ρ j := lintegral_mono (innerSeq_le_indicator hU n)
    _ = ρ j U := by simp [lintegral_indicator hU.measurableSet]

end MeasuredCompactness
end RicciGeometry
