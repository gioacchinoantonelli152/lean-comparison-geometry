module

public import RicciGeometry.GromovHausdorff.MeasuredCompactnessUnweight
public import RicciGeometry.GromovHausdorff.MeasuredCompactnessPortmanteau

/-!
# The un-weighted limit measure

Given `ms` and a finite measure `l'` with `∫ f d(ν (ms j) · w) → ∫ f dl'` for every bounded
continuous `f`, the measure `μ = l' · (1/w)` satisfies, for every `k`, the portmanteau inequalities
for open and closed subsets of `ball z₀ k` and the convergence of integrals of bounded continuous
functions vanishing off `ball z₀ k`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

@[expose] public section

namespace RicciGeometry
namespace MeasuredCompactness

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- The weighted measure `ν.withDensity w`. -/
noncomputable abbrev wm (z₀ : Z) (C : ℕ → ℝ≥0) (ν : Measure Z) : Measure Z :=
  ν.withDensity fun z => ENNReal.ofReal (weight z₀ C z)

/-- The un-weighted limit measure `l'.withDensity (1/w)`. -/
noncomputable abbrev limitMeasure (z₀ : Z) (C : ℕ → ℝ≥0) (l' : Measure Z) : Measure Z :=
  l'.withDensity fun z => ENNReal.ofReal (1 / weight z₀ C z)

variable {z₀ : Z} {C : ℕ → ℝ≥0} {ν : ℕ → Measure Z} {ms : ℕ → ℕ} {l' : Measure Z}

section
variable [∀ i, IsFiniteMeasure (wm z₀ C (ν i))] [IsFiniteMeasure l']
  (hweak : ∀ f : Z →ᵇ ℝ, Tendsto (fun j => ∫ z, f z ∂wm z₀ C (ν (ms j))) atTop
    (𝓝 (∫ z, f z ∂l')))
include hweak

lemma tendsto_rho (k : ℕ) (f : Z →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, f z ∂((wm z₀ C (ν (ms j))).withDensity
      fun z => ENNReal.ofReal (hbcf z₀ C k z))) atTop
      (𝓝 (∫ z, f z ∂(l'.withDensity fun z => ENNReal.ofReal (hbcf z₀ C k z)))) :=
  tendsto_integral_withDensity hweak (hbcf z₀ C k) (fun z => (hfun_pos z₀ C k z).le) f

theorem limit_le_liminf_open (k : ℕ) {U : Set Z} (hU : IsOpen U) (hUk : U ⊆ ball z₀ (k : ℝ)) :
    limitMeasure z₀ C l' U ≤ liminf (fun j => ν (ms j) U) atTop := by
  haveI : ∀ j, IsFiniteMeasure ((wm z₀ C (ν (ms j))).withDensity
      fun z => ENNReal.ofReal (hbcf z₀ C k z)) := fun j =>
    isFiniteMeasure_withDensity_bcf _ (hbcf z₀ C k)
  haveI : IsFiniteMeasure (l'.withDensity fun z => ENNReal.ofReal (hbcf z₀ C k z)) :=
    isFiniteMeasure_withDensity_bcf _ (hbcf z₀ C k)
  have h := le_liminf_measure_isOpen_of_tendsto_integral _ _ (tendsto_rho hweak k) hU
  rw [limit_apply_eq z₀ C l' k hU.measurableSet hUk]
  refine h.trans (le_of_eq ?_)
  congr 1; ext j
  exact weighted_apply_eq z₀ C (ν (ms j)) k hU.measurableSet hUk

theorem limsup_le_limit_closed (k : ℕ) {F : Set Z} (hF : IsClosed F)
    (hFk : F ⊆ ball z₀ (k : ℝ)) :
    limsup (fun j => ν (ms j) F) atTop ≤ limitMeasure z₀ C l' F := by
  haveI : ∀ j, IsFiniteMeasure ((wm z₀ C (ν (ms j))).withDensity
      fun z => ENNReal.ofReal (hbcf z₀ C k z)) := fun j =>
    isFiniteMeasure_withDensity_bcf _ (hbcf z₀ C k)
  haveI : IsFiniteMeasure (l'.withDensity fun z => ENNReal.ofReal (hbcf z₀ C k z)) :=
    isFiniteMeasure_withDensity_bcf _ (hbcf z₀ C k)
  have h := limsup_measure_closed_le_of_tendsto_integral _ _ (tendsto_rho hweak k) hF
  rw [limit_apply_eq z₀ C l' k hF.measurableSet hFk]
  refine le_trans (le_of_eq ?_) h
  congr 1; ext j
  exact (weighted_apply_eq z₀ C (ν (ms j)) k hF.measurableSet hFk).symm

theorem tendsto_integral_of_vanish (k : ℕ) (ψ : Z →ᵇ ℝ)
    (hψ : ∀ z, z ∉ ball z₀ (k : ℝ) → ψ z = 0) :
    Tendsto (fun j => ∫ z, ψ z ∂ν (ms j)) atTop (𝓝 (∫ z, ψ z ∂limitMeasure z₀ C l')) := by
  have e := fun j => integral_eq_weighted z₀ C (ν (ms j)) k ψ hψ
  simp only [e]
  rw [integral_limit_eq z₀ C l' k ψ hψ]
  exact hweak (ψ * hbcf z₀ C k)

theorem isLocallyFiniteMeasure_limit : IsLocallyFiniteMeasure (limitMeasure z₀ C l') := by
  refine ⟨fun x => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (dist x z₀)
  haveI : IsFiniteMeasure (l'.withDensity fun z => ENNReal.ofReal (hbcf z₀ C k z)) :=
    isFiniteMeasure_withDensity_bcf _ (hbcf z₀ C k)
  refine ⟨ball z₀ (k : ℝ), isOpen_ball.mem_nhds (mem_ball.2 hk), ?_⟩
  rw [limit_apply_eq z₀ C l' k measurableSet_ball subset_rfl]
  exact measure_lt_top _ _
end

end MeasuredCompactness
end RicciGeometry
