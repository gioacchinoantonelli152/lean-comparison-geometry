module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Weak subsequential limits of uniformly tight finite measures

For finite measures `l i` on a complete separable metric space with `l i univ ≤ 1` which are uniformly
tight, a subsequence converges weakly (against bounded continuous functions) to a finite measure.
The mass defect is parked at `z₀`: `P i = l i + (1 - l i univ) δ_{z₀}` is a tight sequence of
probability measures (Prokhorov and metrizability of `ProbabilityMeasure`), the masses are made to
converge, and the atom is subtracted from the limit by `Measure.sub`.
-/

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

@[expose] public section

namespace RicciGeometry
namespace MeasuredCompactness

variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Mass defect of `l`, as an extended nonnegative number. -/
noncomputable def defect (l : Measure Z) : ℝ≥0∞ := ENNReal.ofReal (1 - (l univ).toReal)

/-- The probability measure obtained by parking the mass defect at `z₀`. -/
noncomputable def augment (l : Measure Z) (z₀ : Z) : Measure Z := l + defect l • Measure.dirac z₀

lemma augment_univ (l : Measure Z) [IsFiniteMeasure l] (h : l univ ≤ 1) (z₀ : Z) :
    augment l z₀ univ = 1 := by
  have h1 : (l univ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  have ha : ENNReal.ofReal (l univ).toReal = l univ := ENNReal.ofReal_toReal (measure_ne_top _ _)
  simp only [augment, Measure.add_apply, Measure.smul_apply, smul_eq_mul, defect,
    Measure.dirac_apply_of_mem (mem_univ z₀), mul_one]
  have h0 : 0 ≤ (l univ).toReal := ENNReal.toReal_nonneg
  generalize (l univ).toReal = a at *
  rw [← ha, ← ENNReal.ofReal_add h0 (by linarith)]
  simp

lemma defect_le_augment_singleton (l : Measure Z) (z₀ : Z) :
    defect l ≤ augment l z₀ {z₀} := by
  simp [augment]

lemma augment_apply_compl {l : Measure Z} {z₀ : Z} {L : Set Z} (hLm : MeasurableSet L)
    (hL : z₀ ∈ L) : augment l z₀ Lᶜ = l Lᶜ := by
  simp [augment, Measure.dirac_apply' _ hLm.compl, hL]

lemma integral_augment (l : Measure Z) [IsFiniteMeasure l] (h : l univ ≤ 1) (z₀ : Z)
    (f : Z →ᵇ ℝ) :
    ∫ z, f z ∂(augment l z₀) = ∫ z, f z ∂l + (1 - (l univ).toReal) * f z₀ := by
  have hm : (l univ).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  haveI : IsFiniteMeasure (defect l • Measure.dirac z₀) :=
    ⟨by simp [defect, ENNReal.ofReal_lt_top]⟩
  unfold augment
  rw [integral_add_measure (f.integrable l) ?_, integral_smul_measure, integral_dirac]
  · simp [defect, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - (l univ).toReal)]
  · exact (f.integrable _)

/-- Weak subsequential limit of a uniformly tight sequence of finite measures of mass `≤ 1`. -/
theorem exists_subseq_weak_limit
    (l : ℕ → Measure Z) [∀ i, IsFiniteMeasure (l i)] (hmass : ∀ i, l i univ ≤ 1)
    (htight : ∀ η : ℝ≥0∞, 0 < η → ∃ L : Set Z, IsCompact L ∧ ∀ i, l i Lᶜ ≤ η) (z₀ : Z) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∃ l' : Measure Z, IsFiniteMeasure l' ∧
      ∀ f : Z →ᵇ ℝ, Tendsto (fun j => ∫ z, f z ∂(l (ms j))) atTop (𝓝 (∫ z, f z ∂l')) := by
  haveI : ∀ i, IsProbabilityMeasure (augment (l i) z₀) :=
    fun i => ⟨augment_univ _ (hmass i) z₀⟩
  let P : ℕ → ProbabilityMeasure Z := fun i => ⟨augment (l i) z₀, inferInstance⟩
  have hPtight : IsTightMeasureSet {((μ : ProbabilityMeasure Z) : Measure Z) | μ ∈ range P} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro η hη
    obtain ⟨L, hL, hl⟩ := htight η hη
    refine ⟨insert z₀ L, hL.insert z₀, ?_⟩
    rintro _ ⟨μ, ⟨i, rfl⟩, rfl⟩
    show augment (l i) z₀ (insert z₀ L)ᶜ ≤ η
    rw [augment_apply_compl (hL.isClosed.measurableSet.insert z₀) (mem_insert _ _)]
    exact le_trans (measure_mono (compl_subset_compl.2 (subset_insert _ _))) (hl i)
  have hcomp := isCompact_closure_of_isTightMeasureSet hPtight
  obtain ⟨a, -, φ, hφ, hPa⟩ := hcomp.tendsto_subseq (x := P) (fun i => subset_closure ⟨i, rfl⟩)
  let m : ℕ → ℝ := fun i => (l (φ i) univ).toReal
  have hm01 : ∀ i, m i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hmass (φ i))⟩
  obtain ⟨mlim, hmlim, ψ, hψ, hmψ⟩ := isCompact_Icc.tendsto_subseq hm01
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  have hPa' : Tendsto (fun j => P (φ (ψ j))) atTop (𝓝 a) := hPa.comp hψ.tendsto_atTop
  have hc0 : 0 ≤ 1 - mlim := by linarith [hmlim.2]
  have hatom : ENNReal.ofReal (1 - mlim) ≤ (a : Measure Z) {z₀} := by
    have h1 : Tendsto (fun j => defect (l (φ (ψ j)))) atTop (𝓝 (ENNReal.ofReal (1 - mlim))) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hmψ)
    have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPa'
      (isClosed_singleton (x := z₀))
    refine le_trans ?_ h2
    rw [← h1.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun j => defect_le_augment_singleton _ _)
  have hle : ENNReal.ofReal (1 - mlim) • Measure.dirac z₀ ≤ (a : Measure Z) := by
    rw [Measure.le_iff]
    intro s hs
    by_cases hz : z₀ ∈ s
    · simp only [Measure.smul_apply, Measure.dirac_apply_of_mem hz, smul_eq_mul, mul_one]
      exact hatom.trans (measure_mono (singleton_subset_iff.2 hz))
    · simp [Measure.dirac_apply' _ hs, hz]
  haveI : IsFiniteMeasure (ENNReal.ofReal (1 - mlim) • Measure.dirac z₀) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  refine ⟨(a : Measure Z) - ENNReal.ofReal (1 - mlim) • Measure.dirac z₀,
    isFiniteMeasure_of_le (a : Measure Z) Measure.sub_le, fun f => ?_⟩
  have hadd := Measure.sub_add_cancel_of_le hle
  have hint : ∫ z, f z ∂(a : Measure Z) =
      ∫ z, f z ∂((a : Measure Z) - ENNReal.ofReal (1 - mlim) • Measure.dirac z₀)
        + (1 - mlim) * f z₀ := by
    conv_lhs => rw [← hadd]
    rw [integral_add_measure (f.integrable _) (f.integrable _), integral_smul_measure,
      integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hc0]
  have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hPa' f
  have hlim : Tendsto (fun j => ∫ z, f z ∂(P (φ (ψ j)) : Measure Z)
      - (1 - m (ψ j)) * f z₀) atTop
      (𝓝 (∫ z, f z ∂(a : Measure Z) - (1 - mlim) * f z₀)) :=
    hconv.sub ((tendsto_const_nhds.sub hmψ).mul_const _)
  rw [hint, add_sub_cancel_right] at hlim
  refine hlim.congr fun j => ?_
  show ∫ z, f z ∂(augment (l (φ (ψ j))) z₀) - _ = _
  rw [integral_augment _ (hmass _) z₀ f]
  simp [m]

end MeasuredCompactness
end RicciGeometry
