module

public import RicciGeometry.GromovHausdorff.MeasuredCompactnessMass
public import RicciGeometry.GromovHausdorff.MeasuredCompactnessTight
public import RicciGeometry.GromovHausdorff.MeasuredCompactnessExtract
public import RicciGeometry.GromovHausdorff.MeasuredCompactnessLimit

/-!
# Vague compactness of locally bounded measures concentrating near compact sets

`exists_subseq_vague_limit`: let `ν i` be measures on a complete separable metric space `Z` with
`ν i (ball z₀ R) ≤ C(R)` uniformly in `i`, concentrating (for `i` large, for every `ε > 0`) near the
compact sets `K R` inside `ball z₀ R`.  Then a subsequence converges vaguely (against continuous
functions with bounded support) to a locally finite measure `μ` carried by the `K R` in `ball z₀ R`,
and the portmanteau inequalities hold for bounded open and bounded closed sets.

Route: the weight `w = ∑ aₖ ψₖ` (`MeasuredCompactnessWeight`) turns `ν i` into finite measures of mass
`≤ 1` with uniform tails (`MeasuredCompactnessMass`), which are uniformly tight by the concentration
hypothesis (`MeasuredCompactnessTight`); Prokhorov and metrizability of `ProbabilityMeasure` give a
weakly convergent subsequence (`MeasuredCompactnessExtract`); un-weighting by `1/w` is done with the
cutoffs `hfun k` (`MeasuredCompactnessUnweight`, `MeasuredCompactnessLimit`).  Test functions that are
continuous with bounded support but not bounded are truncated, using that all the measures concentrate
near the compact set `K R` on which they are bounded.
-/

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

@[expose] public section

namespace RicciGeometry
namespace MeasuredCompactness

variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- **Vague compactness.** -/
theorem exists_subseq_vague_limit
    (ν : ℕ → Measure Z) (z₀ : Z) (K : ℝ → Set Z) (hK : ∀ R, IsCompact (K R))
    (hbound : ∀ R : ℝ, ∃ C : ℝ≥0, ∀ i, ν i (ball z₀ R) ≤ C)
    (hconc : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ν i (ball z₀ R \ cthickening ε (K R)) = 0) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∃ μ : Measure Z, IsLocallyFiniteMeasure μ ∧
      (∀ R, μ (ball z₀ R \ K R) = 0) ∧
      (∀ φ : Z → ℝ, Continuous φ → Bornology.IsBounded (Function.support φ) →
        Tendsto (fun j ↦ ∫ z, φ z ∂ν (ms j)) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
      (∀ U, IsOpen U → Bornology.IsBounded U → μ U ≤ liminf (fun j ↦ ν (ms j) U) atTop) ∧
      (∀ F, IsClosed F → Bornology.IsBounded F → limsup (fun j ↦ ν (ms j) F) atTop ≤ μ F) := by
  choose C hC using fun k : ℕ => hbound (k : ℝ)
  have hmass : ∀ i, wm z₀ C (ν i) univ ≤ 1 := fun i => by
    have := setLIntegral_weight_tail_le z₀ C (ν i) (fun k => hC k i) 0
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa using this
  haveI : ∀ i, IsFiniteMeasure (wm z₀ C (ν i)) := fun i => ⟨lt_of_le_of_lt (hmass i) ENNReal.one_lt_top⟩
  have htail : ∀ η : ℝ≥0∞, 0 < η →
      ∃ k : ℕ, ∀ i, wm z₀ C (ν i) (ball z₀ (k : ℝ))ᶜ ≤ η := fun η hη => by
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_two_pow_lt hη.ne'
    refine ⟨m, fun i => ?_⟩
    rw [withDensity_apply _ measurableSet_ball.compl]
    refine (setLIntegral_weight_tail_le z₀ C (ν i) (fun k => hC k i) m).trans (le_trans (le_of_eq ?_) hm.le)
    rw [ENNReal.ofReal_pow (by norm_num)]
    congr 1
    simp [one_div, ENNReal.ofReal_inv_of_pos]
  have hconcL : ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ i in atTop, wm z₀ C (ν i) (ball z₀ (k : ℝ) \ cthickening ε (K k)) = 0 :=
    fun k ε hε => (hconc k ε hε).mono fun i hi => withDensity_absolutelyContinuous _ _ hi
  have htight := exists_isCompact_forall_measure_compl_le (fun i => wm z₀ C (ν i)) z₀
    (fun k => K k) (fun k => hK _) htail hconcL
  obtain ⟨ms, hms, l', hl', hweak⟩ := exists_subseq_weak_limit (fun i => wm z₀ C (ν i)) hmass htight z₀
  have hopen : ∀ U, IsOpen U → Bornology.IsBounded U →
      limitMeasure z₀ C l' U ≤ liminf (fun j => ν (ms j) U) atTop := fun U hU hb => by
    obtain ⟨r, hr⟩ := hb.subset_ball z₀
    obtain ⟨k, hk⟩ := exists_nat_ge r
    exact limit_le_liminf_open hweak k hU (hr.trans (ball_subset_ball hk))
  have hclosed : ∀ F, IsClosed F → Bornology.IsBounded F →
      limsup (fun j => ν (ms j) F) atTop ≤ limitMeasure z₀ C l' F := fun F hF hb => by
    obtain ⟨r, hr⟩ := hb.subset_ball z₀
    obtain ⟨k, hk⟩ := exists_nat_ge r
    exact limsup_le_limit_closed hweak k hF (hr.trans (ball_subset_ball hk))
  have hcon : ∀ R, limitMeasure z₀ C l' (ball z₀ R \ K R) = 0 := fun R => by
    have hU : ∀ n : ℕ, limitMeasure z₀ C l' (ball z₀ R \ cthickening (1 / ((n : ℝ) + 1)) (K R)) = 0 :=
      fun n => by
      refine le_antisymm ?_ bot_le
      refine (hopen _ (isOpen_ball.sdiff isClosed_cthickening)
        (isBounded_ball.subset diff_subset)).trans (le_of_eq ?_)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have : Tendsto (fun j => ν (ms j) (ball z₀ R \ cthickening (1 / ((n : ℝ) + 1)) (K R)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.congr' ((hms.tendsto_atTop.eventually (hconc R _ hpos)).mono
          fun j hj => hj.symm)
      exact this.liminf_eq
    have hsub : ball z₀ R \ K R ⊆
        ⋃ n : ℕ, ball z₀ R \ cthickening (1 / ((n : ℝ) + 1)) (K R) := by
      intro z ⟨hzb, hzK⟩
      have hz : z ∉ closure (K R) := by rwa [(hK R).isClosed.closure_eq]
      rw [closure_eq_iInter_cthickening] at hz
      simp only [mem_iInter, not_forall] at hz
      obtain ⟨δ, hδ, hzδ⟩ := hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      exact mem_iUnion.2 ⟨n, hzb, fun h => hzδ (cthickening_mono hn.le _ h)⟩
    exact measure_mono_null hsub (measure_iUnion_null hU)
  refine ⟨ms, hms, limitMeasure z₀ C l', isLocallyFiniteMeasure_limit hweak, hcon, ?_, hopen, hclosed⟩
  intro φ hφ hbd
  obtain ⟨r, hr⟩ := hbd.subset_ball z₀
  obtain ⟨k, hk⟩ := exists_nat_ge r
  have hsupp : ∀ z, z ∉ ball z₀ (k : ℝ) → φ z = 0 := fun z hz =>
    Function.notMem_support.1 fun h => hz (ball_subset_ball hk (hr h))
  obtain ⟨C0, hC0⟩ := (hK k).exists_bound_of_continuousOn hφ.continuousOn
  set M : ℝ := max C0 0 + 1 with hM
  have hMpos : 0 < M := by positivity
  have hO : IsOpen {z | ‖φ z‖ < M} := isOpen_lt hφ.norm continuous_const
  obtain ⟨δ, hδ, hδO⟩ := (hK k).exists_cthickening_subset_open hO
    (fun x hx => by
      have := hC0 x hx
      show ‖φ x‖ < M
      linarith [le_max_left C0 0])
  let ψ : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => max (-M) (min M (φ z)))
    (continuous_const.max (continuous_const.min hφ)) M (fun z => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hψeq : ∀ z, ‖φ z‖ < M → ψ z = φ z := fun z hz => by
    have h := abs_lt.1 (by simpa [Real.norm_eq_abs] using hz)
    show max (-M) (min M (φ z)) = φ z
    rw [min_eq_right h.2.le, max_eq_right h.1.le]
  have hψvan : ∀ z, z ∉ ball z₀ (k : ℝ) → ψ z = 0 := fun z hz => by
    rw [hψeq z (by rw [hsupp z hz]; simpa using hMpos), hsupp z hz]
  have key : ∀ m : Measure Z, m (ball z₀ (k : ℝ) \ cthickening δ (K k)) = 0 →
      ∫ z, φ z ∂m = ∫ z, ψ z ∂m := fun m hm => by
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz => ?_) hm
    by_contra hcontra
    simp only [mem_diff, not_and, not_not] at hcontra
    refine hz ?_
    by_cases hzb : z ∈ ball z₀ (k : ℝ)
    · exact (hψeq z (hδO (hcontra hzb))).symm
    · rw [hsupp z hzb, hψvan z hzb]
  have hμ : limitMeasure z₀ C l' (ball z₀ (k : ℝ) \ cthickening δ (K k)) = 0 :=
    measure_mono_null (diff_subset_diff_right (self_subset_cthickening (K k))) (hcon (k : ℝ))
  have hψ := tendsto_integral_of_vanish hweak k ψ hψvan
  rw [← key _ hμ] at hψ
  exact hψ.congr' ((hms.tendsto_atTop.eventually (hconc k δ hδ)).mono fun j hj => (key _ hj).symm)

end MeasuredCompactness
end RicciGeometry
