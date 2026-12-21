module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Pulling a measure on a realization back to the limit space

For an isometric embedding `Ψ : X → Z` of a complete metric space and a measure `μ` on `Z`,
`ν_X := μ.comap Ψ`:

* `measurableEmbedding_of_isometry` — `Ψ` is a closed embedding, hence a measurable embedding,
  so `ν_X A = μ (Ψ '' A)` for every set `A`;
* `comap_ball_le_of_isometry`, `measure_closedBall_le_comap_of_isometry` — ball comparisons (the
  second when `μ` is carried by `range Ψ`);
* `isLocallyFiniteMeasure_comap_of_isometry`;
* `measure_compl_range_eq_zero_of_concentrated` — concentration on compact subsets of `range Ψ`
  (the output of `MeasuredCompactness.exists_subseq_vague_limit`) gives `μ (range Ψ)ᶜ = 0`;
* `map_comap_eq_of_isometry` — then `μ = ν_X.map Ψ`.
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

namespace RicciGeometry

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Ψ : X → Z}

/-- An isometric embedding of a complete metric space is a measurable embedding. -/
theorem measurableEmbedding_of_isometry (hΨ : Isometry Ψ) : MeasurableEmbedding Ψ :=
  hΨ.isClosedEmbedding.measurableEmbedding

theorem comap_ball_le_of_isometry (hΨ : Isometry Ψ) (μ : Measure Z) (z : X) (r : ℝ) :
    μ.comap Ψ (ball z r) ≤ μ (ball (Ψ z) r) := by
  rw [(measurableEmbedding_of_isometry hΨ).comap_apply]
  exact measure_mono (hΨ.mapsTo_ball z r).image_subset

theorem measure_closedBall_le_comap_of_isometry (hΨ : Isometry Ψ) (μ : Measure Z)
    (hconc : μ (range Ψ)ᶜ = 0) (y : X) (r : ℝ) :
    μ (closedBall (Ψ y) r) ≤ μ.comap Ψ (closedBall y r) := by
  rw [(measurableEmbedding_of_isometry hΨ).comap_apply]
  have hsub : closedBall (Ψ y) r ⊆ Ψ '' closedBall y r ∪ (range Ψ)ᶜ := by
    intro w hw
    by_cases h : w ∈ range Ψ
    · obtain ⟨y', rfl⟩ := h
      refine Or.inl ⟨y', ?_, rfl⟩
      rw [mem_closedBall, ← hΨ.dist_eq]
      exact hw
    · exact Or.inr h
  calc μ (closedBall (Ψ y) r) ≤ μ (Ψ '' closedBall y r ∪ (range Ψ)ᶜ) := measure_mono hsub
    _ ≤ μ (Ψ '' closedBall y r) + μ (range Ψ)ᶜ := measure_union_le _ _
    _ = μ (Ψ '' closedBall y r) := by rw [hconc, add_zero]

theorem isLocallyFiniteMeasure_comap_of_isometry (hΨ : Isometry Ψ) (μ : Measure Z)
    [IsLocallyFiniteMeasure μ] : IsLocallyFiniteMeasure (μ.comap Ψ) := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨U, hU, hUf⟩ := μ.finiteAt_nhds (Ψ z)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨ball z ε, ball_mem_nhds z hε,
    (comap_ball_le_of_isometry hΨ μ z ε).trans_lt ((measure_mono hεU).trans_lt hUf)⟩

omit [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [BorelSpace Z] in
/-- Concentration on subsets `K R ⊆ range Ψ` of the balls `B_R(z₀)` gives `μ (range Ψ)ᶜ = 0`. -/
theorem measure_compl_range_eq_zero_of_concentrated (μ : Measure Z) (z₀ : Z) (K : ℝ → Set Z)
    (hK : ∀ R, K R ⊆ range Ψ) (h : ∀ R, μ (ball z₀ R \ K R) = 0) : μ (range Ψ)ᶜ = 0 := by
  refine measure_mono_null (fun w hw ↦ ?_) (measure_iUnion_null fun k : ℕ ↦ h k)
  obtain ⟨k, hk⟩ := exists_nat_gt (dist w z₀)
  exact mem_iUnion.2 ⟨k, mem_ball.2 hk, fun hwK ↦ hw (hK _ hwK)⟩

/-- If `μ` is carried by `range Ψ`, then `μ` is the push-forward of `μ.comap Ψ`. -/
theorem map_comap_eq_of_isometry (hΨ : Isometry Ψ) (μ : Measure Z) (hconc : μ (range Ψ)ᶜ = 0) :
    (μ.comap Ψ).map Ψ = μ := by
  rw [(measurableEmbedding_of_isometry hΨ).map_comap]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hconc)

end RicciGeometry
