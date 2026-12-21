module

public import RicciGeometry.GromovHausdorff.Convergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Pointed measured Gromov–Hausdorff convergence (lecture notes, Remark 16.6)

Remark 16.6 (p. 97): `(X_i, d_i, m_i, x_i) → (Y, d, m, y)` means pointed Gromov–Hausdorff
convergence together with `(ι_i)_* m_i → ι_* m` in a common realization `Z`, testing against
`C_c(Z)`. As ruled by the author, the test functions are the continuous
functions with **bounded support** on `Z`.

`PointedMeasuredGHConverges x m y μ`: there are one complete separable metric space `Z` and isometric
embeddings `Ψi i : X i → Z`, `Ψ : Y → Z` realizing the pointed convergence as in Definition 9.6
(`PointedGHConverges`, same three clauses) such that
`∫ φ d(Ψi i)_# (m i) → ∫ φ d Ψ_# μ` for every continuous `φ : Z → ℝ` with bounded support.

Readings: the realization and the embeddings are existential (as in Def 9.6, "a common realization");
`Z` carries its Borel σ-algebra; the measures on `X i`, `Y` are locally finite Borel measures (on proper spaces: Radon
measures, as in Theorem 16.5), so that the Bochner integrals are genuine
(`integrable_map_of_isBounded_support`, `PointedMeasuredGHConverges.integrable`);
the standing properness of §9 is kept for `X i`, `Y`.
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped Topology NNReal

noncomputable section

universe u v

namespace RicciGeometry

/-- A continuous function with bounded support on `Z` is integrable for the push-forward, along an
isometric embedding, of a locally finite Borel measure on a proper space. -/
theorem integrable_map_of_isBounded_support {W Z : Type*} [MetricSpace W] [ProperSpace W]
    [MeasurableSpace W] [BorelSpace W] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure W) [IsLocallyFiniteMeasure ν] {Ψ : W → Z} (hΨ : Isometry Ψ) {φ : Z → ℝ}
    (hφ : Continuous φ) (hb : Bornology.IsBounded (Function.support φ)) :
    Integrable φ (ν.map Ψ) := by
  have hmeas : Measurable Ψ := hΨ.continuous.measurable
  rw [integrable_map_measure hφ.aestronglyMeasurable hmeas.aemeasurable]
  have hbd : Bornology.IsBounded (Ψ ⁻¹' Function.support φ) :=
    hΨ.antilipschitzWith.isBounded_preimage hb
  have hK : IsCompact (closure (Ψ ⁻¹' Function.support φ)) :=
    hbd.isCompact_closure
  have hc : Continuous (φ ∘ Ψ) := hφ.comp hΨ.continuous
  have hI : IntegrableOn (φ ∘ Ψ) (closure (Ψ ⁻¹' Function.support φ)) ν :=
    hc.continuousOn.integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hI
  intro w hw
  exact subset_closure (by simpa [Function.mem_support] using hw)

/-- **Remark 16.6** (pointed measured Gromov–Hausdorff convergence), with the test class
ruled by the author (continuous functions with bounded support on the realization `Z`). -/
def PointedMeasuredGHConverges {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] (x : ∀ i, X i) (m : ∀ i, Measure (X i))
    [∀ i, IsLocallyFiniteMeasure (m i)]
    {Y : Type v} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] (y : Y)
    (μ : Measure Y) [IsLocallyFiniteMeasure μ] : Prop :=
  ∃ (Z : Type (max u v)) (_ : MetricSpace Z), CompleteSpace Z ∧ TopologicalSpace.SeparableSpace Z ∧
    ∃ (Ψi : ∀ i, X i → Z) (Ψ : Y → Z), (∀ i, Isometry (Ψi i)) ∧ Isometry Ψ ∧
      (∀ ε > 0, ∀ R > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀,
        dist (Ψi i (x i)) (Ψ y) ≤ ε ∧
        Ψi i '' closedBall (x i) R ⊆ cthickening ε (Ψ '' closedBall y (R + ε)) ∧
        Ψ '' closedBall y R ⊆ cthickening ε (Ψi i '' closedBall (x i) (R + ε))) ∧
      letI : MeasurableSpace Z := borel Z
      ∀ φ : Z → ℝ, Continuous φ → Bornology.IsBounded (Function.support φ) →
        Tendsto (fun i ↦ ∫ z, φ z ∂(m i).map (Ψi i)) atTop (𝓝 (∫ z, φ z ∂μ.map Ψ))

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {x : ∀ i, X i} {m : ∀ i, Measure (X i)}
  {Y : Type v} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] {y : Y}
  {μ : Measure Y} [∀ i, IsLocallyFiniteMeasure (m i)] [IsLocallyFiniteMeasure μ]

/-- (a) Pointed measured convergence implies pointed Gromov–Hausdorff convergence. -/
theorem PointedMeasuredGHConverges.pointedGHConverges
    (h : PointedMeasuredGHConverges x m y μ) : PointedGHConverges x y := by
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hi, hΨ, hg, -⟩ := h
  exact ⟨Z, _, hc, hs, Ψi, Ψ, hi, hΨ, hg⟩

/-- The test integrals of Remark 16.6 are genuine: in a realization, every continuous function with
bounded support is integrable for all the push-forward measures. -/
theorem PointedMeasuredGHConverges.integrable (h : PointedMeasuredGHConverges x m y μ) :
    ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (Ψi : ∀ i, X i → Z) (Ψ : Y → Z),
      (∀ i, Isometry (Ψi i)) ∧ Isometry Ψ ∧
      letI : MeasurableSpace Z := borel Z
      ∀ φ : Z → ℝ, Continuous φ → Bornology.IsBounded (Function.support φ) →
        (∀ i, Integrable φ ((m i).map (Ψi i))) ∧ Integrable φ (μ.map Ψ) ∧
        Tendsto (fun i ↦ ∫ z, φ z ∂(m i).map (Ψi i)) atTop (𝓝 (∫ z, φ z ∂μ.map Ψ)) := by
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hi, hΨ, hg, hm⟩ := h
  refine ⟨Z, _, Ψi, Ψ, hi, hΨ, ?_⟩
  intro φ hφ hb
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  exact ⟨fun i ↦ integrable_map_of_isBounded_support (m i) (hi i) hφ hb,
    integrable_map_of_isBounded_support μ hΨ hφ hb, hm φ hφ hb⟩

/-- (b) Invariance under multiplying all the measures by the same constant `c`. -/
theorem PointedMeasuredGHConverges.smul (h : PointedMeasuredGHConverges x m y μ) (c : ℝ≥0) :
    PointedMeasuredGHConverges x (fun i ↦ c • m i) y (c • μ) := by
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hi, hΨ, hg, hm⟩ := h
  refine ⟨Z, _, hc, hs, Ψi, Ψ, hi, hΨ, hg, ?_⟩
  intro φ hφ hb
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have := (hm φ hφ hb).const_smul c
  have e1 : ∀ i, (c • m i).map (Ψi i) = c • (m i).map (Ψi i) := fun i ↦ Measure.map_smul c (hi i).continuous.measurable.aemeasurable
  have e2 : (c • μ).map Ψ = c • μ.map Ψ := Measure.map_smul c hΨ.continuous.measurable.aemeasurable
  simp only [e1, e2, integral_smul_nnreal_measure]
  simpa [NNReal.smul_def] using this

/-- (c) A constant sequence converges to itself. -/
theorem pointedMeasuredGHConverges_const {Y : Type u} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (y : Y) (μ : Measure Y) [IsLocallyFiniteMeasure μ] :
    PointedMeasuredGHConverges (X := fun _ : ℕ ↦ Y) (fun _ ↦ y) (fun _ ↦ μ) y μ := by
  refine ⟨Y, _, inferInstance, inferInstance, fun _ ↦ id, id, fun _ ↦ isometry_id, isometry_id,
    fun ε hε R hR ↦ ⟨0, fun i _ ↦ ⟨by simp [hε.le], ?_, ?_⟩⟩, ?_⟩
  · simpa using (closedBall_subset_closedBall (by linarith : R ≤ R + ε)).trans
      (self_subset_cthickening _)
  · simpa using (closedBall_subset_closedBall (by linarith : R ≤ R + ε)).trans
      (self_subset_cthickening _)
  · intro φ _ _
    exact tendsto_const_nhds

end RicciGeometry
