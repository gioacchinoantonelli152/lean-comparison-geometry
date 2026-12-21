module

public import RicciGeometry.Comparison.Corollary1621Statement

/-!
# Corollary 16.21 for `n = 0`

For `n = 0` the components of the `M i` are points (`eq_of_edist_ne_top_of_dim_zero`), the limit `X`
is a point, and `H⁰` (the counting measure) is a Dirac mass; pointed measured
convergence is then pointed convergence of the base points. This is the `n = 0` branch of the
statement of `corollary_16_21`, with `n = 0`, so no volume hypothesis is used.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `H⁰` on a one-point space is the Dirac mass (`H⁰ = μH[0]` is counting measure). -/
theorem hausdorffMeasureNotes_zero_eq_dirac {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Subsingleton Y] (y : Y) :
    (hausdorffMeasureNotes (0 : ℝ) : Measure Y) = Measure.dirac y := by
  ext1 s hs
  rw [hausdorffMeasureNotes_zero]
  rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  · have hs' : s = {y} := by
      ext w
      simp only [mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ by rwa [h, Subsingleton.elim y z]⟩
    rw [hs', Measure.hausdorffMeasure_zero_singleton, Measure.dirac_apply_of_mem (mem_singleton y)]

/-- **Corollary 16.21 for `n = 0`**: the statement of `corollary_16_21` with `n = 0`.
(`Ric ≥ −1` and the volume hypothesis are not needed: components are points.) -/
theorem corollary_16_21_of_dim_zero {n : ℕ} (hn : n = 0) {M : ℕ → Type u}
    [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    [∀ i, MeasurableSpace (PointedComponent n (p i))] [∀ i, BorelSpace (PointedComponent n (p i))]
    {X : Type w} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) :
    ∃ _ : IsLocallyFiniteMeasure (hausdorffMeasureNotes (n : ℝ) : Measure X),
      PointedMeasuredGHConverges (fun i ↦ PointedComponent.base n (p i))
        (fun i ↦ (hausdorffMeasureNotes (n : ℝ) : Measure (PointedComponent n (p i)))) x
        (hausdorffMeasureNotes (n : ℝ)) := by
  subst hn
  have hpt : ∀ i (z : PointedComponent 0 (p i)), z = PointedComponent.base 0 (p i) := by
    intro i z
    refine dist_le_zero.1 (le_of_eq ?_)
    rw [dist_pc, pcVal_base, eq_of_edist_ne_top_of_dim_zero
      (edist_pc_ne_top z (PointedComponent.base 0 (p i))), pcVal_base, edist_self,
      ENNReal.toReal_zero]
  have hX : ∀ w : X, w = x := hconv.pointedGHCloseConverges.eq_of_subsingleton hpt
  have : Subsingleton X := ⟨fun a b ↦ (hX a).trans (hX b).symm⟩
  have hX0 : (hausdorffMeasureNotes ((0 : ℕ) : ℝ) : Measure X) = Measure.dirac x := by
    rw [Nat.cast_zero]; exact hausdorffMeasureNotes_zero_eq_dirac x
  have hC0 : ∀ i, (hausdorffMeasureNotes ((0 : ℕ) : ℝ) : Measure (PointedComponent 0 (p i))) =
      Measure.dirac (PointedComponent.base 0 (p i)) := fun i ↦ by
    have : Subsingleton (PointedComponent 0 (p i)) := ⟨fun a b ↦ (hpt i a).trans (hpt i b).symm⟩
    rw [Nat.cast_zero]; exact hausdorffMeasureNotes_zero_eq_dirac _
  have hlf : IsLocallyFiniteMeasure (hausdorffMeasureNotes ((0 : ℕ) : ℝ) : Measure X) := by
    rw [hX0]; infer_instance
  refine ⟨hlf, ?_⟩
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hΨi, hΨ, hev⟩ := hconv
  refine ⟨Z, inferInstance, hc, hs, Ψi, Ψ, hΨi, hΨ, hev, ?_⟩
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  intro φ hφ _
  have hmapC : ∀ i, (hausdorffMeasureNotes ((0 : ℕ) : ℝ) :
      Measure (PointedComponent 0 (p i))).map (Ψi i) =
      Measure.dirac (Ψi i (PointedComponent.base 0 (p i))) := fun i ↦ by
    rw [hC0 i, Measure.map_dirac' (hΨi i).continuous.measurable]
  have hmapX : (hausdorffMeasureNotes ((0 : ℕ) : ℝ) : Measure X).map Ψ = Measure.dirac (Ψ x) := by
    have hΨm : Measurable Ψ := hΨ.continuous.measurable
    rw [hX0]
    exact Measure.map_dirac' hΨm x
  simp only [hmapC, hmapX, integral_dirac]
  have hlim : Tendsto (fun i ↦ Ψi i (PointedComponent.base 0 (p i))) atTop (𝓝 (Ψ x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨i₀, hi₀⟩ := hev (ε / 2) (by positivity) 1 one_pos
    exact ⟨i₀, fun i hi ↦ lt_of_le_of_lt (hi₀ i hi).1 (by linarith)⟩
  exact hφ.continuousAt.tendsto.comp hlim

end RicciGeometry
