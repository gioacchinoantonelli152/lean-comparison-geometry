module

public import RicciGeometry.Comparison.Corollary1621
public import RicciGeometry.Comparison.SingularSetNull

/-!
# Corollary 16.21, first part, unconditional

Lecture notes, Corollary 16.21 (p. 100), first part: if `(M_iⁿ, d_i, x_i) → (X, d, x)` (pointed
Gromov–Hausdorff, Definition 9.6), `Ric_{M_i} ≥ −1` and `inf_i Vol_i(B_1(x_i)) = v > 0`, then
`(M_iⁿ, d_i, x_i, Hⁿ) → (X, d, x, Hⁿ)` (pointed measured GH). Readings as in
`Corollary1621.lean`. `corollary_16_21` is `corollary_16_21_of_singularNull` with the input
`SingularSetNullInput` discharged by `singularSetNullInput`; its hypotheses and conclusion are
exactly those of `corollary_16_21_of_singularNull` without `hS`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Corollary 16.21 (first part).** -/
theorem corollary_16_21 {n : ℕ}
    {M : ℕ → Type u}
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
        (hausdorffMeasureNotes (n : ℝ)) :=
  corollary_16_21_of_singularNull singularSetNullInput hRic p hv hconv

end RicciGeometry
