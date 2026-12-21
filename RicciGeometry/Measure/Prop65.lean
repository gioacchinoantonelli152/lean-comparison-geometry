module

public import RicciGeometry.Measure.EuclideanHausdorff
public import RicciGeometry.Measure.RiemannianHausdorff

/-!
# Proposition 6.5(1) in the printed normalization

Lecture notes, Definition 6.3 and Proposition 6.5(1), p. 31: the Riemannian volume of `(M, g)` is
`m = Hⁿ_{d_g}` (`notesVolume n M`, the normalized Hausdorff measure `ω_n 2^{-n} μH[n]` of
Definition 6.1), and in a chart `m|_U = √det(g_ij) Hⁿ_E = √det(g_ij) Lⁿ`.

* `isRiemannianVolume_notesVolume`: `notesVolume n M` satisfies the chart characterization
  `IsRiemannianVolume` in every preferred chart (no completeness, no connectedness; chart-local
  reading);
* `eq_notesVolume_of_isRiemannianVolume`: on a connected `M`, every Riemannian volume equals
  `notesVolume n M`;
* the Euclidean identity `Hⁿ_E = Lⁿ` is `hausdorffMeasureNotes_eq_volume`
  (`EuclideanHausdorff.lean`).

Proof: `μHE[n] = Hⁿ` on every extended metric space
(`euclideanHausdorffMeasure_eq_hausdorffMeasureNotes`, from the isodiametric inequality and a
Besicovitch covering), and `μHE[n]` is a Riemannian volume
(`isRiemannianVolume_euclideanHausdorffMeasure`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory Measure
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- On every extended metric space, the notes' volume `notesVolume n M = Hⁿ` is Mathlib's
Euclidean Hausdorff measure `μHE[n]`. -/
theorem notesVolume_eq_euclideanHausdorffMeasure (n : ℕ) (M : Type u) [EMetricSpace M]
    [MeasurableSpace M] [BorelSpace M] : notesVolume n M = μHE[n] :=
  (euclideanHausdorffMeasure_eq_hausdorffMeasureNotes n).symm

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- **Proposition 6.5(1)** (p. 31), printed normalization. On a Riemannian manifold `M` (modelled
on `𝔼 n`, extended metric = Riemannian distance), the measure `m = Hⁿ_{d_g}` of Definition 6.3
(`notesVolume n M = ω_n 2^{-n} μH[n]`) is a Riemannian volume: in every preferred chart `φ_x` and
for measurable `A ⊆ dom φ_x`, `m(A) = ∫_{φ_x(A)} √det g_ij dLⁿ`. No completeness or
connectedness. -/
theorem isRiemannianVolume_notesVolume : IsRiemannianVolume n M (notesVolume n M) := by
  rw [notesVolume_eq_euclideanHausdorffMeasure]
  exact isRiemannianVolume_euclideanHausdorffMeasure

/-- **Proposition 6.5(1)**, uniqueness. On a connected Riemannian manifold, every
Riemannian volume equals `m = Hⁿ_{d_g}` (`notesVolume n M`). -/
theorem eq_notesVolume_of_isRiemannianVolume [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) : μ = notesVolume n M := by
  rw [notesVolume_eq_euclideanHausdorffMeasure]
  exact euclideanHausdorffMeasure_eq_of_isRiemannianVolume hμ

end RicciGeometry
