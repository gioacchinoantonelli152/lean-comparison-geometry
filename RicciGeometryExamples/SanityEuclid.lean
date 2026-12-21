module

public import RicciGeometry
public import RicciGeometryExamples.BishopGromovRatio
public import IntermediateCurvature.Statement.IsRiemannianVolumeEuclidean

/-!
# Sanity witnesses: the hypothesis sets are satisfiable

`𝔼 n = EuclideanSpace ℝ (Fin n)` with Mathlib's Riemannian structure satisfies the setting of the
complete-manifold results (`RicciGE n (𝔼 n) 0`, a Riemannian volume, complete, connected).
`𝔼 0` is a point: a closed connected Riemannian manifold, so the closed-manifold instance list is
consistent. Names are prefixed `sanity`.
-/

public section

open MeasureTheory IntermediateCurvature Bundle Manifold
open scoped ContDiff Manifold

namespace RicciGeometryExamples

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Euclidean space satisfies `Ric ≥ 0` and Lebesgue measure is its Riemannian volume. -/
theorem sanity_euclidean_setting (n : ℕ) :
    RicciGE n (𝔼 n) 0 ∧ IsRiemannianVolume n (𝔼 n) volume :=
  ⟨RicciGeometry.ricciGE_euclidean_zero n, isRiemannianVolume_euclidean n⟩

/-- Bishop–Gromov on `𝔼 (m+1)`, `κ = 0`. -/
theorem sanity_euclidean_bishopGromov (m : ℕ) (hm : 0 < m) (p : 𝔼 (m + 1)) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    ∃ μ : Measure (𝔼 (m + 1)), IsRiemannianVolume (m + 1) (𝔼 (m + 1)) μ ∧
      μ (Metric.eball p (ENNReal.ofReal R)) / ENNReal.ofReal (volModel (m + 1) 0 R) ≤
        μ (Metric.eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel (m + 1) 0 r) :=
  exists_volume_bishopGromov_ratio hm le_rfl (by simpa using (RicciGeometry.ricciGE_euclidean_zero (m + 1))) p hr hrR

/-- The Cheeger–Gromoll hypotheses are satisfiable (conclusion for any geodesic line in `𝔼 n`). -/
theorem sanity_euclidean_cheegerGromoll (n : ℕ) {γ : ℝ → 𝔼 n}
    (hγ : RicciGeometry.IsGeodesicLine (n := n) γ) :
    ∃ u : (𝔼 n) → ℝ, CMDiff ∞ u ∧ RicciGeometry.IsGradientSplitting (n := n) u :=
  RicciGeometry.cheeger_gromoll (RicciGeometry.ricciGE_euclidean_zero n) hγ

/-- `𝔼 0` is compact. -/
theorem sanity_compact_zero : CompactSpace (𝔼 0) := inferInstance

/-- Closed-manifold setting, degenerate dimension: finiteness of Betti numbers on `𝔼 0`. -/
theorem sanity_closed_zero_betti (p : ℕ) :
    RicciGeometry.bettiNumber (𝔼 0) (𝔼 0) p < Cardinal.aleph0 :=
  RicciGeometry.bettiNumber_lt_aleph0 (n := 0) (M := 𝔼 0) p

/-- Hodge representatives on `𝔼 0`. -/
theorem sanity_closed_zero_hodge : RicciGeometry.HodgeRepresentativeInput 0 (𝔼 0) :=
  RicciGeometry.hodgeRepresentativeInput_holds (n := 0) (M := 𝔼 0)

end RicciGeometryExamples
