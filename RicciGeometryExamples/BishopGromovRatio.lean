module

public import RicciGeometry

/-!
# Example: using the public interface

For a complete connected Riemannian `(m+1)`-manifold with `Ric ≥ m κ g`, `κ ≤ 0`, the Riemannian
volume exists and is unique, and the Bishop–Gromov ratio decreases: for `0 < r ≤ R`,
`μ(B_R(p)) / V_κ(R) ≤ μ(B_r(p)) / V_κ(r)`. Only `RicciGeometry` interface declarations are used.
-/

public section

open MeasureTheory IntermediateCurvature Bundle Manifold
open scoped ContDiff Manifold

namespace RicciGeometryExamples

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- There is a Riemannian volume measure, and for it the Bishop–Gromov ratio at `R` is at most
the ratio at `r` whenever `0 < r ≤ R`. -/
theorem exists_volume_bishopGromov_ratio {m : ℕ} {M : Type*} [EMetricSpace M]
    [ChartedSpace (𝔼 (m + 1)) M] [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∃ μ : Measure M, IsRiemannianVolume (m + 1) M μ ∧
      μ (Metric.eball p (ENNReal.ofReal R)) / ENNReal.ofReal (volModel (m + 1) κ R) ≤
        μ (Metric.eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel (m + 1) κ r) := by
  obtain ⟨μ, hμ⟩ := RicciGeometry.exists_isRiemannianVolume (n := m + 1) (M := M)
  exact ⟨μ, hμ, RicciGeometry.bishopGromov_antitone hm hκ hRic hμ p hr (hr.trans_le hrR) hrR⟩

end RicciGeometryExamples
