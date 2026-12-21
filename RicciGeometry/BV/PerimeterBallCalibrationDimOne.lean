module

public import RicciGeometry.Comparison.LaplacianComparisonDist

/-!
# Laplacian comparison off the base point, all dimensions

For `n = m + 1` and a test function `φ ≥ 0` (Lipschitz, compact support) with `p ∉ tsupport φ`, the
sharp distributional comparison holds for every `m`, including `m = 0` (`n = 1`):
`-∫ ⟨∇ρ, ∇φ⟩ ≤ ∫ m (cs/sn)(ρ) φ`.  For `m > 0` it is `laplacianComparison_distrib`; for `m = 0` the
right side is `0` and the inequality is `integral_inner_rgrad_distFn_ge` (all `n ≥ 1`, test functions
supported away from the base point).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Laplacian comparison for test functions vanishing near the base point**, every `m ≥ 0`
(`n = m + 1 ≥ 1`): for Lipschitz `φ ≥ 0` with compact support and `p ∉ tsupport φ`,
`m (cs_k / sn_k)(ρ) φ` is integrable and
`-∫ ⟨∇ρ, ∇φ⟩ ≤ ∫ m (cs_k / sn_k)(ρ) φ`. -/
theorem laplacianComparison_distrib_of_notMem_tsupport {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ)
    (p : M) {φ : M → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ y, 0 ≤ φ y) (hq : p ∉ tsupport φ) :
    Integrable (fun y ↦ (m : ℝ) * (cs k (distFn p y) / sn k (distFn p y) * φ y)) μ ∧
      -∫ y, ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) y, rgrad (E := 𝔼 (m + 1)) φ y⟫ ∂μ ≤
        ∫ y, (m : ℝ) * (cs k (distFn p y) / sn k (distFn p y) * φ y) ∂μ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨by simp, ?_⟩
    have h := integral_inner_rgrad_distFn_ge (n := 0 + 1) le_rfl hμ
      (κ := 0) le_rfl (by simpa using hRic) p hφ hφc hφ0 hq
    simpa using h
  · obtain ⟨h1, h2⟩ := laplacianComparison_distrib hm hRic hμ p hφ hφc hφ0
    refine ⟨h1.const_mul _, ?_⟩
    rw [integral_const_mul]
    exact h2

end RicciGeometry
