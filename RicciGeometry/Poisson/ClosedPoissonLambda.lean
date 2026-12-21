module

public import RicciGeometry.Poisson.ClosedPoisson

/-!
# Theorem 5.6, the `λ₁` part, unconditionally

`lichnerowicz_lambda_one_unconditional`: `lichnerowicz_lambda_one` with its hypothesis
`ClosedPoissonInput` discharged by `closedPoissonInput_holds` (with the extra instance
`IsRiemannianManifold`, and `1 ≤ n`, which follows from the printed `2 ≤ n`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- **Theorem 5.6**, `λ₁(−Δ) ≥ nk`, min–max reading, unconditional: `lichnerowicz_lambda_one` with
`ClosedPoissonInput` proved. -/
theorem lichnerowicz_lambda_one_unconditional [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k)
    (hRic : RicciGE n M ((n - 1 : ℝ) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) :
    (n : ℝ) * k ≤ minMaxEigenvalue n M μ 1 :=
  lichnerowicz_lambda_one (closedPoissonInput_holds (by omega)) hn hk hRic hμ

end RicciGeometry
