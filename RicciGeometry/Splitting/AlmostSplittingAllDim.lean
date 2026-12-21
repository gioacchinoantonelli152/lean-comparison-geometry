module

public import RicciGeometry.Splitting.AlmostSplittingConnected
public import RicciGeometry.Splitting.AlmostSplittingLowDim

/-!
# Theorem 16.1 on connected manifolds, every dimension (intermediate version)

Combines `almost_splitting_of_two_le_of_connected` (n ≥ 2) and `almost_splitting_of_le_one_of_connected`
(n ≤ 1). **Intermediate:** it assumes `ConnectedSpace M`, which the lecture notes do not; the full
statement `RicciGeometry.almost_splitting` additionally needs the reduction
to the component of `p`.
-/

@[expose] public section

open Metric Bundle
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Theorem 16.1 for connected `M`** (all `n`; intermediate version). -/
theorem almost_splitting_of_connected (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M],
        IntermediateCurvature.RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p qp qm : M,
          δ⁻¹ ≤ min (edist p qp).toReal (edist p qm).toReal →
          (edist p qp).toReal + (edist p qm).toReal - (edist qp qm).toReal ≤ δ →
          ∃ (X : Type u) (_ : MetricSpace X), ProperSpace X ∧ ∃ x : X,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (x, (0 : ℝ))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) ≤ ENNReal.ofReal ε := by
  rcases le_or_gt n 1 with hn | hn
  · exact almost_splitting_of_le_one_of_connected n hn hε
  · exact almost_splitting_of_two_le_of_connected n hn hε

end RicciGeometry
