module

public import RicciGeometry.Analysis.MeanValue
public import RicciGeometry.Splitting.SpacesToMapsFull

/-!
# Theorem 16.17 and Remark 16.15, unconditional

The conditional theorems `RicciGeometry.splitting_map_of_splitting_space_of_meanValueSubsolInput`
(Theorem 16.17, `RicciGeometry/Splitting/SpacesToMapsFull.lean`) and
`RicciGeometry.gradient_bound_of_meanValueSubsolInput` (Remark 16.15,
`RicciGeometry/Splitting/GradientBound.lean`) take the mean-value inequality for nonnegative
subsolutions `MeanValueSubsolInput Cmv` as a hypothesis. It is proved in
`RicciGeometry/Analysis/MeanValue.lean` (`RicciGeometry.meanValueSubsolInput`, constant `mvCmv`,
by Moser iteration from the local Sobolev inequality). The statements below are those of the
conditional theorems with that hypothesis discharged (no other change).

* `splitting_map_of_splitting_space` (Theorem 16.17, lecture notes p. 100);
* `gradient_bound` (Remark 16.15, lecture notes p. 99).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Theorem 16.17** (lecture notes, p. 100), unconditional: for every `n` and `ε > 0` there is
`δ > 0` such that, for every complete Riemannian `n`-manifold (not necessarily connected) with
`Ric ≥ -(n-1)δ`, every `k`, `p`, and every complete length space `Z` with
`d_pGH((B_{δ⁻¹}(p), p), (B_{δ⁻¹}((z, 0ᵏ)), (z, 0ᵏ))) < δ`, there is a `(k, ε)`-splitting map on
`B_1(p)`. -/
theorem splitting_map_of_splitting_space (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ (k : ℕ) (p : M) (Z : Type v) [MetricSpace Z], CompleteSpace Z → IsLengthSpace Z →
        ∀ z : Z,
          pghEDist (EBall p δ⁻¹) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) δ⁻¹)
            (EBall.center p (inv_pos.2 hδ)) (EBall.center _ (inv_pos.2 hδ)) <
              ENNReal.ofReal δ →
          ∃ u : Fin k → M → ℝ, IsSplittingMap n μ k ε 1 p u :=
  splitting_map_of_splitting_space_of_meanValueSubsolInput.{u, v} meanValueSubsolInput.{u} n hε

/-- **Remark 16.15** (lecture notes, p. 99; reading: per component, `Ψ` in `ε`–`δ` form),
unconditional: for every `n`, `C` and `η > 0` there is `ε₀ > 0` such that for `0 < ε ≤ ε₀`, if
`Ric ≥ -ε r⁻²`, `u` satisfies the smoothness clause and (i), (iii), (iv) of Definition 16.14 at
`(k, ε, r, p)` and `|∇u_i| ≤ C` on `B_r(p)`, then `|∇u_i| ≤ 1 + η` on `B_{r/2}(p)`. -/
theorem gradient_bound (n : ℕ) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M), IsRiemannianVolume n M μ →
        ∀ r : ℝ, 0 < r → RicciGE n M (-(ε / r ^ 2)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ),
          (∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u i) (eball p (ENNReal.ofReal r))) →
          (∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), rlap (𝔼 n) (u i) y = 0) →
          (∀ i j, ∫⁻ y in eball p (ENNReal.ofReal r),
              ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
                if i = j then 1 else 0| ∂μ ≤
              ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r))) →
          (∀ i, ENNReal.ofReal (r ^ 2) * ∫⁻ y in eball p (ENNReal.ofReal r),
              ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ ≤
              ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r))) →
          (∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ C) →
          ∀ i, ∀ y ∈ eball p (ENNReal.ofReal (r / 2)), ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ 1 + η :=
  gradient_bound_of_meanValueSubsolInput.{u} meanValueSubsolInput.{u} n C hη

end RicciGeometry
