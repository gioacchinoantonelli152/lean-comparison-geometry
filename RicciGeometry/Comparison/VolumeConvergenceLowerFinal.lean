module

public import RicciGeometry.Comparison.VolumeConvergenceLowerGlobal
public import RicciGeometry.Topology.DegreeCovering

/-!
# Theorem 16.18, first part (Colding's volume convergence), unconditional

Lecture notes, Theorem 16.18 (Colding 1997), first part, p. 100. The conditional forms
`theorem_16_18_vol_lower_of_covering` and `theorem_16_18_vol_of_covering`
(`RicciGeometry/Comparison/VolumeConvergenceLowerGlobal.lean`) are applied to the proved covering
lemma `coveringLemmaInput` (`RicciGeometry/Topology/DegreeCovering.lean`), giving the printed
statement with exactly the printed hypotheses (readings:
`M` complete, not necessarily connected; `Vol` the Riemannian volume; `Ric ≥ −Λ` is
`RicciGE n M (-Λ)`; `∃ Λ > 0, ∃ δ > 0`; `d_pGH` is `pghEDist` of the open balls with
their centres; `V(n, 0, r) = ω_n rⁿ`).

* **`theorem_16_18_vol_lower`** — `V(n, 0, 1/2) − Vol(B_{1/2}(p)) < ε`;
* **`theorem_16_18_vol`** — `|Vol(B_{1/2}(p)) − V(n, 0, 1/2)| < ε`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Theorem 16.18, first part — the lower half** (lecture notes, p. 100). For every `n ∈ ℕ`
and `ε > 0` there are `Λ > 0` and `δ > 0` such that for every complete Riemannian `n`-manifold
`M` with Riemannian volume `μ` and `Ric ≥ −Λ`, and every `p ∈ M` with
`d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`, `V(n, 0, 1/2) − Vol(B_{1/2}(p)) < ε`. -/
theorem theorem_16_18_vol_lower (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        unitBallVolume n * (1 / 2) ^ n - (μ (eball p (ENNReal.ofReal (1 / 2)))).toReal < ε :=
  theorem_16_18_vol_lower_of_covering.{u} coveringLemmaInput.{u} n hε

/-- **Theorem 16.18, first part** (lecture notes, p. 100; Colding 1997). For every `n ∈ ℕ` and
`ε > 0` there are `Λ > 0` and `δ > 0` such that for every complete Riemannian `n`-manifold `M`
with Riemannian volume `μ` and `Ric ≥ −Λ`, and every `p ∈ M` with
`d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`, `|Vol(B_{1/2}(p)) − V(n, 0, 1/2)| < ε`, where
`V(n, 0, r) = ω_n rⁿ`. -/
theorem theorem_16_18_vol (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        |(μ (eball p (ENNReal.ofReal (1 / 2)))).toReal - unitBallVolume n * (1 / 2) ^ n| < ε :=
  theorem_16_18_vol_of_covering.{u} coveringLemmaInput.{u} n hε

end RicciGeometry
