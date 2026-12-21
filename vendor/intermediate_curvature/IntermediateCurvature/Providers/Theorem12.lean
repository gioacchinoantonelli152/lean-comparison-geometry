module

public import IntermediateCurvature.Statement.RicciGE
public import IntermediateCurvature.Statement.IntermediateCurvatureGE
public import IntermediateCurvature.Statement.IsRiemannianVolume
public import IntermediateCurvature.Paper.Theorem12Final

/-!
# Provider for `IntermediateCurvature.Statement.Theorem12`
-/

@[expose] public section

open Bundle Manifold FiberBundle VectorField MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold ENNReal

universe u

namespace IntermediateCurvature.Providers

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Theorem 1.2** (Antonelli), open balls: constants `ν(n,m), C(n,m) > 0` such that every complete
connected Riemannian `n`-manifold with `Ric ≥ -δ²`, `C_{m+1} ≥ σ²` satisfies
`δR ≤ ν ⇒ Vol B_R(p) ≤ C σ^{-(n-m)} R^m`. -/
theorem theorem_1_2 : ∀ n m : ℕ, 2 ≤ n → m ≤ n - 2 →
    ∃ ν C : ℝ, 0 < ν ∧ 0 < C ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M],
        ConnectedSpace M → CompleteSpace M →
        ∀ δ σ : ℝ, 0 ≤ δ → 0 < σ →
          RicciGE n M (-δ ^ 2) → IntermediateCurvatureGE n M (m + 1) (σ ^ 2) →
          ∀ μ : Measure M, IsRiemannianVolume n M μ →
          ∀ (p : M) (R : ℝ), 0 < R → δ * R ≤ ν →
            μ (Metric.eball p (ENNReal.ofReal R)) ≤ ENNReal.ofReal (C * σ⁻¹ ^ (n - m) * R ^ m) :=
  by
  intro n m hn hm
  obtain ⟨ν, C, hν, hC, h⟩ := IntermediateCurvature.theorem_1_2_closedBall_final.{u} n m hn hm
  refine ⟨ν, C, hν, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ hconn hcomp δ σ hδ hσ hRic hCk μ hμ p R hR hδR
  exact (measure_mono Metric.eball_subset_closedEBall).trans
    (h M hconn hcomp δ σ hδ hσ hRic hCk μ hμ p R hR hδR)

end IntermediateCurvature.Providers
