module

public import RicciGeometry.Reifenberg.Scaled
public import RicciGeometry.Comparison.Corollary1619
public import RicciGeometry.Comparison.VolumeConvergenceSubBall
public import RicciGeometry.GromovHausdorff.Isometry

/-!
# Almost Euclidean balls are bi-Hölder charts (Reifenberg connection, manifold level)

Derived, not
printed: Corollary 16.19 (through `reifenberg_flat_of_almost_euclidean`) feeds the scaled
Reifenberg theorem `reifenberg_interior_scaled` at scale `ρ = 1/4`, with
`Z = PointedComponent n p` (proper, hence complete). The balls of `M` and of its pointed
component are identified by `eballIsometryEquivPC`, and `ghEDist` is isometry invariant
(`ghEDist_congr`). The Hölder data `β, H, K` depend on `(M, p)`; no uniform constants are claimed.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Reifenberg connection** (derived from Corollary 16.19 and the Gigli–Violo theorem; not
printed). For every `n` there is `δ > 0` such that for every complete Riemannian `n`-manifold `M`
with Riemannian volume `μ`, `Ric ≥ −δ` and `d_pGH((B_1(p), p), (B_1^{ℝⁿ}(0), 0)) < δ`, there is
a bi-Hölder embedding `F : B_{1/4}^{ℝⁿ}(0) → PointedComponent n p` (exponent `β ∈ (0,1)`,
constants `H, K` depending on `(M, p)`) whose image contains `B_{1/8}(p)`. -/
theorem reifenberg_of_almost_euclidean (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-δ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        ∃ (F : ↥(Metric.ball (0 : 𝔼 n) (1 / 4)) → PointedComponent n p) (β H K : ℝ),
          0 < β ∧ β < 1 ∧ 0 < H ∧ 0 < K ∧ Function.Injective F ∧
          (∀ x y, dist (F x) (F y) ≤ H * dist x y ^ β) ∧
          (∀ x y, dist x y ≤ K * dist (F x) (F y) ^ β) ∧
          Metric.ball (PointedComponent.base n p) (1 / 8) ⊆ range F := by
  obtain ⟨ε, hε, hscaled⟩ := reifenberg_interior_scaled.{u} n
  obtain ⟨δ, hδ, hflat⟩ := reifenberg_flat_of_almost_euclidean.{u} n hε
  refine ⟨δ, hδ, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic p hp ↦ ?_⟩
  obtain ⟨F, β, H, K, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hscaled (PointedComponent n p) (PointedComponent.base n p) (1 / 4) (by norm_num) (by
      intro z hz r hr hr4
      have hne : edist p (pcVal z) ≠ ⊤ := edist_pc_ne_top (PointedComponent.base n p) z
      have hzd : dist (PointedComponent.base n p) z < 1 / 4 := by
        have := Metric.mem_ball.1 hz
        rwa [dist_comm] at this
      rw [dist_pc, pcVal_base] at hzd
      have hzm : pcVal z ∈ eball p (ENNReal.ofReal (1 / 4)) := by
        rw [mem_eball']
        exact (ENNReal.lt_ofReal_iff_toReal_lt hne).2 hzd
      have key := hflat M μ hμ hRic p hp (pcVal z) hzm r hr hr4
      have hz' : toPC (n := n) hne = z := rfl
      rw [ghEDist_ball_eq_eball]
      have e := ghEDist_congr (eballIsometryEquivPC (n := n) hne r)
        (IsometryEquiv.refl (EBall (0 : 𝔼 n) r))
      rw [hz'] at e
      rw [e]
      exact key)
  refine ⟨F, β, H, K, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro w hw
  refine h8 ?_
  have e8 : (1 : ℝ) / 4 / 2 = 1 / 8 := by norm_num
  rwa [e8]

end RicciGeometry
