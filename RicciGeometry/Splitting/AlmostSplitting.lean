module

public import RicciGeometry.Splitting.AlmostSplittingAllDim
public import RicciGeometry.Manifold.ComponentRiemannian
public import RicciGeometry.Manifold.OpenCurvature

/-!
# Theorem 16.1 (almost splitting), full statement

Lecture notes, Theorem 16.1 (= 17.5), p. 95: for every `n` and `ε > 0` there is `δ = δ(n, ε) > 0`
such that every complete smooth Riemannian `n`-manifold with `Ric ≥ -(n-1)δ` and points
`p, q⁺, q⁻` with `min d(p, q±) ≥ δ⁻¹` and excess `E(p) ≤ δ` has
`d_pGH((B₁(p), p), (B₁((x,0)), (x,0))) ≤ ε` for some boundedly compact `X` (no
connectedness assumed).

Proof: hypothesis (a) forces `q±` into the connected component `C` of `p` (an infinite distance has
`toReal = 0 < δ⁻¹`); `C` is a complete connected Riemannian manifold with the same distances and the
same curvature (`RicciGeometry.OpenSubset`), so the connected case `almost_splitting_of_connected`
applies, and `B₁(p)` in `C` is isometric to `B₁(p)` in `M`.
-/

@[expose] public section

open Metric Bundle
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open OpenSubset in
/-- **Theorem 16.1** (Cheeger–Colding almost splitting), lecture notes p. 95. -/
theorem almost_splitting (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M],
        IntermediateCurvature.RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p qp qm : M,
          δ⁻¹ ≤ min (edist p qp).toReal (edist p qm).toReal →
          (edist p qp).toReal + (edist p qm).toReal - (edist qp qm).toReal ≤ δ →
          ∃ (X : Type u) (_ : MetricSpace X), ProperSpace X ∧ ∃ x : X,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (x, (0 : ℝ))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := almost_splitting_of_connected n hε
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ _ hRic p qp qm ha hb
  have hfin : ∀ q : M, δ⁻¹ ≤ (edist p q).toReal → edist p q ≠ ⊤ := fun q hq htop => by
    rw [htop, ENNReal.toReal_top] at hq
    exact absurd hq (not_le.2 (inv_pos.2 hδ))
  have hqp : qp ∈ componentOpens (𝔼 n) p :=
    mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 n))
      (hfin qp (ha.trans (min_le_left _ _)))
  have hqm : qm ∈ componentOpens (𝔼 n) p :=
    mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 n))
      (hfin qm (ha.trans (min_le_right _ _)))
  obtain ⟨X, instX, hX, x, hd⟩ := h (componentOpens (𝔼 n) p) (ricciGE_restrict _ hRic)
    ⟨p, mem_componentOpens (𝔼 n) p⟩ ⟨qp, hqp⟩ ⟨qm, hqm⟩ ha hb
  refine ⟨X, instX, hX, x, ?_⟩
  have hc : EBall.center p one_pos = componentEBallIsometry (𝔼 n) 𝓘(ℝ, 𝔼 n) p 1
      (EBall.center (⟨p, mem_componentOpens (𝔼 n) p⟩ : componentOpens (𝔼 n) p) one_pos) :=
    Subtype.ext rfl
  rw [hc]
  exact (pghEDist_congr (componentEBallIsometry (𝔼 n) 𝓘(ℝ, 𝔼 n) p 1)
    (IsometryEquiv.refl (EBall (WithLp.toLp 2 (x, (0 : ℝ))) 1)) _ _).le.trans hd

end RicciGeometry
