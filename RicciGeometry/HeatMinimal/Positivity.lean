module

public import RicciGeometry.HeatMinimal.PositivityAux
public import RicciGeometry.HeatMinimal.MarkovKernel

/-!
# Strict positivity of the Dirichlet heat kernel

`hmHeatKer_pos`: on a connected precompact open set `U`, `p_U(x,y,t) > 0` for `x, y ∈ U`, `t > 0`.
No curvature hypothesis and no parabolic maximum principle are used: the proof combines
nonnegativity (`hmHeatKer_nonneg`), the semigroup property, continuity, connectedness of `U` and
real analyticity in time (`PositivityAux.lean`). Instance set as in `MarkovKernel.lean`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {U : Set M}

/-- **Strict positivity of the Dirichlet heat kernel** on a connected precompact open set. -/
theorem hmHeatKer_pos [ConnectedSpace M] [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUconn : IsConnected U) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ t, 0 < t → 0 < hmHeatKer hμ U x y t := by
  intro x hx y hy t ht
  have hnn := hmHeatKer_nonneg hμ hU hUc
  rw [hmHeatKer_eq (hU := hU) hUc (hmEigOf hμ hU hUc)] at hnn ⊢
  exact hmHeatKerE_pos _ hnn hUconn.isPreconnected hx hy ht

end RicciGeometry
