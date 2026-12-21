module

public import RicciGeometry.HeatMinimal.Comparison
public import RicciGeometry.HeatMinimal.MarkovKernel

/-!
# Comparison theorem for the Dirichlet heat kernel (final form)

`hmHeatKer_le_of_solution`: `hmHeatKer_le_of_solution_of_markov` with the Markov hypotheses
discharged by `hmHeatKer_nonneg` and `hmHeatKer_mass_le`. Let `U` be open with compact
closure, `W ⊇ closure U` open, `y ∈ U`, and `h ≥ 0` smooth on `W × (0,∞)`, solving the heat equation on
`W`, with `∫ h(·, t) φ → φ(y)` as `t → 0⁺` for every test function `φ` on `U`. Then
`p_U(x, y, t) ≤ h(x, t)` for `x ∈ U`, `t > 0`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [ConnectedSpace M] [SigmaCompactSpace M]

/-- **Comparison theorem**: the Dirichlet heat kernel of a precompact open `U` lies below
every nonnegative smooth solution of the heat equation near `closure U` whose initial value at `y` is
`δ_y` (tested on `U`). -/
theorem hmHeatKer_le_of_solution (hμ : IsRiemannianVolume n M μ) {U : Set M}
    (hU : IsOpen U) (hUc : IsCompact (closure U)) {W : Set M}
    (hW : IsOpen W) (hUW : closure U ⊆ W) {y : M} (hy : y ∈ U) {h : M → ℝ → ℝ}
    (hsm : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ h q.1 q.2)
      (W ×ˢ Ioi 0))
    (hnn : ∀ x ∈ W, ∀ t, 0 < t → 0 ≤ h x t)
    (hheat : ∀ x ∈ W, ∀ t, 0 < t →
      HasDerivAt (fun s ↦ h x s) (rlap (𝔼 n) (fun z ↦ h z t) x) t)
    (hinit : ∀ φ, IsTestFnOn (𝔼 n) U φ →
      Tendsto (fun t ↦ ∫ x, h x t * φ x ∂μ) (𝓝[>] 0) (𝓝 (φ y))) :
    ∀ x ∈ U, ∀ t, 0 < t → hmHeatKer hμ U x y t ≤ h x t :=
  hmHeatKer_le_of_solution_of_markov hμ hU hUc hW hUW hy hsm hnn hheat hinit
    (hmHeatKer_nonneg hμ hU hUc) (fun y _ ht ↦ hmHeatKer_mass_le hμ hU hUc y ht)

end RicciGeometry
