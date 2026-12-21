module

public import RicciGeometry.HeatMinimal.AssemblyCore
public import RicciGeometry.HeatMinimal.StochComplete

/-!
# The minimal heat kernel exists

`heatKernelInput_holds`: the theorem-shaped input `HeatKernelInput` holds.  For a connected `M`
(σ-compact by `IntermediateCurvature.sigmaCompactSpace_of_connected`), take a connected exhaustion
(`exists_connected_exhaustion`); `minHeatKer` is a heat kernel, minimal among the positive fundamental
solutions (`heatKernelInput_of_massOne`), and stochastically complete on complete manifolds with Ricci
curvature bounded below (`minHeatKer_mass_eq_one`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **The minimal heat kernel exists** (lecture notes pp. 61-62, Properties; Grigor'yan; Yau):
`HeatKernelInput` holds. -/
theorem heatKernelInput_holds : HeatKernelInput.{u} := by
  intro n M _ _ _ _ _ _ _ _ _ μ hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := IntermediateCurvature.sigmaCompactSpace_of_connected M
  obtain ⟨Ω, hΩ⟩ := exists_connected_exhaustion n (M := M)
  exact heatKernelInput_of_massOne hμ hΩ fun hc ⟨κ, hRic⟩ ↦
    haveI := hc; minHeatKer_mass_eq_one hμ hRic hΩ

end RicciGeometry
