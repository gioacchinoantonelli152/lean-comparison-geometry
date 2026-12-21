module

public import RicciGeometry.Heat.DaviesDerivHeat

/-!
# `v(τ, x) = ∫_A H(x, z, τ) dz` for Davies' estimate: summary

The development is split over three files (all in `RicciGeometry/Heat/`):

* `DaviesParam.lean`: `SmoothFamily` and `SmoothFamily.contDiffOn_integral`, smoothness of parametric
  integrals over a compact subset of a manifold (differentiation under the integral sign in charts);
* `DaviesDerivBasic.lean`: `daviesV μ H A τ x`, `daviesV_contMDiffOn` (`v` is `C^∞` on `(0, ∞) × M`),
  `daviesV_nonneg`, `daviesV_le_one`, `hasDerivAt_daviesV`
  (`∂_τ v = ∫_A ∂_τ H`), `hasDerivAt_daviesV_rlap`;
* `DaviesDerivHeat.lean`: `daviesV_heat` (the heat equation `∂_τ v = Δ v`, proved weakly),
  `integrable_daviesV`, `integral_daviesV_le` (`∫ v(τ, x) dμ(x) ≤ μ(A)`).

For `H` with `IsHeatKernel n μ H`, `μ` the Riemannian volume on a connected `M`, and `A` measurable with
compact closure.
-/
