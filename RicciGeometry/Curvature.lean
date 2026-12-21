module

public import IntermediateCurvature.Statement.RiemannCurvature
public import IntermediateCurvature.Statement.RicciGE
public import IntermediateCurvature.Statement.IntermediateCurvatureGE

/-!
# Curvature conventions (interface)

The library uses the curvature definitions of the intermediate-curvature project, unchanged:
* `IntermediateCurvature.riemannCurvature x u v w = R(u,v)w = ∇_X∇_Y Z − ∇_Y∇_X Z − ∇_[X,Y] Z` at `x`,
  for Mathlib's Levi-Civita connection and the canonical local extensions `X, Y, Z` of `u, v, w`
  (sign convention: the round unit sphere has `⟪R(u,v)v,u⟫ = 1` for orthonormal `u, v`);
* `IntermediateCurvature.RicciGE n M κ`: `Ric ≥ κ g`, i.e. `κ‖v‖² ≤ Σᵢ ⟪R(v,eᵢ)eᵢ, v⟫` for every
  orthonormal basis `e` (no normalization factor `n − 1`);
* `IntermediateCurvature.IntermediateCurvatureGE n M r k`: the Brendle–Hirsch–Johne intermediate
  curvature satisfies `C_r ≥ k` on every `r`-plane.

All of these are stated for manifolds modelled on `EuclideanSpace ℝ (Fin n)` (no boundary) with a
smooth Riemannian metric. Source: `intermediate_curvature` at `66f98e17`.
-/
