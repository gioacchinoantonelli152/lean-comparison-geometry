module

public import IntermediateCurvature.Statement.RiemannCurvature

/-!
# Sectional curvature (lecture notes, §2.3, p. 8)

The notes define (p. 8, "Sectional curvature"): for `v, w ∈ T_pM`,
`sect(v ∧ w) := R(v, w, w, v)`, where (p. 7) `R(X, Y, Z, W) := ⟨R(X, Y) Z, W⟩` and
`R(X, Y) Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_[X,Y] Z`. Hence `sect(v ∧ w) = ⟨R(v, w) w, v⟩`, with no
normalization by `|v ∧ w|²` (the notes apply it to orthonormal pairs, e.g. in Theorem 9.1).

* `sect x v w`: the notes' `sect_x(v ∧ w)`, written with the curvature
  `IntermediateCurvature.riemannCurvature` of the library (same convention as p. 7; the round unit
  sphere has `sect = 1` on orthonormal pairs, `RicciGeometry.Curvature`).
-/

@[expose] public section

open Bundle Manifold
open scoped RealInnerProductSpace ContDiff Manifold

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Sectional curvature** (lecture notes, §2.3, p. 8): for `v, w ∈ T_xM`,
`sect_x(v ∧ w) := R(v, w, w, v) = ⟨R(v, w) w, v⟩`. -/
noncomputable def sect {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) : ℝ :=
  ⟪riemannCurvature x v w w, v⟫

end RicciGeometry
