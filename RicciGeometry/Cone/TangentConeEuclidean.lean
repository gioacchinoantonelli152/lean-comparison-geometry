module

public import RicciGeometry.Comparison.Corollary1621Statement
public import RicciGeometry.GromovHausdorff.ConvergenceUniverse

/-!
# Tangent cones isometric to `𝔼 n`, across universes

Universe-general version of `isTangentCone_euclidean_of_isometryEquiv`: the cone `C` may live in
any universe `v`.  The realization space of Definition 9.6 is moved to the right universe with
`exists_realization_transfer`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe u v v' w

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Pointed Gromov–Hausdorff convergence is invariant under an isometry of the limit, even when
the target lives in another universe. -/
theorem PointedGHConverges.of_isometryEquiv' {A : ℕ → Type u} [∀ i, MetricSpace (A i)]
    [∀ i, ProperSpace (A i)] {a : ∀ i, A i} {Y : Type v} [MetricSpace Y] [ProperSpace Y] {y : Y}
    {Y' : Type v'} [MetricSpace Y'] [ProperSpace Y'] (e : Y ≃ᵢ Y')
    (h : PointedGHConverges a y) : PointedGHConverges a (e y) := by
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hΨi, hΨ, hev⟩ := h
  refine exists_realization_transfer ?_
  refine ⟨Z, inferInstance, hc, hs, Ψi, Ψ ∘ e.symm, hΨi, hΨ.comp e.symm.isometry,
    fun ε hε R hR ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hev ε hε R hR
  refine ⟨i₀, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hi₀ i hi
  have himg : ∀ r : ℝ, (Ψ ∘ e.symm) '' closedBall (e y) r = Ψ '' closedBall y r := fun r ↦ by
    rw [Set.image_comp, e.symm.image_closedBall, e.symm_apply_apply]
  refine ⟨by simpa using h1, ?_, ?_⟩
  · rw [himg]; exact h2
  · rw [himg]; exact h3

/-- Universe-general form of `isTangentCone_euclidean_of_isometryEquiv`: if some tangent cone
`(C, o)` of `X` at `x'` (in any universe) is isometric to `𝔼 n`, then `(𝔼 n, 0)` is a tangent
cone at `x'`. -/
theorem isTangentCone_euclidean_of_isometryEquiv' {X : Type w} [MetricSpace X] [ProperSpace X]
    {x' : X} {n : ℕ} {C : Type v} [MetricSpace C] [ProperSpace C] {o : C}
    (h : IsTangentCone X x' C o) (e : C ≃ᵢ 𝔼 n) : IsTangentCone X x' (𝔼 n) 0 := by
  obtain ⟨r, hr, hr0, φ, hφ, hconv⟩ := h
  have := hconv.of_isometryEquiv' (e.trans (IsometryEquiv.addRight (-(e o))))
  exact ⟨r, hr, hr0, φ, hφ, by simpa using this⟩

end RicciGeometry
