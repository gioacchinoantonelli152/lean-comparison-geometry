module

public import RicciGeometry.BV.SobolevIsoperimetricForward
public import RicciGeometry.BV.SobolevIsoperimetricBackward

/-!
# Exercise 15.11: the Sobolev inequality is equivalent to the isoperimetric inequality

Lecture notes, Lecture 15, Exercise 15.11. For a connected Riemannian manifold `M` (no curvature
assumption, no completeness) with Riemannian volume `μ`, `n ≥ 2` and `C > 0`:

`(∫ |f|^{n/(n-1)})^{(n-1)/n} ≤ C ∫ |∇f|` for all `f ∈ C_c^∞(M)`
  `⟺`  `P(E) ≥ C⁻¹ |E|^{(n-1)/n}` for all `E ⋐ M` of finite perimeter,

i.e. the two constants `C` and `C̃` of the printed exercise are related by `C̃ = C⁻¹`
(convention: `hC : 0 < C` is implicit in the print, "E ⋐ M" is `IsCompact (closure E)`).
The two directions are `isoperimetric_of_sobolev` and `sobolev_of_isoperimetric`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle IntermediateCurvature
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Exercise 15.11** (lecture notes, Lecture 15): the Sobolev inequality with constant `C` for
`C_c^∞(M)` is equivalent to the isoperimetric inequality with constant `C⁻¹` for sets `E ⋐ M` of
finite perimeter. -/
theorem sobolev_iff_isoperimetric [ConnectedSpace M] (hn : 2 ≤ n) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {C : ℝ} (hC : 0 < C) :
    (∀ f : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∫ x, |f x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
          C * ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ) ↔
      (∀ E : Set M, HasFinitePerimeter n μ E → IsCompact (closure E) →
        C⁻¹ * μ.real E ^ (((n : ℝ) - 1) / n) ≤ (perimeter n μ E).toReal) :=
  ⟨isoperimetric_of_sobolev hn hμ hC, sobolev_of_isoperimetric hn hμ hC⟩

end RicciGeometry
