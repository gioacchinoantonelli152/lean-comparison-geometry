module

public import RicciGeometry.BV.Defs

/-!
# `|Df|(A)` depends on `f|_A` only

Admissibility of an approximation `u` of `f` on `A` (Definition 6.8) involves integrals over compact subsets of
`A` only, hence `IsLipApprox μ f A u ↔ IsLipApprox μ g A u` when `f = g` on `A`, and `tvOpen n μ f A = tvOpen n μ g A`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {M : Type u} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {A : Set M}

/-- The admissibility of an approximation depends on `f|_A` only. -/
theorem isLipApprox_congr_of_eqOn {f g : M → ℝ} (h : EqOn f g A) {u : ℕ → M → ℝ} :
    IsLipApprox μ f A u ↔ IsLipApprox μ g A u := by
  have key : ∀ {f g : M → ℝ}, EqOn f g A → IsLipApprox μ f A u → IsLipApprox μ g A u :=
    fun {f g} h hu ↦ ⟨hu.1, fun K hKA hK ↦ by
      have := hu.2 K hKA hK
      refine this.congr fun k ↦ ?_
      exact setLIntegral_congr_fun hK.measurableSet fun x hx ↦ by rw [h (hKA hx)]⟩
  exact ⟨key h, key h.symm⟩

variable (n : ℕ) [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **`|Df|(A)` depends on `f|_A` only.** -/
theorem tvOpen_congr_of_eqOn {f g : M → ℝ} (h : EqOn f g A) : tvOpen n μ f A = tvOpen n μ g A := by
  unfold tvOpen
  refine iInf_congr fun u ↦ ?_
  simp only [isLipApprox_congr_of_eqOn h]

end RicciGeometry
