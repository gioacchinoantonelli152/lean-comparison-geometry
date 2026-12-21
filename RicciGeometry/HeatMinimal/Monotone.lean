module

public import RicciGeometry.HeatMinimal.ComparisonMain

/-!
# Domain monotonicity of the Dirichlet heat kernel

`hmHeatKer_mono`: for precompact open `U`, `U'` with `closure U ⊆ U'`,
`p_U(x, y, t) ≤ p_{U'}(x, y, t)` for all `x, y` and `t > 0`.

Off `U × U` the left side vanishes and the right side is nonnegative (`hmHeatKer_nonneg`). On `U × U`
it is the comparison theorem (`hmHeatKer_le_of_solution`) with `W = U'` and
`h = p_{U'}(·, y, ·)`: smooth (`hmHeatKer_smooth`), nonnegative, a solution of the heat equation on
`U'` (`hmHeatKer_heat`), with initial value `δ_y` against test functions on `U ⊆ U'`
(`hmHeatKer_initial`).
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

/-- Slicing a jointly smooth function of `(x, y, t)` at a fixed `y`. -/
theorem hm_contMDiffOn_slice_snd {F : M → M → ℝ → ℝ} {A B : Set M} {y : M} (hy : y ∈ B)
    (hF : ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ F q.1.1 q.1.2 q.2) ((A ×ˢ B) ×ˢ Ioi 0)) :
    ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ F q.1 y q.2)
      (A ×ˢ Ioi 0) := by
  have hg : ContMDiff (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : M × ℝ ↦ ((q.1, y), q.2)) :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  exact hF.comp hg.contMDiffOn fun q hq ↦ ⟨⟨hq.1, hy⟩, hq.2⟩

variable [ConnectedSpace M] [SigmaCompactSpace M]

/-- **Domain monotonicity**: `p_U ≤ p_{U'}` when `closure U ⊆ U'`. -/
theorem hmHeatKer_mono (hμ : IsRiemannianVolume n M μ) {U U' : Set M} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hU' : IsOpen U') (hU'c : IsCompact (closure U'))
    (hUU' : closure U ⊆ U') :
    ∀ x y t, 0 < t → hmHeatKer hμ U x y t ≤ hmHeatKer hμ U' x y t := by
  intro x y t ht
  by_cases hxy : x ∈ U ∧ y ∈ U
  · obtain ⟨hx, hy⟩ := hxy
    have hsub : U ⊆ U' := subset_closure.trans hUU'
    refine hmHeatKer_le_of_solution hμ hU hUc hU' hUU' hy (h := fun z s ↦ hmHeatKer hμ U' z y s)
      (hm_contMDiffOn_slice_snd (hsub hy) (hmHeatKer_smooth hμ hU' hU'c))
      (fun z _ s _ ↦ hmHeatKer_nonneg hμ hU' hU'c z y s)
      (fun z hz s hs ↦ hmHeatKer_heat hμ hU' hU'c hz y hs)
      (fun φ hφ ↦ hmHeatKer_initial hμ hU' hU'c (hsub hy) ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩)
      x hx t ht
  · rw [hmHeatKer_eq_zero hμ fun h ↦ hxy ⟨h.1, h.2.1⟩]
    exact hmHeatKer_nonneg hμ hU' hU'c x y t

end RicciGeometry
