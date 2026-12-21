module

public import RicciGeometry.Heat.SpaceTime
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import RicciGeometry.Analysis.LocalBarrierAux

/-!
# The chain rule along a space-time curve

For a space-time smooth `f : ℝ → M → ℝ`, a curve `τ ↦ (σ τ, γ τ)` with
`σ(τ) > 0` and `γ` differentiable:
`d/dτ f(σ τ, γ τ) = σ'(τ) ∂ₜf(σ τ, γ τ) + df_{σ τ}(γ τ)(γ'(τ))`.

* `hasDerivAt_spaceTime_comp`: the general chain rule (no Riemannian structure), the spatial part in
  terms of `mfderiv` of the slice;
* `hasDerivAt_spaceTime_comp_geodesic`: along the radial geodesic `γ(τ) = exp_x(τ v)` the spatial part
  is `⟪∇f_{σ τ}(γ τ), dExp_x(τ v) v⟫` (the velocity `γ'(τ)` is `dExp_x (τ • v) v`).

Route: the product `mfderiv` chain rule for `uncurry f` composed with `τ ↦ (σ τ, γ τ)`, then
`mfderiv_prod_eq_add_apply` to split the partials.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section General

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
/-- **Chain rule along a space-time curve.** -/
theorem hasDerivAt_spaceTime_comp {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ))
    {σ : ℝ → ℝ} {σ' τ : ℝ} (hσ : HasDerivAt σ σ' τ) (hσpos : 0 < σ τ)
    {γ : ℝ → M} {γ' : TangentSpace 𝓘(ℝ, ℝ) τ →L[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) (γ τ)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) γ τ γ') :
    HasDerivAt (fun τ' ↦ f (σ τ') (γ τ'))
      (σ' * deriv (fun s ↦ f s (γ τ)) (σ τ) +
        mvfderiv 𝓘(ℝ, 𝔼 n) (f (σ τ)) (γ τ) (γ' 1)) τ := by
  have hmem : ((σ τ, γ τ) : ℝ × M) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set M) := ⟨hσpos, trivial⟩
  have hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) (uncurry f) (σ τ, γ τ) :=
    ((hf _ hmem).contMDiffAt (prod_mem_nhds (Ioi_mem_nhds hσpos) univ_mem)).mdifferentiableAt
      (by simp)
  have hσm : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ τ ((1 : ℝ →L[ℝ] ℝ).smulRight σ') :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hσ.hasFDerivAt
  have hΦ := hσm.prodMk hγ
  have hc := hF.hasMFDerivAt.comp τ hΦ
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℝ →L[ℝ] ℝ, HasFDerivAt (fun τ' ↦ f (σ τ') (γ τ')) L τ ∧
      L 1 = σ' * deriv (fun s ↦ f s (γ τ)) (σ τ) +
        mvfderiv 𝓘(ℝ, 𝔼 n) (f (σ τ)) (γ τ) (γ' 1) := by
    refine ⟨_, hasMFDerivAt_iff_hasFDerivAt.mp hc, ?_⟩
    have hsplit := mfderiv_prod_eq_add_apply
      (v := ((σ', γ' 1) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) (σ τ, γ τ))) hF
    have hT : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ ↦ f z (γ τ)) (σ τ) σ' =
        σ' * deriv (fun s ↦ f s (γ τ)) (σ τ) := by
      rw [mfderiv_eq_fderiv]
      have h2 : (σ' : ℝ) = σ' • (1 : ℝ) := by simp
      show fderiv ℝ (fun z ↦ f z (γ τ)) (σ τ) σ' = _
      rw [h2, map_smul, fderiv_apply_one_eq_deriv]
      simp
    have hB : (((1 : ℝ →L[ℝ] ℝ).smulRight σ').prod γ') 1 =
        ((σ', γ' 1) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) (σ τ, γ τ)) :=
      Prod.ext (by show ((1 : ℝ →L[ℝ] ℝ) 1) • σ' = σ'; simp) rfl
    refine Eq.trans (congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ, ℝ) (uncurry f)
      (σ τ, γ τ)) hB) (hsplit.trans ?_)
    exact congrArg₂ (· + ·) hT rfl
  exact hL1.hasDerivAt.congr_deriv hL2

end General

section Geodesic

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Chain rule along `τ ↦ (σ τ, exp_x(τ v))`**: the spatial part is `⟪∇f_{σ τ}, γ'(τ)⟫` with
`γ'(τ) = dExp_x(τ v) v`. -/
theorem hasDerivAt_spaceTime_comp_geodesic {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ))
    {σ : ℝ → ℝ} {σ' τ : ℝ} (hσ : HasDerivAt σ σ' τ) (hσpos : 0 < σ τ)
    {x : M} {v : 𝔼 n} (hdom : τ ∈ geodesicDomain x v) :
    HasDerivAt (fun τ' ↦ f (σ τ') (expMap (E := 𝔼 n) x (τ' • v : 𝔼 n)))
      (σ' * deriv (fun s ↦ f s (expMap (E := 𝔼 n) x (τ • v : 𝔼 n))) (σ τ) +
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) x (τ • v : 𝔼 n))) _
          (rgrad (E := 𝔼 n) (f (σ τ)) (expMap (E := 𝔼 n) x (τ • v : 𝔼 n)))
          (dExp x (τ • v) v)) τ := by
  have hγ := hasMFDerivAt_expMap_smul (p := x) (u := v) (t := τ) hdom
  have h := hasDerivAt_spaceTime_comp hf hσ hσpos hγ
  rw [inner_rgrad]
  refine h.congr_deriv ?_
  congr 2
  show ((1 : ℝ →L[ℝ] ℝ) 1) • dExp x (τ • v) v = _
  simp

end Geodesic

end RicciGeometry
