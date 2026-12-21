module

public import RicciGeometry.Topology.DegreeLevel

/-!
# Arc parametrization of the level set at an interior time

`exists_param_interior`: at a point `(t₀, x₀)` of `levelSet u U a v z` with `0 < t₀ < 1` where
`(τ, ξ) ↦ Du(x₀) ξ - τ v` is onto, the implicit function theorem (in the chart at `x₀`) gives an
open-arc parametrization of a neighbourhood of `(t₀, x₀)` in the level set.
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

open Set Filter Function Module
open scoped Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

theorem exists_param_interior {u : M → 𝔼 n} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U) {a v z : 𝔼 n} {t₀ : ℝ} {x₀ : M}
    (hp : (t₀, x₀) ∈ levelSet u U a v z) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hreg : Surjective (fun q : ℝ × 𝔼 n => mderivE u x₀ q.2 - q.1 • v)) :
    ∃ γ₀ : ℝ → ℝ × M, IsLevelParam (levelSet u U a v z) (Ioo (-1) 1) γ₀ ∧ γ₀ 0 = (t₀, x₀) ∧
      ∀ θ ∈ Ioo (-1 : ℝ) 1, (γ₀ θ).1 ∈ Ioo (0 : ℝ) 1 := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀
  have hx₀s : x₀ ∈ φ.source := mem_extChartAt_source x₀
  set g := inChart u x₀
  set D := chartDomain n U x₀
  have hDo : IsOpen D := isOpen_chartDomain hU x₀
  have hg : ContDiffOn ℝ ∞ g D := contDiffOn_inChart hu x₀
  have hφx₀ : φ x₀ ∈ D := mem_chartDomain hx₀s hp.2.1
  have hgu : ∀ x ∈ φ.source, g (φ x) = u x := fun x hx => inChart_apply hx
  set G : ℝ × (𝔼 n) → 𝔼 n := fun P => g P.2 - (a + P.1 • v)
  set P₀ : ℝ × 𝔼 n := (t₀, φ x₀)
  set f' : ℝ × (𝔼 n) →L[ℝ] 𝔼 n := (fderiv ℝ g (φ x₀)).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n))
    - (ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).smulRight v
  have hstrict : HasStrictFDerivAt G f' P₀ := by
    have hcd : ContDiffAt ℝ ∞ g (φ x₀) := hg.contDiffAt (hDo.mem_nhds hφx₀)
    have h1 : HasStrictFDerivAt g (fderiv ℝ g (φ x₀)) (φ x₀) :=
      hcd.hasStrictFDerivAt (hcd.differentiableAt (by simp)).hasFDerivAt (by simp)
    have h2 := HasStrictFDerivAt.comp (g := g) P₀ (h1 : HasStrictFDerivAt g _ P₀.2)
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := P₀))
    have h3 : HasStrictFDerivAt (fun P : ℝ × 𝔼 n => a + P.1 • v)
        ((ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).smulRight v) P₀ :=
      ((ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).smulRight v).hasStrictFDerivAt.const_add a
    exact h2.sub h3
  have hsurj : Surjective f' := by
    have h := (surjective_mfderiv_sub_iff hU hu hx₀s hp.2.1 v).1 hreg
    intro y
    obtain ⟨q, hq⟩ := h y
    refine ⟨q, ?_⟩
    simp only [f', sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst']
    exact hq
  have hrange : f'.range = ⊤ := LinearMap.range_eq_top.2 (by exact hsurj)
  set Ψ := hstrict.implicitToOpenPartialHomeomorph G f' hrange
  have hΨfst : ∀ P, (Ψ P).1 = G P := fun P =>
    hstrict.implicitToOpenPartialHomeomorph_fst hrange P
  have hGP₀ : G P₀ = z := by
    simp only [G, P₀]
    rw [hgu x₀ hx₀s]
    exact hp.2.2
  have hker : finrank ℝ f'.ker = finrank ℝ ℝ := by
    have h := LinearMap.finrank_range_add_finrank_ker (f' : ℝ × (𝔼 n) →ₗ[ℝ] 𝔼 n)
    have hr : LinearMap.range (f' : ℝ × (𝔼 n) →ₗ[ℝ] 𝔼 n) = ⊤ := hrange
    rw [hr, finrank_top, Module.finrank_prod, Module.finrank_self] at h
    rw [Module.finrank_self]
    change finrank ℝ (LinearMap.ker (f' : ℝ × (𝔼 n) →ₗ[ℝ] 𝔼 n)) = 1
    omega
  let e₁ : ℝ ≃L[ℝ] f'.ker := ContinuousLinearEquiv.ofFinrankEq hker.symm
  let c : ℝ → (𝔼 n) × f'.ker := fun s => (z, e₁ s)
  have hc : Continuous c := continuous_const.prodMk e₁.continuous
  have hc0 : c 0 = Ψ P₀ := by
    simp only [c, map_zero]
    rw [hstrict.implicitToOpenPartialHomeomorph_self hrange, hGP₀]
  have hP₀s : P₀ ∈ Ψ.source := hstrict.mem_implicitToOpenPartialHomeomorph_source hrange
  have hc0t : c 0 ∈ Ψ.target := hc0 ▸ Ψ.map_source hP₀s
  have hβ0 : Ψ.symm (c 0) = P₀ := by rw [hc0, Ψ.left_inv hP₀s]
  -- choose the scale
  have hnhds : {s : ℝ | c s ∈ Ψ.target ∧ Ψ.symm (c s) ∈ Ioo (0 : ℝ) 1 ×ˢ D} ∈ 𝓝 (0 : ℝ) := by
    change c ⁻¹' Ψ.target ∩ (fun s => Ψ.symm (c s)) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ D) ∈ 𝓝 (0 : ℝ)
    refine inter_mem (hc.continuousAt.preimage_mem_nhds (Ψ.open_target.mem_nhds hc0t)) ?_
    have hcont : ContinuousAt (fun s => Ψ.symm (c s)) 0 :=
      (Ψ.continuousAt_symm hc0t).comp hc.continuousAt
    refine hcont.preimage_mem_nhds ((isOpen_Ioo.prod hDo).mem_nhds ?_)
    rw [hβ0]
    exact ⟨ht₀, hφx₀⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hnhds
  have hgood : ∀ θ ∈ Ioo (-1 : ℝ) 1,
      c (ε * θ) ∈ Ψ.target ∧ Ψ.symm (c (ε * θ)) ∈ Ioo (0 : ℝ) 1 ×ˢ D := by
    intro θ hθ
    refine hεs ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hε]
    have : |θ| < 1 := abs_lt.2 hθ
    nlinarith [abs_nonneg θ]
  set β : ℝ → ℝ × 𝔼 n := fun θ => Ψ.symm (c (ε * θ))
  set γ₀ : ℝ → ℝ × M := fun θ => ((β θ).1, φ.symm (β θ).2)
  have hβc : ContinuousOn β (Ioo (-1) 1) :=
    Ψ.continuousOn_symm.comp (hc.comp (continuous_const.mul continuous_id)).continuousOn
      fun θ hθ => (hgood θ hθ).1
  have hβD : ∀ θ ∈ Ioo (-1 : ℝ) 1, (β θ).2 ∈ D := fun θ hθ => (hgood θ hθ).2.2
  have hγc : ContinuousOn γ₀ (Ioo (-1) 1) :=
    hβc.fst.prodMk ((continuousOn_extChartAt_symm x₀).comp hβc.snd
      fun θ hθ => (hβD θ hθ).1)
  have hGβ : ∀ θ ∈ Ioo (-1 : ℝ) 1, G (β θ) = z := by
    intro θ hθ
    rw [← hΨfst, Ψ.right_inv (hgood θ hθ).1]
  have hmaps : MapsTo γ₀ (Ioo (-1) 1) (levelSet u U a v z) := by
    intro θ hθ
    refine ⟨Ioo_subset_Icc_self (hgood θ hθ).2.1, (hβD θ hθ).2, ?_⟩
    exact hGβ θ hθ
  refine ⟨γ₀, ⟨hγc, ?_, hmaps, ?_⟩, ?_, fun θ hθ => (hgood θ hθ).2.1⟩
  · -- injectivity
    intro θ₁ h₁ θ₂ h₂ he
    have hfst : (β θ₁).1 = (β θ₂).1 := by have := congrArg Prod.fst he; exact this
    have hsnd : (β θ₁).2 = (β θ₂).2 :=
      φ.symm.injOn (hβD θ₁ h₁).1 (hβD θ₂ h₂).1 (by have := congrArg Prod.snd he; exact this)
    have hβ : β θ₁ = β θ₂ := Prod.ext hfst hsnd
    have hcc : c (ε * θ₁) = c (ε * θ₂) :=
      Ψ.symm.injOn (hgood θ₁ h₁).1 (hgood θ₂ h₂).1 hβ
    have := e₁.injective (congrArg Prod.snd hcc)
    exact mul_left_cancel₀ hε.ne' this
  · -- open images
    intro V hV
    let Θf : ℝ × (𝔼 n) → ℝ := fun P => ε⁻¹ * e₁.symm (Ψ P).2
    have hΘc : ContinuousOn Θf Ψ.source :=
      continuous_const.continuousOn.mul
        (e₁.symm.continuous.comp_continuousOn Ψ.continuousOn.snd)
    set O₂ := (Ψ.source ∩ (Ioo (0 : ℝ) 1 ×ˢ D)) ∩ Θf ⁻¹' (V ∩ Ioo (-1) 1)
    have hO₂ : IsOpen O₂ :=
      (hΘc.mono inter_subset_left).isOpen_inter_preimage
        (Ψ.open_source.inter (isOpen_Ioo.prod hDo)) (hV.inter isOpen_Ioo)
    let ψ : ℝ × M → ℝ × 𝔼 n := fun p => (p.1, φ p.2)
    have hψc : ContinuousOn ψ (univ ×ˢ φ.source) :=
      continuous_fst.continuousOn.prodMk
        ((continuousOn_extChartAt x₀).comp continuous_snd.continuousOn fun p hp => hp.2)
    refine ⟨(univ ×ˢ φ.source) ∩ ψ ⁻¹' O₂,
      hψc.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_source x₀)) hO₂, ?_⟩
    ext ⟨t, x⟩
    constructor
    · rintro ⟨θ, ⟨hθV, hθ⟩, he⟩
      have hL := hmaps hθ
      rw [he] at hL
      refine ⟨hL, ?_⟩
      have hxe : x = φ.symm (β θ).2 := (congrArg Prod.snd he).symm
      have hte : t = (β θ).1 := (congrArg Prod.fst he).symm
      have hxs : x ∈ φ.source := hxe ▸ φ.map_target (hβD θ hθ).1
      have hψ : ψ (t, x) = β θ := by
        simp only [ψ]
        rw [hte, hxe, φ.right_inv (hβD θ hθ).1]
      refine ⟨⟨mem_univ _, hxs⟩, ?_⟩
      change ψ (t, x) ∈ O₂
      rw [hψ]
      refine ⟨⟨Ψ.map_target (hgood θ hθ).1, (hgood θ hθ).2⟩, ?_⟩
      change ε⁻¹ * e₁.symm (Ψ (Ψ.symm (c (ε * θ)))).2 ∈ V ∩ Ioo (-1) 1
      rw [Ψ.right_inv (hgood θ hθ).1]
      simp only [c, ContinuousLinearEquiv.symm_apply_apply]
      rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
      exact ⟨hθV, hθ⟩
    · rintro ⟨hL, ⟨-, hxs⟩, hO⟩
      change ψ (t, x) ∈ O₂ at hO
      obtain ⟨⟨hPs, -⟩, hΘ⟩ := hO
      set θ := Θf (ψ (t, x))
      refine ⟨θ, hΘ, ?_⟩
      have hGP : G (ψ (t, x)) = z := by
        simp only [G, ψ]
        rw [hgu x hxs]
        exact hL.2.2
      have hcθ : c (ε * θ) = Ψ (ψ (t, x)) := by
        simp only [c, θ, Θf]
        rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul,
          ContinuousLinearEquiv.apply_symm_apply]
        refine Prod.ext ?_ rfl
        rw [hΨfst, hGP]
      have hβθ : β θ = ψ (t, x) := by
        simp only [β]
        rw [hcθ, Ψ.left_inv hPs]
      simp only [γ₀, hβθ, ψ]
      rw [φ.left_inv hxs]
  · simp only [γ₀, β]
    rw [mul_zero, hβ0]
    exact Prod.ext rfl (φ.left_inv hx₀s)

end RicciGeometry
