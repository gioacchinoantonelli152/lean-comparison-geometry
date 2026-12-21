module

public import RicciGeometry.Forms.Adjoint
public import IntermediateCurvature.PDE.Dirichlet2
public import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Uniqueness of the adjoint `δ` of `d`

* `IsSmoothForm.smul_fun`: a smooth function times a smooth form is a smooth form;
* `eq_zero_of_integral_formInner_eq_zero`: **fundamental lemma for forms** — a smooth form
  `g` with `∫ ⟨η, g⟩ dμ = 0` for every smooth compactly supported `η` vanishes (bump function at a
  point where `g ≠ 0`; the Riemannian volume charges nonempty open sets);
* `codiff_unique`: an operator whose value `δ' ω` is smooth and satisfies the adjointness
  identity against every compactly supported smooth `η` coincides with `δω`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume)

universe u

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A smooth function times a smooth form is a smooth form. -/
theorem IsSmoothForm.smul_fun {p : ℕ} {om : Form E M p} (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (h : IsSmoothForm om) :
    IsSmoothForm (fun z ↦ f z • om z) := fun x ↦ by
  have hfs : ContDiffOn ℝ ∞ (fun y ↦ f ((extChartAt 𝓘(ℝ, E) x).symm y))
      (extChartAt 𝓘(ℝ, E) x).target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  refine (hfs.smul (h x)).congr fun y hy ↦ ?_
  ext m
  rfl

end Generic

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] {μ : Measure M}

/-- **Fundamental lemma for forms.** A smooth form `g` orthogonal in `L²(μ)` to every smooth
compactly supported form vanishes. -/
theorem eq_zero_of_integral_formInner_eq_zero (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (g : Form (𝔼 n) M p) (hg : IsSmoothForm g)
    (h0 : ∀ eta : Form (𝔼 n) M p, IsSmoothForm eta → HasCompactSupportForm eta →
      ∫ x, formInner (eta x) (g x) ∂μ = 0) : g = 0 := by
  by_contra hne
  obtain ⟨c, hc⟩ : ∃ c, g c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := IntermediateCurvature.PDE.isOpenPosMeasure_of_isRiemannianVolume hμ
  set f : SmoothBumpFunction 𝓘(ℝ, 𝔼 n) c := Classical.arbitrary _ with hfdef
  have hfs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f := f.contMDiff
  set eta : Form (𝔼 n) M p := fun z ↦ f z • g z with heta
  have hetas : IsSmoothForm eta := IsSmoothForm.smul_fun f hfs hg
  have hK : HasCompactSupport f := f.hasCompactSupport
  have hz : ∀ z ∉ tsupport f, f z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have hetac : HasCompactSupportForm eta := ⟨tsupport f, hK, fun z hz' ↦ by
    show f z • g z = 0
    rw [hz z hz', zero_smul]⟩
  have hF : ∀ z, formInner (eta z) (g z) = f z * formInner (g z) (g z) := fun z ↦
    formInner_smul_left _ _ _
  have hFc : Continuous fun z ↦ formInner (eta z) (g z) := continuous_formInner hetas hg
  have hFnn : 0 ≤ fun z ↦ formInner (eta z) (g z) := fun z ↦ by
    show 0 ≤ formInner (eta z) (g z)
    rw [hF]
    exact mul_nonneg f.nonneg (formInner_self_nonneg _)
  have hFi : Integrable (fun z ↦ formInner (eta z) (g z)) μ :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun z hz' ↦ by
      rw [hF, hz z hz', zero_mul])
  have hae := (integral_eq_zero_iff_of_nonneg hFnn hFi).1 (h0 eta hetas hetac)
  have hzero := (Continuous.ae_eq_iff_eq μ hFc continuous_const).1 hae
  have := congrFun hzero c
  rw [hF, f.eq_one, one_mul] at this
  exact hc (formInner_self_eq_zero.1 this)

/-- **S5'.** Uniqueness of the adjoint: if `δ' ω` is smooth and
`∫ ⟨dη, ω⟩ = ∫ ⟨η, δ' ω⟩` for every smooth compactly supported `η`, then `δ' ω = δω`. -/
theorem codiff_unique (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (δ' : Form (𝔼 n) M (p + 1) → Form (𝔼 n) M p) (om : Form (𝔼 n) M (p + 1))
    (hom : IsSmoothForm om) (hδ' : IsSmoothForm (δ' om))
    (hadj : ∀ eta : Form (𝔼 n) M p, IsSmoothForm eta → HasCompactSupportForm eta →
      ∫ x, formInner (formD eta x) (om x) ∂μ = ∫ x, formInner (eta x) (δ' om x) ∂μ) :
    δ' om = codiff om := by
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  refine sub_eq_zero.1 (eq_zero_of_integral_formInner_eq_zero hμ _
    (hδ'.sub (isSmoothForm_codiff hom)) fun eta heta hc ↦ ?_)
  obtain ⟨K, hKc, hK0⟩ := hc
  obtain ⟨_, hB, e⟩ := adjoint_aux hμ om eta hom heta ⟨K, hKc, hK0⟩
  have hC : Integrable (fun x ↦ formInner (eta x) (δ' om x)) μ :=
    (continuous_formInner heta hδ').integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKc fun z hz ↦ by
        rw [hK0 z hz]
        exact formInner_zero_left' _)
  have hsub : (fun x ↦ formInner (eta x) ((δ' om - codiff om) x)) =
      fun x ↦ formInner (eta x) (δ' om x) - formInner (eta x) (codiff om x) :=
    funext fun x ↦ formInner_sub_right _ _ _
  rw [hsub, integral_sub hC hB, ← hadj eta heta ⟨K, hKc, hK0⟩, e, sub_self]

end RicciGeometry
