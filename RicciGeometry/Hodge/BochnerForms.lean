module

public import RicciGeometry.Forms.Adjoint
public import RicciGeometry.Forms.Prop47
public import IntermediateCurvature.PDE.Dirichlet2
public import IntermediateCurvature.Splitting.Hessian
public import IntermediateCurvature.Analysis.Green

/-!
# Integrated Proposition 4.7: the Bochner technique for forms

Let `M` be a closed manifold modelled on
`𝔼 n` with Riemannian volume `μ`, and `ω` a smooth `p`-form with `Δ_H ω = 0`.

* `formCov_eq_zero_of_covNormSq_eq_zero`: `|∇ω|²(x) = 0` iff `∇_v ω(x) = 0` for all `v`.
* `bochner_forms_nonneg`: if `⟨R_p ω, ω⟩ ≥ 0` everywhere then `|∇ω|² = 0` and `⟨R_p ω, ω⟩ = 0`
  everywhere (integrate `½ Δ|ω|² = |∇ω|² - ⟨Δ_H ω, ω⟩ + ⟨R_p ω, ω⟩`, using `∫ Δ f = 0`).
* `bochner_forms_pos`: if `⟨R_p a, a⟩ > 0` for every nonzero covector `a`, then `ω = 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume rdiv rlap)

universe u

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

theorem covNormSq_nonneg {p : ℕ} (om : Form E M p) (x : M) : 0 ≤ covNormSq om x :=
  Finset.sum_nonneg fun _ _ ↦ formInner_self_nonneg _

theorem formInner_zero_right_aux {p : ℕ} {x : M} (β : FormAt E p x) :
    formInner β (0 : FormAt E p x) = 0 := by
  rw [formInner_comm]; exact formInner_zero_left' β

/-- `|∇ω|²(x) = 0` iff `∇_v ω(x) = 0` for all `v`. -/
theorem formCov_eq_zero_of_covNormSq_eq_zero {p : ℕ} (om : Form E M p) (x : M)
    (h : covNormSq om x = 0) (v : TangentSpace 𝓘(ℝ, E) x) : formCov om x v = 0 := by
  have hi : ∀ i, formCov om x (onb x i) = 0 := fun i ↦
    formInner_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ formInner_self_nonneg _).1 h i
        (Finset.mem_univ i))
  have h0 : formCov om x (0 : TangentSpace 𝓘(ℝ, E) x) = 0 := by
    have := formCov_smul_dir om x 0 (0 : TangentSpace 𝓘(ℝ, E) x)
    rwa [zero_smul, zero_smul] at this
  rw [← (onb x).sum_repr' v]
  refine Finset.sum_induction _ (fun w ↦ formCov om x w = 0)
    (fun a b ha hb ↦ by rw [formCov_add_dir, ha, hb, add_zero]) h0 fun i _ ↦ ?_
  rw [formCov_smul_dir, hi i, smul_zero]

theorem covNormSq_eq_zero_iff {p : ℕ} (om : Form E M p) (x : M) :
    covNormSq om x = 0 ↔ ∀ v, formCov om x v = 0 :=
  ⟨formCov_eq_zero_of_covNormSq_eq_zero om x, fun h ↦
    Finset.sum_eq_zero fun i _ ↦ by rw [h (onb x i)]; exact formInner_zero_right_aux _⟩

end Generic

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

/-- **Integrated Proposition 4.7** (Bochner technique for forms).  On a closed manifold, for a
harmonic smooth form `ω` (`Δ_H ω = 0`) with `⟨R_p ω, ω⟩ ≥ 0` everywhere: `|∇ω|² = 0` and
`⟨R_p ω, ω⟩ = 0` everywhere. -/
theorem bochner_forms_nonneg (hμ : IsRiemannianVolume n M μ) {p : ℕ} (om : Form (𝔼 n) M p)
    (hs : IsSmoothForm om) (hh : hodgeLap p om = 0)
    (hR : ∀ x, 0 ≤ formInner (weitz p (om x)) (om x)) :
    (∀ x, covNormSq om x = 0 ∧ formInner (weitz p (om x)) (om x) = 0) := by
  have := IntermediateCurvature.PDE.isOpenPosMeasure_of_isRiemannianVolume hμ
  have hf2 : CMDiff 2 (fun z ↦ formInner (om z) (om z)) := contMDiff_two_formInner_self hs
  have hc : Continuous (rlap (𝔼 n) (fun z ↦ formInner (om z) (om z))) :=
    IntermediateCurvature.continuous_rlap hf2
  have hint : ∫ z, rlap (𝔼 n) (fun z ↦ formInner (om z) (om z)) z ∂μ = 0 :=
    IntermediateCurvature.integral_rlap_eq_zero hμ hf2 (HasCompactSupport.of_compactSpace _)
  have hg : ∀ x, (1 / 2 : ℝ) * rlap (𝔼 n) (fun z ↦ formInner (om z) (om z)) x =
      covNormSq om x + formInner (weitz p (om x)) (om x) := fun x ↦ by
    rw [half_rlap_formInner_self om hs x, hh]
    have : formInner ((0 : Form (𝔼 n) M p) x) (om x) = 0 := formInner_zero_left' _
    rw [this]; ring
  have hnn : ∀ x, 0 ≤ (1 / 2 : ℝ) * rlap (𝔼 n) (fun z ↦ formInner (om z) (om z)) x :=
    fun x ↦ by rw [hg]; exact add_nonneg (covNormSq_nonneg om x) (hR x)
  have hcont : Continuous fun x ↦ (1 / 2 : ℝ) *
      rlap (𝔼 n) (fun z ↦ formInner (om z) (om z)) x := continuous_const.mul hc
  have hint2 : ∫ z, (1 / 2 : ℝ) * rlap (𝔼 n) (fun z ↦ formInner (om z) (om z)) z ∂μ = 0 := by
    rw [integral_const_mul, hint, mul_zero]
  have hI : Integrable (fun x ↦ (1 / 2 : ℝ) *
      rlap (𝔼 n) (fun z ↦ formInner (om z) (om z)) x) μ := by
    have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hI).1 hint2
  have hzero : ∀ x, (1 / 2 : ℝ) * rlap (𝔼 n) (fun z ↦ formInner (om z) (om z)) x = 0 := fun x ↦
    congrFun ((hcont.ae_eq_iff_eq μ continuous_const).1 hae) x
  intro x
  have h1 := hg x
  rw [hzero x] at h1
  have a := covNormSq_nonneg om x
  have b := hR x
  exact ⟨by linarith, by linarith⟩

/-- Vanishing for strictly positive curvature term: a harmonic smooth form is zero. -/
theorem bochner_forms_pos (hμ : IsRiemannianVolume n M μ) {p : ℕ} (om : Form (𝔼 n) M p)
    (hs : IsSmoothForm om) (hh : hodgeLap p om = 0)
    (hpos : ∀ (x : M) (a : FormAt (𝔼 n) p x), a ≠ 0 → 0 < formInner (weitz p a) a) :
    om = 0 := by
  have hR : ∀ x, 0 ≤ formInner (weitz p (om x)) (om x) := fun x ↦ by
    by_cases h0 : om x = 0
    · rw [h0]; exact (formInner_zero_right_aux _).ge
    · exact (hpos x _ h0).le
  funext x
  by_contra hx
  have := (bochner_forms_nonneg hμ om hs hh hR x).2
  exact (hpos x _ hx).ne' this

end RicciGeometry
