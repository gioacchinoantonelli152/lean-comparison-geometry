module

public import RicciGeometry.Forms.Adjoint
public import RicciGeometry.Forms.Lemma44
public import RicciGeometry.Forms.Weitzenbock
public import RicciGeometry.Hodge.BochnerForms

/-!
# Polarized integrated Weitzenböck formula on closed manifolds (Gårding, first half)

On a closed manifold `M`
modelled on `𝔼 n`, for smooth `p`-forms `β, φ` (with `⟨∇β, ∇φ⟩ = Σ_i ⟨∇_{e_i} β, ∇_{e_i} φ⟩`):

* `integral_formD_codiff_inner_succ` (degree `p + 1`):
  `∫ (⟨dβ, dφ⟩ + ⟨δβ, δφ⟩) = ∫ ⟨∇β, ∇φ⟩ + ∫ ⟨R_{p+1} β, φ⟩`;
* `integral_formD_inner_zero` (degree `0`): `∫ ⟨dβ, dφ⟩ = ∫ ⟨∇β, ∇φ⟩` (`R_0 = 0`);
* diagonal versions with `covNormSq`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume)

universe u

set_option linter.unusedSectionVars false

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The pairing `⟨∇β, ∇φ⟩(x) = Σ_i ⟨∇_{e_i} β, ∇_{e_i} φ⟩`, `(e_i)` orthonormal in `T_xM`. -/
def covInner {p : ℕ} (β φ : Form E M p) (x : M) : ℝ :=
  ∑ i, formInner (formCov β x (onb x i)) (formCov φ x (onb x i))

theorem covInner_self {p : ℕ} (β : Form E M p) : covInner β β = covNormSq β := rfl

theorem covInner_comm {p : ℕ} (β φ : Form E M p) (x : M) : covInner β φ x = covInner φ β x :=
  Finset.sum_congr rfl fun _ _ ↦ formInner_comm _ _

theorem covInner_eq_tensorPair {p : ℕ} (β φ : Form E M p) :
    covInner β φ = tensorPair (covTensor β) (covTensor φ) := rfl

theorem covPair_covTensor_eq {p : ℕ} (φ β : Form E M p) (x : M) :
    covPair φ (covTensor β) x = covInner φ β x := rfl

theorem continuous_covInner {p : ℕ} {β φ : Form E M p} (hβ : IsSmoothForm β)
    (hφ : IsSmoothForm φ) : Continuous (covInner β φ) := by
  rw [covInner_eq_tensorPair]
  exact continuous_tensorPair (isSmoothTensor_covTensor hβ) (isSmoothTensor_covTensor hφ)

theorem hasCompactSupportForm_of_compactSpace' [CompactSpace M] {p : ℕ} (om : Form E M p) :
    HasCompactSupportForm om :=
  ⟨univ, isCompact_univ, fun _ hz ↦ absurd (mem_univ _) hz⟩

end Generic

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

theorem covPair_sub_rdiv {p : ℕ} (β φ : Form (𝔼 n) M p) (hβ : IsSmoothForm β)
    (hφ : IsSmoothForm φ) (x : M) :
    formInner (roughLap β x) (φ x) =
      covInner β φ x - IntermediateCurvature.rdiv (tenField φ (covTensor β)) x := by
  have h := rdiv_tenField hφ (isSmoothTensor_covTensor hβ) x
  have h2 : formInner (φ x) (nablaStar (covTensor β) x) = formInner (roughLap β x) (φ x) := by
    rw [formInner_comm, roughLap_eq_nablaStar]
  rw [covPair_covTensor_eq, h2] at h
  rw [covInner_comm]
  linarith

/-- `⟨∇*∇ β, φ⟩` is integrable on a closed manifold. -/
theorem integrable_roughLap_inner (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (β φ : Form (𝔼 n) M p) (hβ : IsSmoothForm β) (hφ : IsSmoothForm φ) :
    Integrable (fun x ↦ formInner (roughLap β x) (φ x)) μ := by
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hVc : CMDiff 1 (T% (tenField φ (covTensor β))) := fun z ↦
    contMDiffAt_tenField hφ (isSmoothTensor_covTensor hβ) z
  have hc : Continuous fun x ↦ covInner β φ x - IntermediateCurvature.rdiv
      (tenField φ (covTensor β)) x :=
    (continuous_covInner hβ hφ).sub (IntermediateCurvature.continuous_rdiv hVc)
  refine (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
    (Eventually.of_forall fun x ↦ (covPair_sub_rdiv β φ hβ hφ x).symm)

/-- `∫ ⟨∇*∇ β, φ⟩ = ∫ ⟨∇β, ∇φ⟩` on a closed manifold. -/
theorem integral_roughLap_inner (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (β φ : Form (𝔼 n) M p) (hβ : IsSmoothForm β) (hφ : IsSmoothForm φ) :
    ∫ x, formInner (roughLap β x) (φ x) ∂μ = ∫ x, covInner β φ x ∂μ := by
  have h := integral_covPair hμ φ (covTensor β) hφ (isSmoothTensor_covTensor hβ)
    (hasCompactSupportForm_of_compactSpace' φ)
  have h1 : ∫ x, covPair φ (covTensor β) x ∂μ = ∫ x, covInner β φ x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [covPair_covTensor_eq, covInner_comm])
  rw [h1] at h
  rw [h]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    show formInner (roughLap β x) (φ x) = formInner (φ x) (nablaStar (covTensor β) x)
    rw [formInner_comm, roughLap_eq_nablaStar])

/-- `⟨R_{p+1} β, φ⟩` is integrable on a closed manifold (smooth `β`, `φ`). -/
theorem integrable_weitz_inner_succ (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (β φ : Form (𝔼 n) M (p + 1)) (hβ : IsSmoothForm β) (hφ : IsSmoothForm φ) :
    Integrable (fun x ↦ formInner (weitz (p + 1) (β x)) (φ x)) μ := by
  obtain ⟨hA1, -, -⟩ := adjoint_aux hμ φ (codiff β) hφ (isSmoothForm_codiff hβ)
    (hasCompactSupportForm_of_compactSpace' _)
  obtain ⟨-, hB2, -⟩ := adjoint_aux hμ (formD β) φ (isSmoothForm_formD hβ) hφ
    (hasCompactSupportForm_of_compactSpace' _)
  have hB2' : Integrable (fun x ↦ formInner (codiff (formD β) x) (φ x)) μ :=
    hB2.congr (Eventually.of_forall fun x ↦ formInner_comm _ _)
  have hpt : ∀ x, formInner (hodgeLap (p + 1) β x) (φ x) =
      formInner (formD (codiff β) x) (φ x) + formInner (codiff (formD β) x) (φ x) :=
    fun x ↦ formInner_add_left _ _ _
  have hΔ : Integrable (fun x ↦ formInner (hodgeLap (p + 1) β x) (φ x)) μ := by
    simp_rw [hpt]; exact hA1.add hB2'
  have hR := integrable_roughLap_inner hμ β φ hβ hφ
  refine (hΔ.sub hR).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.sub_apply]
  rw [hodgeLap_eq_roughLap_add_weitz β hβ x, formInner_add_left]; ring

/-- **Polarized integrated Weitzenböck formula**, degree `p + 1`: on a closed manifold, for smooth
`(p+1)`-forms `β, φ`,
`∫ (⟨dβ, dφ⟩ + ⟨δβ, δφ⟩) = ∫ ⟨∇β, ∇φ⟩ + ∫ ⟨R_{p+1} β, φ⟩`. -/
theorem integral_formD_codiff_inner_succ (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (β φ : Form (𝔼 n) M (p + 1)) (hβ : IsSmoothForm β) (hφ : IsSmoothForm φ) :
    ∫ x, (formInner (formD β x) (formD φ x) + formInner (codiff β x) (codiff φ x)) ∂μ =
      ∫ x, covInner β φ x ∂μ + ∫ x, formInner (weitz (p + 1) (β x)) (φ x) ∂μ := by
  obtain ⟨hA1, hB1, e1⟩ := adjoint_aux hμ φ (codiff β) hφ (isSmoothForm_codiff hβ)
    (hasCompactSupportForm_of_compactSpace' _)
  obtain ⟨hA2, hB2, e2⟩ := adjoint_aux hμ (formD β) φ (isSmoothForm_formD hβ) hφ
    (hasCompactSupportForm_of_compactSpace' _)
  have hB2' : Integrable (fun x ↦ formInner (codiff (formD β) x) (φ x)) μ :=
    hB2.congr (Eventually.of_forall fun x ↦ formInner_comm _ _)
  have hA2' : Integrable (fun x ↦ formInner (formD β x) (formD φ x)) μ :=
    hA2.congr (Eventually.of_forall fun x ↦ formInner_comm _ _)
  have e2' : ∫ x, formInner (codiff (formD β) x) (φ x) ∂μ =
      ∫ x, formInner (formD β x) (formD φ x) ∂μ := by
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ formInner_comm (codiff (formD β) x) (φ x)),
      ← e2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ formInner_comm _ _)
  have hpt : ∀ x, formInner (hodgeLap (p + 1) β x) (φ x) =
      formInner (formD (codiff β) x) (φ x) + formInner (codiff (formD β) x) (φ x) :=
    fun x ↦ formInner_add_left _ _ _
  have hΔint : ∫ x, formInner (hodgeLap (p + 1) β x) (φ x) ∂μ =
      ∫ x, (formInner (formD β x) (formD φ x) + formInner (codiff β x) (codiff φ x)) ∂μ := by
    simp_rw [hpt]
    rw [integral_add hA1 hB2', e1, e2', integral_add hA2' hB1]; ring
  have hR := integrable_roughLap_inner hμ β φ hβ hφ
  have hW := integrable_weitz_inner_succ hμ β φ hβ hφ
  have hpt2 : ∀ x, formInner (hodgeLap (p + 1) β x) (φ x) =
      formInner (roughLap β x) (φ x) + formInner (weitz (p + 1) (β x)) (φ x) := fun x ↦ by
    rw [hodgeLap_eq_roughLap_add_weitz β hβ x, formInner_add_left]
  rw [← hΔint]
  simp_rw [hpt2]
  rw [integral_add hR hW, integral_roughLap_inner hμ β φ hβ hφ]

/-- Degree `0`: for smooth functions `β, φ` on a closed manifold,
`∫ ⟨dβ, dφ⟩ = ∫ ⟨∇β, ∇φ⟩` (`R_0 = 0`, no `δ` term). -/
theorem integral_formD_inner_zero (hμ : IsRiemannianVolume n M μ)
    (β φ : Form (𝔼 n) M 0) (hβ : IsSmoothForm β) (hφ : IsSmoothForm φ) :
    ∫ x, formInner (formD β x) (formD φ x) ∂μ = ∫ x, covInner β φ x ∂μ := by
  obtain ⟨hA2, hB2, e2⟩ := adjoint_aux hμ (formD β) φ (isSmoothForm_formD hβ) hφ
    (hasCompactSupportForm_of_compactSpace' _)
  have hR := integrable_roughLap_inner hμ β φ hβ hφ
  have e3 : ∫ x, formInner (roughLap β x) (φ x) ∂μ =
      ∫ x, formInner (formD β x) (formD φ x) ∂μ := by
    have hpt : ∀ x, formInner (roughLap β x) (φ x) = formInner (codiff (formD β) x) (φ x) := by
      intro x
      have := hodgeLap_eq_roughLap_add_weitz β hβ x
      have h0 : weitz 0 (β x) = 0 := rfl
      rw [h0, add_zero] at this
      rw [← this]; rfl
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_congr_ae (Eventually.of_forall fun x ↦
        formInner_comm (codiff (formD β) x) (φ x)), ← e2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ formInner_comm _ _)
  rw [← e3, integral_roughLap_inner hμ β φ hβ hφ]

/-- Diagonal case, degree `p + 1`: `∫ (|dβ|² + |δβ|²) = ∫ |∇β|² + ∫ ⟨R_{p+1} β, β⟩`. -/
theorem integral_integrated_weitzenbock_succ (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (β : Form (𝔼 n) M (p + 1)) (hβ : IsSmoothForm β) :
    ∫ x, (formInner (formD β x) (formD β x) + formInner (codiff β x) (codiff β x)) ∂μ =
      ∫ x, covNormSq β x ∂μ + ∫ x, formInner (weitz (p + 1) (β x)) (β x) ∂μ :=
  integral_formD_codiff_inner_succ hμ β β hβ hβ

/-- Diagonal case, degree `0`: `∫ |dβ|² = ∫ |∇β|²`. -/
theorem integral_integrated_weitzenbock_zero (hμ : IsRiemannianVolume n M μ)
    (β : Form (𝔼 n) M 0) (hβ : IsSmoothForm β) :
    ∫ x, formInner (formD β x) (formD β x) ∂μ = ∫ x, covNormSq β x ∂μ :=
  integral_formD_inner_zero hμ β β hβ hβ

end RicciGeometry
