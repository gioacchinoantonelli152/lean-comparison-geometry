module

public import RicciGeometry.Forms.AdjointField

/-!
# `δ` is the formal adjoint of `d`; Ex 4.5 (1)

Let `M` be modelled on `𝔼 n`, `σ`-compact, with Riemannian volume `μ`.

* `integral_formInner_formD`: `∫ ⟨dη, ω⟩ dμ = ∫ ⟨η, δω⟩ dμ` for smooth forms with `η` compactly
  supported.  Proof: the vector field `V` with `⟨V, v⟩ = ⟨η, ι_v ω⟩` has `div V = ⟨dη, ω⟩ - ⟨η, δω⟩`
  (`rdiv_adjField`) and `∫ div V dμ = 0` (divergence theorem).
* `integral_hodgeLap_inner`, `integral_hodgeLap_inner_zero`:
  `∫ ⟨Δ_H ω, ω⟩ dμ = ∫ (|dω|² + |δω|²) dμ` for compactly supported smooth `ω`, by the previous identity twice.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume rdiv)

universe u

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

theorem formInner_zero_left' {p : ℕ} {x : M} (β : FormAt E p x) :
    formInner (0 : FormAt E p x) β = 0 := by
  show ⟪formToVec (0 : FormAt E p x), formToVec β⟫ = 0
  rw [formToVec_zero, inner_zero_left]

end Helpers

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] {μ : Measure M}

/-- Integrability and the integral identity behind S5. -/
theorem adjoint_aux (hμ : IsRiemannianVolume n M μ) {p : ℕ} (om : Form (𝔼 n) M (p + 1))
    (eta : Form (𝔼 n) M p) (hom : IsSmoothForm om) (heta : IsSmoothForm eta)
    (hc : HasCompactSupportForm eta) :
    Integrable (fun x ↦ formInner (formD eta x) (om x)) μ ∧
      Integrable (fun x ↦ formInner (eta x) (codiff om x)) μ ∧
      ∫ x, formInner (formD eta x) (om x) ∂μ = ∫ x, formInner (eta x) (codiff om x) ∂μ := by
  obtain ⟨K, hKc, hK0⟩ := hc
  have hKcl : IsClosed K := hKc.isClosed
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hVc : CMDiff 1 (T% (adjField om eta)) := fun z ↦ contMDiffAt_adjField hom heta z
  have hVK : ∀ z ∉ K, adjField om eta z = 0 := fun z hz ↦ adjField_eq_zero om eta (hK0 z hz)
  have hdiv := IntermediateCurvature.integral_rdiv_eq_zero hμ hVc hKc hVK
  have hr : Integrable (rdiv (adjField om eta)) μ :=
    (IntermediateCurvature.continuous_rdiv hVc).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKc fun z hz ↦
        IntermediateCurvature.rdiv_eq_zero_of_notMem hVc hKcl hVK hz)
  have hA : Integrable (fun x ↦ formInner (formD eta x) (om x)) μ :=
    (continuous_formInner (isSmoothForm_formD heta) hom).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKc fun z hz ↦ by
        rw [formD_eq_zero_of_notMem hKcl hK0 hz]
        exact formInner_zero_left' _)
  have hBeq : (fun x ↦ formInner (eta x) (codiff om x)) =
      fun x ↦ formInner (formD eta x) (om x) - rdiv (adjField om eta) x :=
    funext fun x ↦ by rw [rdiv_adjField hom heta x]; ring
  have hB : Integrable (fun x ↦ formInner (eta x) (codiff om x)) μ := by
    rw [hBeq]; exact hA.sub hr
  refine ⟨hA, hB, ?_⟩
  have h2 : ∫ x, rdiv (adjField om eta) x ∂μ =
      ∫ x, formInner (formD eta x) (om x) ∂μ - ∫ x, formInner (eta x) (codiff om x) ∂μ := by
    rw [← integral_sub hA hB]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [rdiv_adjField hom heta x])
  rw [hdiv] at h2
  exact (sub_eq_zero.1 h2.symm)

/-- **S5.** `δ` is the formal adjoint of `d`: `∫ ⟨dη, ω⟩ dμ = ∫ ⟨η, δω⟩ dμ` for smooth `ω`, `η`
with `η` compactly supported. -/
theorem integral_formInner_formD (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (om : Form (𝔼 n) M (p + 1)) (eta : Form (𝔼 n) M p) (hom : IsSmoothForm om)
    (heta : IsSmoothForm eta) (hc : HasCompactSupportForm eta) :
    ∫ x, formInner (formD eta x) (om x) ∂μ = ∫ x, formInner (eta x) (codiff om x) ∂μ :=
  (adjoint_aux hμ om eta hom heta hc).2.2

/-- `d` and `δ` of a compactly supported form are compactly supported. -/
theorem HasCompactSupportForm.formD {p : ℕ} {om : Form (𝔼 n) M p}
    (hc : HasCompactSupportForm om) : HasCompactSupportForm (formD om) := by
  obtain ⟨K, hK, h0⟩ := hc
  exact ⟨K, hK, fun z hz ↦ formD_eq_zero_of_notMem hK.isClosed h0 hz⟩

theorem HasCompactSupportForm.codiff {p : ℕ} {om : Form (𝔼 n) M (p + 1)}
    (hc : HasCompactSupportForm om) : HasCompactSupportForm (codiff om) := by
  obtain ⟨K, hK, h0⟩ := hc
  exact ⟨K, hK, fun z hz ↦ codiff_eq_zero_of_notMem hK.isClosed h0 hz⟩

/-- **S7 (1)**, degree `p + 1`: `∫ ⟨Δ_H ω, ω⟩ = ∫ (|dω|² + |δω|²)` for `ω ∈ Ω_c^{p+1}`. -/
theorem integral_hodgeLap_inner (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (om : Form (𝔼 n) M (p + 1)) (h : IsSmoothForm om) (hc : HasCompactSupportForm om) :
    ∫ x, formInner (hodgeLap (p + 1) om x) (om x) ∂μ =
      ∫ x, (formInner (formD om x) (formD om x) + formInner (codiff om x) (codiff om x)) ∂μ := by
  obtain ⟨hA1, hB1, e1⟩ := adjoint_aux hμ om (codiff om) h (isSmoothForm_codiff h) hc.codiff
  obtain ⟨hA2, hB2, e2⟩ := adjoint_aux hμ (formD om) om (isSmoothForm_formD h) h hc
  have hB2' : Integrable (fun x ↦ formInner (codiff (formD om) x) (om x)) μ :=
    hB2.congr (Eventually.of_forall fun x ↦ formInner_comm _ _)
  have e2' : ∫ x, formInner (codiff (formD om) x) (om x) ∂μ =
      ∫ x, formInner (formD om x) (formD om x) ∂μ := by
    rw [e2]; exact integral_congr_ae (Eventually.of_forall fun x ↦ formInner_comm _ _)
  have hpt : ∀ x, formInner (hodgeLap (p + 1) om x) (om x) =
      formInner (formD (codiff om) x) (om x) + formInner (codiff (formD om) x) (om x) :=
    fun x ↦ formInner_add_left _ _ _
  simp_rw [hpt]
  rw [integral_add hA1 hB2', integral_add hA2 hB1, e1, e2']
  ring

/-- **S7 (1)**, degree `0`: `∫ ⟨Δ_H f, f⟩ = ∫ |df|²` for `f ∈ Ω_c^0`. -/
theorem integral_hodgeLap_inner_zero (hμ : IsRiemannianVolume n M μ) (om : Form (𝔼 n) M 0)
    (h : IsSmoothForm om) (hc : HasCompactSupportForm om) :
    ∫ x, formInner (hodgeLap 0 om x) (om x) ∂μ =
      ∫ x, formInner (formD om x) (formD om x) ∂μ := by
  obtain ⟨hA2, hB2, e2⟩ := adjoint_aux hμ (formD om) om (isSmoothForm_formD h) h hc
  show ∫ x, formInner (codiff (formD om) x) (om x) ∂μ = _
  rw [e2]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ formInner_comm _ _)

end RicciGeometry
