module

public import RicciGeometry.Hodge.Harmonic
public import RicciGeometry.Forms.Adjoint
public import RicciGeometry.Forms.Weitzenbock
public import IntermediateCurvature.PDE.Dirichlet

/-!
# The minimization sequence for the harmonic part

On a closed manifold `M` with Riemannian volume `μ`, for a smooth closed `(p+1)`-form `ω` we minimize
`J(η) = ∫ |ω - dη|²` over smooth `p`-forms `η`.  `J(η) = ∫|ω|² + 2 ℓ(η) + B(η, η)` with
`B(η, η') = ∫ ⟨dη, dη'⟩`, `ℓ(η) = - ∫ ⟨ω, dη⟩`, so `IntermediateCurvature.PDE.exists_minimizing_seq`
applies.  We obtain `IsHarmonicPartSeq μ ω η`: with `h_k = ω - dη_k`,

* `η_k` smooth and `h_k` fast Cauchy in `L²` (`(1/4)^N`);
* `∫ ⟨h_k, dφ⟩ → 0` for every smooth `p`-form `φ` (first variation);
* `∫ ⟨h_k, δψ⟩ = 0` for every `k` and every smooth `(p+2)`-form `ψ` (`dω = 0`, `d d = 0`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume)
open IntermediateCurvature.PDE (exists_minimizing_seq)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- `η` is a **harmonic-part minimizing sequence** for the closed `(p+1)`-form `ω`: smooth
`p`-forms `η_k` such that `h_k = ω - dη_k` is fast Cauchy in `L²(μ)`, weakly coclosed in the limit
(`∫ ⟨h_k, dφ⟩ → 0` for every smooth `p`-form `φ`) and weakly closed for every `k`
(`∫ ⟨h_k, δψ⟩ = 0` for every smooth `(p+2)`-form `ψ`). -/
def IsHarmonicPartSeq {p : ℕ} (μ : Measure M) (om : Form (𝔼 n) M (p + 1))
    (η : ℕ → Form (𝔼 n) M p) : Prop :=
  (∀ k, IsSmoothForm (η k)) ∧
    (∀ N k l, N ≤ k → N ≤ l →
      ∫ x, formInner ((om x - formD (η k) x) - (om x - formD (η l) x))
        ((om x - formD (η k) x) - (om x - formD (η l) x)) ∂μ ≤ (1 / 4 : ℝ) ^ N) ∧
    (∀ φ : Form (𝔼 n) M p, IsSmoothForm φ →
      Tendsto (fun k ↦ ∫ x, formInner (om x - formD (η k) x) (formD φ x) ∂μ) atTop (𝓝 0)) ∧
    ∀ k, ∀ ψ : Form (𝔼 n) M (p + 2), IsSmoothForm ψ →
      ∫ x, formInner (om x - formD (η k) x) (codiff ψ x) ∂μ = 0

section Closed

variable [CompactSpace M]

/-- Pairings of smooth forms are integrable on a closed manifold. -/
theorem integrable_formInner_closed (hμ : IsRiemannianVolume n M μ) {q : ℕ}
    {a b : Form (𝔼 n) M q} (ha : IsSmoothForm a) (hb : IsSmoothForm b) :
    Integrable (fun x ↦ formInner (a x) (b x)) μ := by
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact (continuous_formInner ha hb).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
theorem formD_sub_aux {q : ℕ} {a b : Form (𝔼 n) M q} (ha : IsSmoothForm a) (hb : IsSmoothForm b) :
    formD (a - b) = formD a - formD b := by
  have h1 : a - b = a + (-1 : ℝ) • b := by
    funext x
    exact (sub_eq_add_neg _ _).trans (congrArg _ (neg_one_smul ℝ (b x)).symm)
  rw [h1, formD_add ha (hb.smul _), formD_smul]
  funext x
  exact ((sub_eq_add_neg _ _).trans (congrArg _ (neg_one_smul ℝ (formD b x)).symm)).symm

/-- **Variational sequence for the harmonic part.** -/
theorem exists_isHarmonicPartSeq (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (om : Form (𝔼 n) M (p + 1)) (hom : IsSmoothForm om) (hdom : formD om = 0) :
    ∃ η : ℕ → Form (𝔼 n) M p, IsHarmonicPartSeq μ om η := by
  have hint := fun {q : ℕ} {a b : Form (𝔼 n) M q} (ha : IsSmoothForm a) (hb : IsSmoothForm b) ↦
    integrable_formInner_closed hμ ha hb
  let V : Submodule ℝ (Form (𝔼 n) M p) :=
    { carrier := {a | IsSmoothForm a}
      add_mem' := fun {a b} ha hb ↦ IsSmoothForm.add ha hb
      zero_mem' := isSmoothForm_zero
      smul_mem' := fun c {a} ha ↦ IsSmoothForm.smul c ha }
  have hV : ∀ a : V, IsSmoothForm (a : Form (𝔼 n) M p) := fun a ↦ a.2
  have hd : ∀ a : V, IsSmoothForm (formD (a : Form (𝔼 n) M p)) :=
    fun a ↦ isSmoothForm_formD (hV a)
  set B : V → V → ℝ := fun a b ↦
    ∫ x, formInner (formD (a : Form (𝔼 n) M p) x) (formD (b : Form (𝔼 n) M p) x) ∂μ with hB
  set ℓ : V → ℝ := fun b ↦ -∫ x, formInner (om x) (formD (b : Form (𝔼 n) M p) x) ∂μ with hℓ
  have hBadd : ∀ a b c : V, B (a + b) c = B a c + B b c := fun a b c ↦ by
    simp only [hB, Submodule.coe_add]
    rw [formD_add (hV a) (hV b), ← integral_add (hint (hd a) (hd c)) (hint (hd b) (hd c))]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, formInner_add_left])
  have hBsmul : ∀ (t : ℝ) (a b : V), B (t • a) b = t * B a b := fun t a b ↦ by
    simp only [hB, Submodule.coe_smul]
    rw [formD_smul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, formInner_smul_left])
  have hBsymm : ∀ a b : V, B a b = B b a := fun a b ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ formInner_comm _ _)
  have hBnn : ∀ a : V, 0 ≤ B a a := fun a ↦
    integral_nonneg fun x ↦ formInner_self_nonneg _
  have hℓadd : ∀ a b : V, ℓ (a + b) = ℓ a + ℓ b := fun a b ↦ by
    simp only [hℓ, Submodule.coe_add]
    rw [formD_add (hV a) (hV b), ← neg_add, ← integral_add (hint hom (hd a)) (hint hom (hd b))]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, formInner_add_right])
  have hℓsmul : ∀ (t : ℝ) (a : V), ℓ (t • a) = t * ℓ a := fun t a ↦ by
    simp only [hℓ, Submodule.coe_smul]
    rw [formD_smul, mul_neg, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, formInner_smul_right])
  -- expansion of `J`
  have hJ : ∀ a : V, ∫ x, formInner (om x - formD (a : Form (𝔼 n) M p) x)
      (om x - formD (a : Form (𝔼 n) M p) x) ∂μ =
        (∫ x, formInner (om x) (om x) ∂μ) + 2 * ℓ a + B a a := fun a ↦ by
    have e : ∀ x, formInner (om x - formD (a : Form (𝔼 n) M p) x)
        (om x - formD (a : Form (𝔼 n) M p) x) =
        (formInner (om x) (om x) + (-2) * formInner (om x) (formD (a : Form (𝔼 n) M p) x)) +
          formInner (formD (a : Form (𝔼 n) M p) x) (formD (a : Form (𝔼 n) M p) x) := fun x ↦ by
      simp only [formInner_sub_left, formInner_sub_right,
        formInner_comm (formD (a : Form (𝔼 n) M p) x) (om x)]
      ring
    simp_rw [e]
    have i1 : Integrable (fun x ↦ formInner (om x) (om x) +
        (-2) * formInner (om x) (formD (a : Form (𝔼 n) M p) x)) μ :=
      (hint hom hom).add ((hint hom (hd a)).const_mul _)
    rw [integral_add i1 (hint (hd a) (hd a)),
      integral_add (hint hom hom) ((hint hom (hd a)).const_mul _), integral_const_mul]
    simp only [hℓ, hB]
    ring
  have hbd : ∀ a : V, -(∫ x, formInner (om x) (om x) ∂μ) ≤ B a a + 2 * ℓ a := fun a ↦ by
    have h0 : 0 ≤ ∫ x, formInner (om x - formD (a : Form (𝔼 n) M p) x)
        (om x - formD (a : Form (𝔼 n) M p) x) ∂μ :=
      integral_nonneg fun x ↦ formInner_self_nonneg _
    rw [hJ] at h0
    linarith
  have key := exists_minimizing_seq (V := ↥V) B ℓ hBadd
  have key := key hBsmul hBsymm hBnn hℓadd hℓsmul hbd
  obtain ⟨φ, hφ1, hφ2⟩ := key
  refine ⟨fun k ↦ (φ k : Form (𝔼 n) M p), fun k ↦ hV (φ k), fun N k l hk hl ↦ ?_,
    fun ψ hψ ↦ ?_, fun k ψ hψ ↦ ?_⟩
  · have h := hφ1 N k l hk hl
    have hsub : formD ((φ k : Form (𝔼 n) M p) - (φ l : Form (𝔼 n) M p)) =
        formD (φ k : Form (𝔼 n) M p) - formD (φ l : Form (𝔼 n) M p) :=
      formD_sub_aux (hV (φ k)) (hV (φ l))
    simp only [hB, Submodule.coe_sub, hsub] at h
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))) h
    have e : (om x - formD (φ k : Form (𝔼 n) M p) x) - (om x - formD (φ l : Form (𝔼 n) M p) x) =
        -(formD (φ k : Form (𝔼 n) M p) x - formD (φ l : Form (𝔼 n) M p) x) := by abel
    beta_reduce
    rw [e, formInner_neg_left, formInner_neg_right, neg_neg]
    rfl
  · have h := hφ2 ⟨ψ, hψ⟩
    have hdψ := isSmoothForm_formD hψ
    have e : ∀ k, ℓ ⟨ψ, hψ⟩ + B (φ k) ⟨ψ, hψ⟩ =
        -∫ x, formInner (om x - formD (φ k : Form (𝔼 n) M p) x) (formD ψ x) ∂μ := fun k ↦ by
      have h1 : ∫ x, formInner (om x - formD (φ k : Form (𝔼 n) M p) x) (formD ψ x) ∂μ =
          ∫ x, formInner (om x) (formD ψ x) ∂μ -
            ∫ x, formInner (formD (φ k : Form (𝔼 n) M p) x) (formD ψ x) ∂μ := by
        rw [← integral_sub (hint hom hdψ) (hint (hd (φ k)) hdψ)]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ formInner_sub_left _ _ _)
      rw [h1]
      simp only [hℓ, hB]
      ring
    have h2 := h.neg
    rw [neg_zero] at h2
    exact h2.congr fun k ↦ by rw [e k, neg_neg]
  · have h1 := integral_formInner_formD hμ ψ om hψ hom
      (hasCompactSupportForm_of_compactSpace om)
    have h2 := integral_formInner_formD hμ (codiff ψ) (φ k : Form (𝔼 n) M p)
      (isSmoothForm_codiff hψ) (hV (φ k)) (hasCompactSupportForm_of_compactSpace _)
    simp only [hdom, Pi.zero_apply, formInner_zero_left', integral_zero] at h1
    simp only [codiff_codiff ψ hψ, Pi.zero_apply, formInner_zero_right_aux, integral_zero] at h2
    have hc := isSmoothForm_codiff hψ
    have h3 : ∫ x, formInner (om x - formD (φ k : Form (𝔼 n) M p) x) (codiff ψ x) ∂μ =
        ∫ x, formInner (om x) (codiff ψ x) ∂μ -
          ∫ x, formInner (formD (φ k : Form (𝔼 n) M p) x) (codiff ψ x) ∂μ := by
      rw [← integral_sub (hint hom hc) (hint (hd (φ k)) hc)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ formInner_sub_left _ _ _)
    show ∫ x, formInner (om x - formD (φ k : Form (𝔼 n) M p) x) (codiff ψ x) ∂μ = 0
    rw [h3]
    linarith

end Closed

end RicciGeometry
