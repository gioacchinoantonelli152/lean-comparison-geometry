module

public import RicciGeometry.Analysis.StrongMaxBarrierAux2
public import IntermediateCurvature.PDE.ChartTransfer2

/-!
# Divergence-form operator and barrier on Euclidean space

For `A : 𝔼 n → (𝔼 n →L 𝔼 n)` and `f : 𝔼 n → ℝ` the flux-form operator
`euclidDivA A f ξ = ∑ i, ∂_{b_i} ⟪A ∇f, b_i⟫ (ξ)`, with

* `integral_inner_gradient_eq_neg_euclidDivA`: the weak identity
  `∫ ⟪A ∇f, ∇ϑ⟫ = -∫ euclidDivA A f * ϑ` for `A ∈ C^∞(U)`, `f ∈ C^∞`, `ϑ` a test function on `U`;
* `euclidDivA_eq`: the explicit formula `tr (A ∘ D(∇f)) + ∑ ⟪(DA b_i)(∇f), b_i⟫`;
* `euclidDivA_sub`, `euclidDivA_const_mul`, `continuousOn_euclidDivA`;
* `exists_euclidBarrier`: the Gaussian barrier `smpBarrier` has `euclidDivA > 0` on an annulus.
-/

@[expose] public section

noncomputable section

open Set Filter Function Metric MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The flux-form divergence operator `div (A ∇ f)` on Euclidean space:
`∑ i, ∂_{b_i} (y ↦ ⟪A y (∇ f y), b_i⟫)`. -/
def euclidDivA (A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)) (f : (𝔼 n) → ℝ) (ξ : 𝔼 n) : ℝ :=
  ∑ i, fderiv ℝ (fun y ↦ ⟪A y (gradient f y), EuclideanSpace.basisFun (Fin n) ℝ i⟫) ξ
    (EuclideanSpace.basisFun (Fin n) ℝ i)

theorem contDiff_gradient {f : (𝔼 n) → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) :=
  (InnerProductSpace.toDual ℝ (𝔼 n)).symm.contDiff.comp (hf.fderiv_right (by simp))

theorem contDiff_two_gradient {f : (𝔼 n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ (𝔼 n)).symm.contDiff.comp (hf.fderiv_right (by norm_num))

theorem contDiffOn_euclidFlux {U : Set (𝔼 n)} {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)}
    (hA : ContDiffOn ℝ ∞ A U) {f : (𝔼 n) → ℝ} (hf : ContDiff ℝ ∞ f) (v : 𝔼 n) :
    ContDiffOn ℝ ∞ (fun y ↦ ⟪A y (gradient f y), v⟫) U :=
  (hA.clm_apply (contDiff_gradient hf).contDiffOn).inner ℝ contDiffOn_const

theorem differentiableAt_euclidFlux {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} {f : (𝔼 n) → ℝ} {ξ : 𝔼 n}
    (hA : DifferentiableAt ℝ A ξ) (hg : DifferentiableAt ℝ (gradient f) ξ) (v : 𝔼 n) :
    DifferentiableAt ℝ (fun y ↦ ⟪A y (gradient f y), v⟫) ξ :=
  (hA.clm_apply hg).inner ℝ (differentiableAt_const v)

theorem fderiv_euclidFlux_apply {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} {f : (𝔼 n) → ℝ} {ξ : 𝔼 n}
    (hA : DifferentiableAt ℝ A ξ) (hg : DifferentiableAt ℝ (gradient f) ξ) (v w : 𝔼 n) :
    fderiv ℝ (fun y ↦ ⟪A y (gradient f y), v⟫) ξ w =
      ⟪A ξ (fderiv ℝ (gradient f) ξ w), v⟫ + ⟪fderiv ℝ A ξ w (gradient f ξ), v⟫ := by
  have h1 := hA.hasFDerivAt.clm_apply hg.hasFDerivAt
  have h2 := (innerSL ℝ v).hasFDerivAt.comp ξ h1
  have h3 : HasFDerivAt (fun y ↦ ⟪A y (gradient f y), v⟫)
      ((innerSL ℝ v).comp ((A ξ).comp (fderiv ℝ (gradient f) ξ) +
        (fderiv ℝ A ξ).flip (gradient f ξ))) ξ := by
    refine (h2.congr_fderiv rfl).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun y ↦ by simp [real_inner_comm]
  rw [h3.fderiv]
  simp
  rw [real_inner_comm v, real_inner_comm v]

/-- **Explicit formula** (product rule): `div (A ∇ f) = tr (A ∘ D(∇ f)) + ∑ ⟪(DA b_i)(∇ f), b_i⟫`
at a point where `A` and `∇ f` are differentiable. -/
theorem euclidDivA_eq {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} {f : (𝔼 n) → ℝ} {ξ : 𝔼 n}
    (hA : DifferentiableAt ℝ A ξ) (hg : DifferentiableAt ℝ (gradient f) ξ) :
    euclidDivA A f ξ =
      LinearMap.trace ℝ (𝔼 n) ((A ξ).comp (fderiv ℝ (gradient f) ξ)).toLinearMap +
        ∑ i, ⟪fderiv ℝ A ξ (EuclideanSpace.basisFun (Fin n) ℝ i) (gradient f ξ),
          EuclideanSpace.basisFun (Fin n) ℝ i⟫ := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ), euclidDivA,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_euclidFlux_apply hA hg, real_inner_comm]
  rfl

theorem gradient_sub_of_contDiff {f g : (𝔼 n) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    gradient (fun y ↦ f y - g y) = fun y ↦ gradient f y - gradient g y := by
  funext y
  have hfd : DifferentiableAt ℝ f y := hf.differentiable (by norm_num) y
  have hgd : DifferentiableAt ℝ g y := hg.differentiable (by norm_num) y
  simp only [gradient]
  rw [show (fun y ↦ f y - g y) = f - g from rfl, fderiv_sub hfd hgd, map_sub]

theorem gradient_const_mul_of_contDiff (a : ℝ) {f : (𝔼 n) → ℝ} (hf : ContDiff ℝ 2 f) :
    gradient (fun y ↦ a * f y) = fun y ↦ a • gradient f y := by
  funext y
  have hfd : DifferentiableAt ℝ f y := hf.differentiable (by norm_num) y
  simp only [gradient]
  rw [fderiv_const_mul hfd, map_smul]

/-- Linearity of `euclidDivA` (difference), for `C²` functions and `A` differentiable at `ξ`. -/
theorem euclidDivA_sub {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} {ξ : 𝔼 n} (hA : DifferentiableAt ℝ A ξ)
    {f g : (𝔼 n) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    euclidDivA A (fun y ↦ f y - g y) ξ = euclidDivA A f ξ - euclidDivA A g ξ := by
  have hfd := ((contDiff_two_gradient hf).differentiable (by simp)) ξ
  have hgd := ((contDiff_two_gradient hg).differentiable (by simp)) ξ
  unfold euclidDivA
  rw [gradient_sub_of_contDiff hf hg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : (fun y ↦ ⟪A y (gradient f y - gradient g y), EuclideanSpace.basisFun (Fin n) ℝ i⟫) =
      (fun y ↦ ⟪A y (gradient f y), EuclideanSpace.basisFun (Fin n) ℝ i⟫) -
        (fun y ↦ ⟪A y (gradient g y), EuclideanSpace.basisFun (Fin n) ℝ i⟫) := by
    funext y; simp [inner_sub_left]
  rw [this, fderiv_sub (differentiableAt_euclidFlux hA hfd _)
    (differentiableAt_euclidFlux hA hgd _)]
  rfl

/-- Homogeneity of `euclidDivA`, for `C²` functions and `A` differentiable at `ξ`. -/
theorem euclidDivA_const_mul {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} {ξ : 𝔼 n}
    (hA : DifferentiableAt ℝ A ξ) (a : ℝ) {f : (𝔼 n) → ℝ} (hf : ContDiff ℝ 2 f) :
    euclidDivA A (fun y ↦ a * f y) ξ = a * euclidDivA A f ξ := by
  have hfd := ((contDiff_two_gradient hf).differentiable (by simp)) ξ
  unfold euclidDivA
  rw [gradient_const_mul_of_contDiff a hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : (fun y ↦ ⟪A y (a • gradient f y), EuclideanSpace.basisFun (Fin n) ℝ i⟫) =
      fun y ↦ a * ⟪A y (gradient f y), EuclideanSpace.basisFun (Fin n) ℝ i⟫ := by
    funext y; simp [inner_smul_left]
  rw [this, fderiv_const_mul (differentiableAt_euclidFlux hA hfd _)]
  rfl

/-- `euclidDivA A f` is continuous on `U` for `A, f` smooth. -/
theorem continuousOn_euclidDivA {U : Set (𝔼 n)} (hU : IsOpen U) {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)}
    (hA : ContDiffOn ℝ ∞ A U) {f : (𝔼 n) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (euclidDivA A f) U := by
  unfold euclidDivA
  refine continuousOn_finsetSum _ fun i _ ↦ ?_
  exact ((contDiffOn_euclidFlux hA hf _).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
    continuousOn_const

theorem integrable_of_continuousOn_of_support_subset {F : (𝔼 n) → ℝ} {S : Set (𝔼 n)}
    (hS : IsCompact S) (hF : ContinuousOn F S) (hsupp : support F ⊆ S) : Integrable F :=
  (integrableOn_iff_integrable_of_support_subset hsupp).mp (hF.integrableOn_compact hS)

/-- **Weak identity** `∫ ⟪A ∇f, ∇ϑ⟫ = -∫ euclidDivA A f · ϑ`. -/
theorem integral_inner_gradient_eq_neg_euclidDivA {U : Set (𝔼 n)} (hU : IsOpen U)
    {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} (hA : ContDiffOn ℝ ∞ A U) {f : (𝔼 n) → ℝ}
    (hf : ContDiff ℝ ∞ f) {ϑ : (𝔼 n) → ℝ} (hϑ : IsTestFunctionOn U ϑ) :
    ∫ y, ⟪A y (gradient f y), gradient ϑ y⟫ = -∫ y, euclidDivA A f y * ϑ y := by
  have hfl := contDiffOn_euclidFlux hA hf
  have hsup : IsCompact (tsupport ϑ) := hϑ.hasCompactSupport
  have hsubU : tsupport ϑ ⊆ U := hϑ.tsupport_subset
  have hexp : ∀ y, ⟪A y (gradient f y), gradient ϑ y⟫ =
      ∑ i, ⟪A y (gradient f y), EuclideanSpace.basisFun (Fin n) ℝ i⟫ *
        fderiv ℝ ϑ y (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    intro y
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner (A y (gradient f y))
      (gradient ϑ y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (gradient ϑ y)]
    congr 1
    exact InnerProductSpace.toDual_symm_apply
  have hsuppϑ : ∀ y, y ∉ tsupport ϑ → fderiv ℝ ϑ y = 0 := fun y hy ↦ by
    by_contra h; exact hy (support_fderiv_subset ℝ h)
  have hint1 : ∀ i, Integrable (fun y ↦
      ⟪A y (gradient f y), EuclideanSpace.basisFun (Fin n) ℝ i⟫ *
        fderiv ℝ ϑ y (EuclideanSpace.basisFun (Fin n) ℝ i)) := fun i ↦ by
    refine integrable_of_continuousOn_of_support_subset hsup ?_ ?_
    · exact ((hfl _).continuousOn.mono hsubU).mul
        ((hϑ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    · intro y hy
      by_contra h
      apply hy
      simp [hsuppϑ y h]
  have hint2 : ∀ i, Integrable (fun y ↦
      fderiv ℝ (fun y ↦ ⟪A y (gradient f y), EuclideanSpace.basisFun (Fin n) ℝ i⟫) y
        (EuclideanSpace.basisFun (Fin n) ℝ i) * ϑ y) := fun i ↦ by
    refine integrable_of_continuousOn_of_support_subset hsup ?_ ?_
    · exact ((((hfl _).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
        continuousOn_const).mono hsubU).mul hϑ.continuous.continuousOn
    · exact (support_mul_subset_right _ _).trans (subset_tsupport ϑ)
  simp_rw [hexp, euclidDivA, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ hint1 i, integral_finsetSum _ fun i _ ↦ hint2 i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_mul_fderiv_of_contDiffOn hU ((hfl _).of_le (by simp)) hϑ _

/-- **Barrier.** For a compact `K ⊆ U`, the Gaussian barrier has `euclidDivA > 0` on the annulus
`R/2 ≤ |ξ - c| ≤ 3R/2` for suitable `α > 0`. -/
theorem exists_euclidBarrier {U : Set (𝔼 n)} (hU : IsOpen U) {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)}
    (hA : ContDiffOn ℝ ∞ A U) (hApos : ∀ y ∈ U, ∀ ξ : 𝔼 n, ξ ≠ 0 → 0 < ⟪A y ξ, ξ⟫)
    {K : Set (𝔼 n)} (hK : IsCompact K) (hKU : K ⊆ U) (c : 𝔼 n) {R : ℝ} (hR : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ ∀ ξ ∈ K, R / 2 ≤ ‖ξ - c‖ → ‖ξ - c‖ ≤ 3 * R / 2 →
      0 < euclidDivA A (smpBarrier α R c) ξ := by
  have hAc : ContinuousOn A K := hA.continuousOn.mono hKU
  obtain ⟨lam, hlam0, hlam⟩ := exists_elliptic_of_continuousOn hK hAc
    (fun y hy ↦ hApos y (hKU hy))
  obtain ⟨CQ, hCQ⟩ := hK.exists_bound_of_continuousOn hAc
  have hDA : ContinuousOn (fderiv ℝ A) K :=
    (hA.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU
  have hCDex : ∀ i : Fin n, ∃ C : ℝ, ∀ y ∈ K,
      ‖fderiv ℝ A y (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ≤ C := fun i ↦
    hK.exists_bound_of_continuousOn (hDA.clm_apply continuousOn_const)
  choose CD hCD using hCDex
  set Cl' : ℝ := ∑ i, max (CD i) 0 with hCl'
  have hCl0 : 0 ≤ Cl' := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  set A' : ℝ := n * CQ + Cl' * (3 * R / 2) + 1 with hA'
  set α : ℝ := |A'| / (lam * R ^ 2 / 2) + 1 with hα
  have hlR : 0 < lam * R ^ 2 / 2 := by positivity
  have hα0 : 0 < α := by positivity
  have hαA : A' < α * (lam * R ^ 2 / 2) := by
    have : α * (lam * R ^ 2 / 2) = |A'| + lam * R ^ 2 / 2 := by
      rw [hα]; field_simp
    rw [this]; linarith [le_abs_self A']
  refine ⟨α, hα0, fun ξ hξ h1 h2 ↦ ?_⟩
  have hgr : gradient (smpBarrier α R c) = smpBarrierGrad α c :=
    funext fun y ↦ (hasGradientAt_smpBarrier α R c y).gradient
  have hg : DifferentiableAt ℝ (gradient (smpBarrier α R c)) ξ := by
    rw [hgr]; exact (hasFDerivAt_smpBarrierGrad α c ξ).differentiableAt
  have hAd : DifferentiableAt ℝ A ξ :=
    (hA.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hKU hξ))
  have heq := euclidDivA_eq hAd hg
  rw [hgr, (hasFDerivAt_smpBarrierGrad α c ξ).fderiv] at heq
  rw [heq]
  have hℓ : |∑ i, ⟪fderiv ℝ A ξ (EuclideanSpace.basisFun (Fin n) ℝ i) (smpBarrierGrad α c ξ),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫| ≤ Cl' * ‖smpBarrierGrad α c ξ‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i, max (CD i) 0 * ‖smpBarrierGrad α c ξ‖ := Finset.sum_le_sum fun i _ ↦ by
          refine (abs_real_inner_le_norm _ _).trans ?_
          simp only [OrthonormalBasis.norm_eq_one, mul_one]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          exact mul_le_mul_of_nonneg_right ((hCD i ξ hξ).trans (le_max_left _ _)) (norm_nonneg _)
      _ = Cl' * ‖smpBarrierGrad α c ξ‖ := by rw [hCl', Finset.sum_mul]
  have hlow := smp_expr_lower (A ξ) hα0 (hlam ξ hξ) (hCQ ξ hξ) c ξ hℓ
  refine lt_of_lt_of_le ?_ hlow
  have hv2 : (R / 2) ^ 2 ≤ ‖ξ - c‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have hpos : 0 < 2 * α * lam * ‖ξ - c‖ ^ 2 - n * CQ - Cl' * ‖ξ - c‖ := by
    have : Cl' * ‖ξ - c‖ ≤ Cl' * (3 * R / 2) := mul_le_mul_of_nonneg_left h2 hCl0
    nlinarith [mul_le_mul_of_nonneg_left hv2 (show 0 ≤ 2 * α * lam by positivity)]
  positivity

end RicciGeometry
