module

public import IntermediateCurvature.Analysis.HessianChart
public import IntermediateCurvature.Geometry.CutLocus3

/-!
# Auxiliary calculus for the Laplacian of `‖V ·‖_q` (CY5, L5, part 1)

* `contDiffAt_tnorm`: the Riemannian norm of `T_qM` is smooth away from `0`;
* `second_deriv_along_line`: first and second derivatives of `F ∘ J` along a line, read off from
  an explicit expression of `F ∘ J` on that line;
* `trace_eq_of_frame`: `tr A = ⟪A P, P⟫ + Σᵢⱼ (G⁻¹)ᵢⱼ ⟪A Jᵢ, Jⱼ⟫` for a frame `(P, J)` with
  `P` unit, `P ⊥ J`, `G` the Gram matrix of `J`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

/-! ### Traces in a frame `(P, J)` -/

section Frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- **Trace in a frame `(P, J₁, …, J_m)`** with `P` unit, `P ⊥ Jᵢ`, `det G ≠ 0`
(`G = gram J`): `tr A = ⟪A P, P⟫ + Σᵢⱼ (G⁻¹)ᵢⱼ ⟪A Jᵢ, Jⱼ⟫`. -/
theorem trace_eq_of_frame {m : ℕ} (hdim : Module.finrank ℝ V = m + 1) {P : V} {J : Fin m → V}
    (hP : ⟪P, P⟫ = 1) (hPJ : ∀ i, ⟪P, J i⟫ = 0) (hdet : (gram ℝ J).det ≠ 0) (A : V →L[ℝ] V) :
    LinearMap.trace ℝ V (A : V →ₗ[ℝ] V) =
      ⟪A P, P⟫ + ∑ i, ∑ j, (gram ℝ J)⁻¹ i j * ⟪A (J i), J j⟫ := by
  have hind : LinearIndependent ℝ J := linearIndependent_of_det_gram_ne_zero hdet
  have hperp' : ∀ x ∈ Submodule.span ℝ (Set.range J), ⟪P, x⟫ = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hPJ i
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  have hli : LinearIndependent ℝ (Fin.cons P J : Fin (m + 1) → V) :=
    linearIndependent_finCons.mpr ⟨hind, fun hmem ↦ by
      have := hperp' P hmem; rw [hP] at this; exact one_ne_zero this⟩
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) with hb
  have hbc : ⇑b = (Fin.cons P J : Fin (m + 1) → V) :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli _
  set G := gram ℝ J with hG
  set N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of (Fin.cons (Fin.cons 1 0 : Fin (m + 1) → ℝ) (fun i ↦ Fin.cons 0 (G⁻¹ i)) :
      Fin (m + 1) → Fin (m + 1) → ℝ) with hN
  have hGG : G * G⁻¹ = 1 := mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet)
  have hmul : gram ℝ ⇑b * N = 1 := by
    rw [hbc]
    ext k l
    have hJP : ∀ i, ⟪J i, P⟫ = 0 := fun i ↦ by rw [real_inner_comm]; exact hPJ i
    refine Fin.cases ?_ (fun i ↦ ?_) k <;> refine Fin.cases ?_ (fun j ↦ ?_) l
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, gram_apply, hN, Matrix.of_apply,
        Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero,
        mul_one, hP, Matrix.one_apply_eq]
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, gram_apply, hN, Matrix.of_apply,
        Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero, hPJ, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, gram_apply, hN, Matrix.of_apply,
        Fin.cons_zero, Fin.cons_succ, mul_zero, hJP, mul_one,
        Finset.sum_const_zero, add_zero, Matrix.one_apply_ne (Fin.succ_ne_zero i)]
    · have h := congrFun (congrFun hGG i) j
      simp only [Matrix.mul_apply, hG, gram_apply] at h
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, gram_apply, hN, Matrix.of_apply,
        Fin.cons_zero, Fin.cons_succ, hJP, zero_mul, zero_add]
      rw [hG, h]
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (fun h' ↦ hij (Fin.succ_inj.mp h'))]
  have hinv : (gram ℝ ⇑b)⁻¹ = N := Matrix.inv_eq_right_inv hmul
  rw [trace_eq_sum_gram_inv b A, hinv, hbc]
  simp only [Fin.sum_univ_succ, hN, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
    one_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

end Frame

/-! ### Second derivatives along a line -/

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **Derivatives of `F ∘ J` along a line from an explicit expression.** If
`F (J (q₀ + τ d)) = h τ` near `0`, `h' = k` near `0` and `k'(0) = K`, then
`DF(J q₀)(∂_d J) = k 0` and `D²F(∂_d J, ∂_d J) + DF(∂_d ∂_d J) = K`. -/
theorem second_deriv_along_line {F : E → ℝ} {J : Q → E} {q₀ d : Q}
    (hF : ContDiffAt ℝ 2 F (J q₀)) (hJ : ContDiffAt ℝ 2 J q₀) {h k : ℝ → ℝ} {K : ℝ}
    (hh : (fun τ : ℝ ↦ F (J (q₀ + τ • d))) =ᶠ[𝓝 0] h)
    (hk : ∀ᶠ τ in 𝓝 (0 : ℝ), HasDerivAt h (k τ) τ) (hK : HasDerivAt k K 0) :
    fderiv ℝ F (J q₀) (fderiv ℝ J q₀ d) = k 0 ∧
      fderiv ℝ (fderiv ℝ F) (J q₀) (fderiv ℝ J q₀ d) (fderiv ℝ J q₀ d) +
        fderiv ℝ F (J q₀) (fderiv ℝ (fun q ↦ fderiv ℝ J q d) q₀ d) = K := by
  set ℓ : ℝ → Q := fun τ ↦ q₀ + τ • d with hℓ
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have hℓ0 : ℓ 0 = q₀ := by simp [hℓ]
  have hℓd : ∀ τ : ℝ, HasDerivAt ℓ d τ := fun τ ↦
    (((hasDerivAt_id τ).smul_const d).const_add q₀).congr_deriv (one_smul ℝ d)
  -- regularity near the line
  have hJev : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 J (ℓ τ) := by
    have h1 := hJ.eventually (by simp)
    rw [← hℓ0] at h1
    exact hℓc.continuousAt.eventually h1
  have hFev : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 F (J (ℓ τ)) := by
    have h1 := hF.eventually (by simp)
    rw [← hℓ0] at h1
    exact (hJ.continuousAt.comp_of_eq hℓc.continuousAt hℓ0).eventually h1
  -- the first derivative along the line
  set g₁ : ℝ → ℝ := fun τ ↦ fderiv ℝ F (J (ℓ τ)) (fderiv ℝ J (ℓ τ) d) with hg₁
  have hd1 : ∀ᶠ τ in 𝓝 (0 : ℝ), HasDerivAt (fun τ ↦ F (J (ℓ τ))) (g₁ τ) τ := by
    filter_upwards [hJev, hFev] with τ hJτ hFτ
    have hc := ((hFτ.differentiableAt (by norm_num)).hasFDerivAt.comp (ℓ τ)
      (hJτ.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt τ (hℓd τ)
    exact hc
  have hgk : g₁ =ᶠ[𝓝 0] k := by
    filter_upwards [hd1, hk, hh.eventuallyEq_nhds] with τ h1 h2 h3
    exact h1.unique (h2.congr_of_eventuallyEq h3)
  -- the derivative of `g₁` at `0`
  have hDF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (J q₀)) (J q₀) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hJ1 : HasFDerivAt J (fderiv ℝ J q₀) q₀ :=
    (hJ.differentiableAt (by norm_num)).hasFDerivAt
  have hJ2 : HasFDerivAt (fun q ↦ fderiv ℝ J q d) (fderiv ℝ (fun q ↦ fderiv ℝ J q d) q₀) q₀ :=
    ((((hJ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by simp))).hasFDerivAt
  have hc1 : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ F (J (q₀ + τ • d)))
      (fderiv ℝ (fderiv ℝ F) (J q₀) (fderiv ℝ J q₀ d)) 0 :=
    hasDerivAt_along_line (d := d) (hDF.comp q₀ hJ1)
  have hc2 : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ J (q₀ + τ • d) d)
      (fderiv ℝ (fun q ↦ fderiv ℝ J q d) q₀ d) 0 :=
    hasDerivAt_along_line (d := d) hJ2
  have hg1d : HasDerivAt g₁ (fderiv ℝ (fderiv ℝ F) (J q₀) (fderiv ℝ J q₀ d)
      (fderiv ℝ J q₀ d) + fderiv ℝ F (J q₀) (fderiv ℝ (fun q ↦ fderiv ℝ J q d) q₀ d)) 0 := by
    have := hc1.clm_apply hc2
    simp only [zero_smul, add_zero] at this
    exact this
  refine ⟨?_, hg1d.unique (hK.congr_of_eventuallyEq hgk)⟩
  have h0 := hgk.self_of_nhds
  simp only [hg₁, hℓ0] at h0
  exact h0

end Line

/-! ### Smoothness of the Riemannian norm of a fixed tangent space -/

section TNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

lemma tnorm_eq_sqrt_chartMetric (q : M) (v : E) :
    @norm (TangentSpace 𝓘(ℝ, E) q) _ v = √(chartMetric q (extChartAt 𝓘(ℝ, E) q q) v v) := by
  rw [← inner_eq_chartMetric_self]
  exact norm_tangentSpace_eq_sqrt q v

/-- The Riemannian norm of `T_qM` is smooth on `E \ {0}`. -/
lemma contDiffAt_tnorm (q : M) {v : E} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : E ↦ @norm (TangentSpace 𝓘(ℝ, E) q) _ u) v := by
  set B := chartMetric q (extChartAt 𝓘(ℝ, E) q q) with hB
  have heq : (fun u : E ↦ @norm (TangentSpace 𝓘(ℝ, E) q) _ u) = fun u ↦ √(B u u) :=
    funext fun u ↦ tnorm_eq_sqrt_chartMetric q u
  rw [heq]
  have hBc : ContDiff ℝ ∞ fun u : E ↦ B u u := B.contDiff.clm_apply contDiff_id
  refine hBc.contDiffAt.sqrt ?_
  have h1 : B v v = @norm (TangentSpace 𝓘(ℝ, E) q) _ v ^ 2 := by
    rw [hB, ← inner_eq_chartMetric_self]
    exact @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) q) _ _ v
  rw [h1]
  exact pow_ne_zero 2 (fun h ↦ hv ((tnorm_eq_zero q).mp h))

end TNorm

end IntermediateCurvature
