module

public import IntermediateCurvature.Geometry.JacobiRiccati
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Equality case of the matrix Riccati inequality (Bishop–Gromov rigidity)

Lecture notes, proof of Theorem 8.5 (pp. 47–49) and Remark 8.2 (first bullet, p. 44): equality
along a ray propagates backwards and forces the Riccati inequality to be an equality.

* `riccati_matrix_slack`: the slack of `riccati_matrix_ineq` is
  `-‖U - (tr U / m) I‖²_F`, `U = B A⁻¹`;
* `riccati_matrix_eq`: if the Riccati expression is `≥ 0` then `B = (tr U / m) A`;
* `riccati_pointwise_eq`: frame-free version: equality in `riccati_pointwise` forces
  `G′ = (2 u / m) G`;
* `jacobiGramDeriv_eq_of_riccati_eq`: the same for the Gram matrix of Jacobi fields along a ray;
* `riccati_rigidity_scalar`: scalar lemma; a constant ratio `θ / sn^m` on `(a, T)` forces
  `u = m cs / sn` on all of `(0, T)`.
-/

@[expose] public section

noncomputable section

open Matrix Module Set Filter
open scoped RealInnerProductSpace Topology

namespace RicciGeometry

open IntermediateCurvature

section MatrixAlg

variable {m : ℕ}

/-- Frobenius identity: `tr((U - (tr U/m) I)ᵀ (U - (tr U/m) I)) = tr(U U) - (tr U)²/m`
for symmetric `U`. -/
lemma trace_transpose_mul_sub_smul_one (hm : 0 < m) (U : Matrix (Fin m) (Fin m) ℝ)
    (hU : Uᵀ = U) :
    (((U - (U.trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ *
        (U - (U.trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ)))).trace =
      (U * U).trace - U.trace ^ 2 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [transpose_sub, hU, transpose_smul, transpose_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

/-- **Slack identity for the matrix Riccati inequality**: the left-hand side of
`riccati_matrix_ineq` equals `-‖U - (tr U / m) I‖²_F` with `U = B A⁻¹`. -/
theorem riccati_matrix_slack (hm : 0 < m) (A B Rf : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (hH : Bᵀ * A = Aᵀ * B) :
    1 / 2 * ((Aᵀ * A)⁻¹ * ((2 : ℝ) • (Bᵀ * B) - Aᵀ * Rf * A - (Aᵀ * Rf * A)ᵀ)).trace -
      1 / 2 * ((Aᵀ * A)⁻¹ * (Bᵀ * A + Aᵀ * B) * ((Aᵀ * A)⁻¹ * (Bᵀ * A + Aᵀ * B))).trace +
      (1 / 2 * ((Aᵀ * A)⁻¹ * (Bᵀ * A + Aᵀ * B)).trace) ^ 2 / m + Rf.trace =
    -(((B * A⁻¹) - ((B * A⁻¹).trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ *
        ((B * A⁻¹) - ((B * A⁻¹).trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ))).trace := by
  have hdu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hdtu : IsUnit Aᵀ.det := by rwa [det_transpose]
  have hGinv : (Aᵀ * A)⁻¹ = A⁻¹ * Aᵀ⁻¹ := mul_inv_rev Aᵀ A
  set U := B * A⁻¹ with hU
  have hUsym : Uᵀ = U := by
    rw [hU, transpose_mul, transpose_nonsing_inv]
    calc Aᵀ⁻¹ * Bᵀ = Aᵀ⁻¹ * (Bᵀ * A) * A⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hdu, Matrix.mul_one]
      _ = Aᵀ⁻¹ * (Aᵀ * B) * A⁻¹ := by rw [hH]
      _ = B * A⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdtu, Matrix.one_mul]
  have e4 : (Aᵀ * A)⁻¹ * (Bᵀ * A + Aᵀ * B) = (2 : ℝ) • (A⁻¹ * B) := by
    rw [hH, ← two_smul ℝ (Aᵀ * B), Matrix.mul_smul, hGinv, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᵀ⁻¹, nonsing_inv_mul _ hdtu, Matrix.one_mul]
  have e5 : (A⁻¹ * B).trace = U.trace := trace_mul_comm _ _
  have e6 : (A⁻¹ * B * (A⁻¹ * B)).trace = (U * U).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, hU]
    simp only [Matrix.mul_assoc]
  have hUt : Aᵀ⁻¹ * Bᵀ = U := by rw [← hUsym, hU, transpose_mul, transpose_nonsing_inv]
  have e1 : ((Aᵀ * A)⁻¹ * (Bᵀ * B)).trace = (U * U).trace := by
    calc ((Aᵀ * A)⁻¹ * (Bᵀ * B)).trace = (A⁻¹ * (Aᵀ⁻¹ * Bᵀ * B)).trace := by
          rw [hGinv]; simp only [Matrix.mul_assoc]
      _ = (Aᵀ⁻¹ * Bᵀ * B * A⁻¹).trace := trace_mul_comm _ _
      _ = (U * U).trace := by rw [hUt, Matrix.mul_assoc, ← hU]
  have e2 : ((Aᵀ * A)⁻¹ * (Aᵀ * Rf * A)).trace = Rf.trace := by
    calc ((Aᵀ * A)⁻¹ * (Aᵀ * Rf * A)).trace = (A⁻¹ * ((Aᵀ⁻¹ * Aᵀ) * (Rf * A))).trace := by
          rw [hGinv]; simp only [Matrix.mul_assoc]
      _ = (Rf * A * A⁻¹).trace := by
          rw [nonsing_inv_mul _ hdtu, Matrix.one_mul, trace_mul_comm]
      _ = Rf.trace := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hdu, Matrix.mul_one]
  have e3 : ((Aᵀ * A)⁻¹ * (Aᵀ * Rf * A)ᵀ).trace = Rf.trace := by
    calc ((Aᵀ * A)⁻¹ * (Aᵀ * Rf * A)ᵀ).trace = (A⁻¹ * ((Aᵀ⁻¹ * Aᵀ) * (Rfᵀ * A))).trace := by
          rw [hGinv, transpose_mul, transpose_mul, transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = (Rfᵀ * A * A⁻¹).trace := by
          rw [nonsing_inv_mul _ hdtu, Matrix.one_mul, trace_mul_comm]
      _ = Rf.trace := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hdu, Matrix.mul_one,
          trace_transpose]
  rw [trace_transpose_mul_sub_smul_one hm U hUsym]
  rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_smul, trace_smul, e1, e2,
    e3, e4, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_smul, e5, e6]
  simp only [smul_eq_mul]
  have h2 : (1 / 2 * (2 * U.trace)) ^ 2 / m = U.trace ^ 2 / m := by ring
  linarith

/-- **Equality case of the matrix Riccati inequality**: if the left-hand side of
`riccati_matrix_ineq` is `≥ 0` (hence `= 0`), then `B = (tr(B A⁻¹) / m) A`. -/
theorem riccati_matrix_eq (hm : 0 < m) (A B Rf : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (hH : Bᵀ * A = Aᵀ * B)
    (hE : 0 ≤ 1 / 2 * ((Aᵀ * A)⁻¹ * ((2 : ℝ) • (Bᵀ * B) - Aᵀ * Rf * A - (Aᵀ * Rf * A)ᵀ)).trace -
      1 / 2 * ((Aᵀ * A)⁻¹ * (Bᵀ * A + Aᵀ * B) * ((Aᵀ * A)⁻¹ * (Bᵀ * A + Aᵀ * B))).trace +
      (1 / 2 * ((Aᵀ * A)⁻¹ * (Bᵀ * A + Aᵀ * B)).trace) ^ 2 / m + Rf.trace) :
    B = ((B * A⁻¹).trace / m) • A := by
  rw [riccati_matrix_slack hm A B Rf hA hH] at hE
  have h0 : (((B * A⁻¹) - ((B * A⁻¹).trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ))ᴴ *
        ((B * A⁻¹) - ((B * A⁻¹).trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ))).trace = 0 := by
    have hpos : 0 ≤ (((B * A⁻¹) - ((B * A⁻¹).trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ))ᴴ *
        ((B * A⁻¹) - ((B * A⁻¹).trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ))).trace := by
      simpa using (Matrix.posSemidef_conjTranspose_mul_self
        ((B * A⁻¹) - ((B * A⁻¹).trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ))).trace_nonneg
    have : (((B * A⁻¹) - ((B * A⁻¹).trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ))ᴴ *
        ((B * A⁻¹) - ((B * A⁻¹).trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ))).trace ≤ 0 := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hE
    exact le_antisymm this hpos
  have h1 := trace_conjTranspose_mul_self_eq_zero_iff.mp h0
  have h2 : B * A⁻¹ = ((B * A⁻¹).trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ) :=
    sub_eq_zero.mp h1
  have hdu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  calc B = B * A⁻¹ * A := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hdu, Matrix.mul_one]
    _ = ((B * A⁻¹).trace / m) • A := by
        rw [h2, Matrix.smul_mul, Matrix.one_mul]
        simp [← h2]

end MatrixAlg

section MatrixFrame

variable {m : ℕ}

/-- If `B = c A` then `Bᵀ A + Aᵀ B = (2 u / m) AᵀA` with `u = ½ tr((AᵀA)⁻¹ (Bᵀ A + Aᵀ B))`. -/
lemma gram_deriv_of_eq_smul (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0) (c : ℝ) :
    ((c • A)ᵀ * A + Aᵀ * (c • A) : Matrix (Fin m) (Fin m) ℝ) =
      (2 * (1 / 2 * ((Aᵀ * A)⁻¹ * ((c • A)ᵀ * A + Aᵀ * (c • A))).trace) / m) • (Aᵀ * A) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : IsUnit (Aᵀ * A).det := by
    rw [det_mul, det_transpose]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hA hA)
  have h : ((c • A)ᵀ * A + Aᵀ * (c • A) : Matrix (Fin m) (Fin m) ℝ) = (2 * c) • (Aᵀ * A) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← add_smul, two_mul]
  rw [h, Matrix.mul_smul, nonsing_inv_mul _ hu, trace_smul, trace_one, Fintype.card_fin]
  congr 1
  simp only [smul_eq_mul]
  field_simp

end MatrixFrame

section Frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Equality case of the pointwise Riccati inequality** (frame version of
`riccati_matrix_eq`, copy of the frame reduction of `riccati_pointwise`): if its left-hand side is
`≥ 0` then `G′ = (2 u / m) G`, with `G = gram J`, `G′ = (⟪W i, J j⟫ + ⟪J i, W j⟫)` and
`u = ½ tr(G⁻¹ G′)`. -/
theorem riccati_pointwise_eq {m : ℕ} (hm : 0 < m) (hdim : finrank ℝ V = m + 1)
    (R : AlgCurvatureTensor V) {e : V} (he : ‖e‖ = 1) (J W : Fin m → V)
    (hJe : ∀ i, ⟪J i, e⟫ = 0) (hWe : ∀ i, ⟪W i, e⟫ = 0) (hdet : (gram ℝ J).det ≠ 0)
    (hsym : ∀ i j, ⟪W i, J j⟫ = ⟪J i, W j⟫)
    (hE : 0 ≤ 1 / 2 * ((gram ℝ J)⁻¹ * (of fun i j ↦ -⟪R (J i) e e, J j⟫ + 2 * ⟪W i, W j⟫ -
        ⟪J i, R (J j) e e⟫)).trace -
      1 / 2 * ((gram ℝ J)⁻¹ * (of fun i j ↦ ⟪W i, J j⟫ + ⟪J i, W j⟫) *
        ((gram ℝ J)⁻¹ * (of fun i j ↦ ⟪W i, J j⟫ + ⟪J i, W j⟫))).trace +
      (1 / 2 * ((gram ℝ J)⁻¹ * (of fun i j ↦ ⟪W i, J j⟫ + ⟪J i, W j⟫)).trace) ^ 2 / m +
      R.ricci e e) :
    (of fun i j ↦ ⟪W i, J j⟫ + ⟪J i, W j⟫ : Matrix (Fin m) (Fin m) ℝ) =
      (2 * (1 / 2 * ((gram ℝ J)⁻¹ * (of fun i j ↦ ⟪W i, J j⟫ + ⟪J i, W j⟫)).trace) / m) •
        gram ℝ J := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_first (n := m + 1) (Nat.le_add_left 1 m)
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)) he
  have hb0 : b 0 = e := hb
  set f : Fin m → V := fun k ↦ b k.succ with hf
  have hpar : ∀ x y : V, ⟪y, e⟫ = 0 → ⟪x, y⟫ = ∑ k, ⟪x, f k⟫ * ⟪y, f k⟫ := by
    intro x y hy
    rw [← b.sum_inner_mul_inner x y, Fin.sum_univ_succ, hb0, real_inner_comm y e, hy, mul_zero,
      zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (b k.succ) y]
  set A : Matrix (Fin m) (Fin m) ℝ := of fun k i ↦ ⟪J i, f k⟫ with hA
  set B : Matrix (Fin m) (Fin m) ℝ := of fun k i ↦ ⟪W i, f k⟫ with hB
  set Rf : Matrix (Fin m) (Fin m) ℝ := of fun k l ↦ ⟪R (f l) e e, f k⟫ with hRf
  have hG : gram ℝ J = Aᵀ * A := by
    ext i j
    rw [gram_apply, hpar _ _ (hJe j)]
    simp [A, Matrix.mul_apply]
  have hG1 : (of fun i j ↦ ⟪W i, J j⟫ + ⟪J i, W j⟫ : Matrix (Fin m) (Fin m) ℝ) =
      Bᵀ * A + Aᵀ * B := by
    ext i j
    rw [of_apply, hpar _ _ (hJe j), hpar _ _ (hWe j)]
    simp [A, B, Matrix.mul_apply]
  have hRm : ∀ i j, ⟪R (J i) e e, J j⟫ = (Aᵀ * Rf * A) i j := by
    intro i j
    rw [hpar _ _ (hJe j)]
    simp only [A, Rf, Matrix.mul_apply, transpose_apply, of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [R.inner_jacobiOp_symm, hpar _ _ (hJe i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hG2 : (of fun i j ↦ -⟪R (J i) e e, J j⟫ + 2 * ⟪W i, W j⟫ - ⟪J i, R (J j) e e⟫ :
      Matrix (Fin m) (Fin m) ℝ) = (2 : ℝ) • (Bᵀ * B) - Aᵀ * Rf * A - (Aᵀ * Rf * A)ᵀ := by
    ext i j
    rw [of_apply, ← real_inner_comm (J i), hRm, hRm, hpar _ _ (hWe j)]
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.mul_apply,
      of_apply, smul_eq_mul]
    ring
  have hric : R.ricci e e = Rf.trace := by
    rw [R.ricci_eq_sum b, Fin.sum_univ_succ, hb0, R.self_eq_zero, inner_zero_left, zero_add]
    rfl
  have hAdet : A.det ≠ 0 := by
    intro h0
    apply hdet
    rw [hG, det_mul, det_transpose, h0, mul_zero]
  have hH : Bᵀ * A = Aᵀ * B := by
    ext i j
    have := hsym i j
    rw [hpar _ _ (hJe j), hpar _ _ (hWe j)] at this
    simpa [A, B, Matrix.mul_apply, mul_comm] using this
  rw [hG2, hG1, hG, hric] at hE
  have hBc := riccati_matrix_eq hm A B Rf hAdet hH hE
  rw [hG1, hG]
  have key := gram_deriv_of_eq_smul hm A hAdet ((B * A⁻¹).trace / m)
  rw [← hBc] at key
  exact key

end Frame

section Ray

open Bundle Manifold Function
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M]

/-- **Equality case of `jacobiMeanCurv_riccati`**: if `u′ + u²/m + Ric(γ′, γ′) ≥ 0` at `t ≠ 0`
with `det G(t) ≠ 0`, then `G′(t) = (2 u(t) / m) G(t)` for the Gram matrix of the Jacobi fields. -/
theorem jacobiGramDeriv_eq_of_riccati_eq {m : ℕ} {p : M} {θ : E} {w : Fin m → E} (hm : 0 < m)
    (hdim : Module.finrank ℝ E = m + 1)
    (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0)
    {t : ℝ} (ht : t ∈ geodesicDomain p θ) (ht0 : t ≠ 0)
    (hdet : (jacobiGram (E := E) p θ w t).det ≠ 0)
    (hE : 0 ≤ jacobiMeanCurvDeriv (E := E) p θ w t + jacobiMeanCurv (E := E) p θ w t ^ 2 / m +
      (curvTensor (expMap (E := E) p (t • θ : E))).ricci (radialVel (E := E) p θ t)
        (radialVel (E := E) p θ t)) :
    jacobiGramDeriv (E := E) p θ w t =
      (2 * jacobiMeanCurv (E := E) p θ w t / m) • jacobiGram (E := E) p θ w t := by
  set x := expMap (E := E) p (t • θ : E) with hx
  set e : TangentSpace 𝓘(ℝ, E) x := radialVel (E := E) p θ t with he_def
  set J : Fin m → TangentSpace 𝓘(ℝ, E) x := fun i ↦ jacobiVec (E := E) p θ (w i) t with hJ
  set W : Fin m → TangentSpace 𝓘(ℝ, E) x := fun i ↦ jacobiCovDeriv (E := E) p θ (w i) t
    with hW
  have hloc := fun i j ↦ jacobi_local (E := E) ht (w i) (w j)
  have he : ‖e‖ = 1 := by
    have h1 := inner_dExp_smul_self (E := E) ht
    rw [hθ] at h1
    have h3 : ‖e‖ ^ 2 = 1 := by
      rw [← @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) x) _ _ e]
      exact h1
    rw [← Real.sqrt_sq (norm_nonneg e), h3, Real.sqrt_one]
  have hJe : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (J i) e = 0 := by
    intro i
    have hv : (⟨p, t • θ⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M :=
      smul_mem_expDomain_iff.mpr ht
    have hg := inner_dExp_gauss hv (t • w i)
    have hl : dExp p (t • θ : E) (t • θ) = t • dExp p (t • θ : E) θ := map_smul _ _ _
    rw [hl, real_inner_smul_left] at hg
    have hr : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (t • θ) (t • w i) =
        t * (t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i)) := by
      rw [inner_eq_chartMetric_self, inner_eq_chartMetric_self, map_smul, map_smul]
      simp only [smul_apply, smul_eq_mul]
    rw [hr, hwθ, mul_zero, mul_zero] at hg
    rw [real_inner_comm]
    exact (mul_eq_zero.mp hg).resolve_left ht0
  have hWe : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (W i) e = 0 := fun i ↦ by
    rw [real_inner_comm]
    exact (hloc i i).2.2.2.trans (hwθ i)
  have hsym : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (W i) (J j) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (J i) (W j) := fun i j ↦ (hloc i j).2.2.1
  have hgram : jacobiGram (E := E) p θ w t = gram ℝ J := by
    ext i j; rfl
  have hG1 : jacobiGramDeriv (E := E) p θ w t = of fun i j ↦
      @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (W i) (J j) +
        @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (J i) (W j) := by
    ext i j; exact jacobiGramDeriv_apply ht i j
  have hdet' : (gram ℝ J).det ≠ 0 := hgram ▸ hdet
  have htr : ∀ A B C : Matrix (Fin m) (Fin m) ℝ,
      (-(A * B * A) * B + A * C).trace = (A * C).trace - (A * B * (A * B)).trace := by
    intro A B C
    rw [trace_add, Matrix.neg_mul, trace_neg]
    simp only [Matrix.mul_assoc]
    ring
  simp only [jacobiMeanCurvDeriv, jacobiMeanCurv] at hE
  rw [htr, hgram, hG1, mul_sub] at hE
  have key := riccati_pointwise_eq (V := TangentSpace 𝓘(ℝ, E) x) hm hdim (curvTensor x) he J W
    hJe hWe hdet' hsym hE
  have hu : jacobiMeanCurv (E := E) p θ w t = 1 / 2 * ((gram ℝ J)⁻¹ * of fun i j ↦
      @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (W i) (J j) +
        @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (J i) (W j)).trace := by
    simp only [jacobiMeanCurv]; rw [hgram, hG1]
  rw [hu, hG1, hgram]
  exact key

end Ray

section Scalar

/-- **The `F`-lemmas and backward propagation of equality** (Remark 8.2, first bullet; scalar
form of `riccati_comparison`). Under the hypotheses of `riccati_comparison`, if
`θ / sn_κ^m` is constant on `(a, T)`, `0 ≤ a < T`, then `u = m cs_κ / sn_κ` on all of `(0, T)`.
With `h = θ^{1/m}` and `F = h u sn_κ / m - h cs_κ` one has `F′ ≤ 0`, `F(0⁺) = 0`, hence `F ≤ 0`,
and `(h / sn_κ)′ = F / sn_κ²`; constancy gives `F = 0` on `(a, T)`, and monotonicity propagates
this to `(0, T)`. -/
theorem riccati_rigidity_scalar {m : ℕ} (hm : 0 < m) {κ T a : ℝ} {θ u u' : ℝ → ℝ}
    (hθ : ∀ t ∈ Ioo 0 T, HasDerivAt θ (θ t * u t) t)
    (hu : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t)
    (hric : ∀ t ∈ Ioo 0 T, u' t + u t ^ 2 / m + m * κ ≤ 0)
    (hpos : ∀ t ∈ Ioo 0 T, 0 < θ t)
    (hθ0 : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hu0 : Tendsto (fun t ↦ t * u t) (𝓝[>] 0) (𝓝 m))
    (ha : 0 ≤ a) (haT : a < T)
    (hconst : ∀ s ∈ Ioo a T, ∀ t ∈ Ioo a T, θ s / sn κ s ^ m = θ t / sn κ t ^ m) :
    ∀ t ∈ Ioo 0 T, u t = m * cs κ t / sn κ t := by
  obtain ⟨hsn, -⟩ := riccati_comparison hm hθ hu hric hpos hθ0 hu0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set p : ℝ := (m : ℝ)⁻¹ with hp_def
  have hp : 0 < p := inv_pos.2 hm'
  set h : ℝ → ℝ := fun t ↦ θ t ^ p with h_def
  have hhpos : ∀ t ∈ Ioo 0 T, 0 < h t := fun t ht ↦ Real.rpow_pos_of_pos (hpos t ht) _
  have hh : ∀ t ∈ Ioo 0 T, HasDerivAt h (h t * u t / m) t := by
    intro t ht
    have hθt := hpos t ht
    refine ((hθ t ht).rpow_const (Or.inl hθt.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hθt.ne']
    simp only [h_def, hp_def]
    field_simp
  set h2 : ℝ → ℝ := fun t ↦ h t * u t / m * u t / m + h t * u' t / m with h2_def
  have hh1 : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ h s * u s / m) (h2 t) t := by
    intro t ht
    refine (((hh t ht).mul (hu t ht)).div_const (m : ℝ)).congr_deriv ?_
    simp only [h2_def]; ring
  set F : ℝ → ℝ := fun t ↦ h t * u t / m * sn κ t - h t * cs κ t with F_def
  have hF : ∀ t ∈ Ioo 0 T, HasDerivAt F ((h2 t + κ * h t) * sn κ t) t := by
    intro t ht
    refine (((hh1 t ht).mul (hasDerivAt_sn κ t)).sub ((hh t ht).mul (hasDerivAt_cs κ t))).congr_deriv
      ?_
    ring
  have hF' : ∀ t ∈ Ioo 0 T, h2 t + κ * h t ≤ 0 := by
    intro t ht
    have : h2 t + κ * h t = h t / m * (u' t + u t ^ 2 / m + m * κ) := by
      simp only [h2_def]; field_simp; ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hhpos t ht).le hm'.le) (hric t ht)
  have hFlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hh0 : Tendsto h (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hθ0
      rwa [Real.zero_rpow hp.ne'] at this
    have hsn' : Tendsto (fun t ↦ sn κ t / t) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_sn_div_self κ).mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) ↦ hx.ne')
    have hcs : Tendsto (cs κ) (𝓝[>] 0) (𝓝 1) := by
      have := ((continuous_cs κ).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [cs_zero] at this
    have hbr : Tendsto (fun t ↦ t * u t * (sn κ t / t) / m - cs κ t) (𝓝[>] 0) (𝓝 0) := by
      have := ((hu0.mul hsn').div_const (m : ℝ)).sub hcs
      rwa [mul_one, div_self hm'.ne', sub_self] at this
    have := hh0.mul hbr
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [F_def]
    field_simp
  have hFanti : AntitoneOn F (Ioo 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ (h2 s + κ * h s) * sn κ s)
      (convex_Ioo 0 T) (fun s hs ↦ (hF s hs).continuousAt.continuousWithinAt) (fun s hs ↦ ?_)
      (fun s hs ↦ ?_)
    · rw [interior_Ioo] at hs; exact (hF s hs).hasDerivWithinAt
    · rw [interior_Ioo] at hs
      exact mul_nonpos_of_nonpos_of_nonneg (hF' s hs) (hsn s hs).le
  have hFle : ∀ t ∈ Ioo 0 T, F t ≤ 0 := by
    intro t ht
    refine ge_of_tendsto hFlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hFanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  have hq : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ h s / sn κ s) (F t / sn κ t ^ 2) t := by
    intro t ht
    exact (hh t ht).div (hasDerivAt_sn κ t) (hsn t ht).ne'
  have heq : ∀ t ∈ Ioo 0 T, θ t / sn κ t ^ m = (h t / sn κ t) ^ m := by
    intro t ht
    rw [div_pow]
    congr 1
    exact (Real.rpow_inv_natCast_pow (hpos t ht).le hm.ne').symm
  have hqconst : ∀ s ∈ Ioo a T, ∀ t ∈ Ioo a T, h s / sn κ s = h t / sn κ t := by
    intro s hs t ht
    have hs' : s ∈ Ioo 0 T := ⟨ha.trans_lt hs.1, hs.2⟩
    have ht' : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1, ht.2⟩
    have := hconst s hs t ht
    rw [heq s hs', heq t ht'] at this
    exact (pow_left_inj₀ (div_nonneg (hhpos s hs').le (hsn s hs').le)
      (div_nonneg (hhpos t ht').le (hsn t ht').le) hm.ne').mp this
  have hF0 : ∀ t ∈ Ioo a T, F t = 0 := by
    intro t ht
    have hmem : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1, ht.2⟩
    have hd0 : HasDerivAt (fun s ↦ h s / sn κ s) 0 t :=
      (hasDerivAt_const t (h t / sn κ t)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hqconst s hs t ht)
    have h1 := (hq t hmem).unique hd0
    rcases div_eq_zero_iff.mp h1 with h3 | h3
    · exact h3
    · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.mp h3) (hsn t hmem).ne'
  set t₀ : ℝ := (a + T) / 2 with ht₀
  have ht₀m : t₀ ∈ Ioo a T := ⟨by rw [ht₀]; linarith, by rw [ht₀]; linarith⟩
  have ht₀m' : t₀ ∈ Ioo 0 T := ⟨ha.trans_lt ht₀m.1, ht₀m.2⟩
  have hFall : ∀ t ∈ Ioo 0 T, F t = 0 := by
    intro t ht
    by_cases hta : a < t
    · exact hF0 t ⟨hta, ht.2⟩
    · push Not at hta
      have h1 : F t₀ ≤ F t := hFanti ht ht₀m' (by linarith [ht₀m.1])
      linarith [hFle t ht, hF0 t₀ ht₀m]
  intro t ht
  have h1 := hFall t ht
  have hs := (hsn t ht).ne'
  have hh0 := (hhpos t ht).ne'
  simp only [F_def] at h1
  rw [eq_div_iff hs]
  field_simp at h1
  have h4 : h t * (u t * sn κ t - m * cs κ t) = 0 := by linarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact absurd h5 hh0
  · linarith

end Scalar

end RicciGeometry
