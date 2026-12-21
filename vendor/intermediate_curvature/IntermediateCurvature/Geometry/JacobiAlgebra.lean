module

public import IntermediateCurvature.Geometry.Riccati
public import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The Riccati inequality for Gram matrices of Jacobi fields: pointwise algebra (BG3, part 4)

Frame-free form of the matrix Riccati inequality. In a real inner product space `V` of dimension
`m + 1` with a unit vector `e` (the velocity), let `J, W : Fin m → V` be orthogonal to `e`
(Jacobi fields and their covariant derivatives), with `G = gram J` invertible and
`H_ij = ⟪W i, J j⟫` symmetric. With `G1 = H + Hᵀ` and
`G2_ij = -⟪R(J_i,e)e, J_j⟫ + 2⟪W_i, W_j⟫ - ⟪J_i, R(J_j,e)e⟫` (the first and second derivatives
of the Gram matrix, `JacobiExp.lean`), the function `u = ½ tr(G⁻¹ G')` satisfies

`u' + u² / m + Ric(e, e) ≤ 0`,  where `u' = ½ tr(G⁻¹ G'') - ½ tr(G⁻¹ G' G⁻¹ G')`

(`riccati_pointwise`). Proof: expand in an orthonormal basis `(e, f₁, …, f_m)`; with
`A_ki = ⟪J_i, f_k⟫`, `B_ki = ⟪W_i, f_k⟫` one has `G = AᵀA`, `H = BᵀA`, `⟪W_i,W_j⟫ = (BᵀB)_ij`,
`⟪R(J_i,e)e,J_j⟫ = (Aᵀ R_f A)_ij`, `tr R_f = Ric(e,e)`, and with `U = B A⁻¹` (symmetric):
`u = tr U`, `u' = -tr U² - tr R_f`, `(tr U)² ≤ m tr U²` (`riccati_matrix_ineq`).
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped RealInnerProductSpace

namespace IntermediateCurvature

/-! ### Matrix algebra -/

section MatrixAlg

variable {m : ℕ}

/-- **The matrix Riccati inequality** in a non-parallel orthonormal frame. -/
theorem riccati_matrix_ineq (hm : 0 < m) (A B Rf : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (hH : Bᵀ * A = Aᵀ * B) :
    1 / 2 * ((Aᵀ * A)⁻¹ * ((2 : ℝ) • (Bᵀ * B) - Aᵀ * Rf * A - (Aᵀ * Rf * A)ᵀ)).trace -
      1 / 2 * ((Aᵀ * A)⁻¹ * (Bᵀ * A + Aᵀ * B) * ((Aᵀ * A)⁻¹ * (Bᵀ * A + Aᵀ * B))).trace +
      (1 / 2 * ((Aᵀ * A)⁻¹ * (Bᵀ * A + Aᵀ * B)).trace) ^ 2 / m + Rf.trace ≤ 0 := by
  have hdu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hdtu : IsUnit Aᵀ.det := by rwa [det_transpose]
  have hGinv : (Aᵀ * A)⁻¹ = A⁻¹ * Aᵀ⁻¹ := mul_inv_rev Aᵀ A
  set U := B * A⁻¹ with hU
  -- `U` is symmetric
  have hUsym : Uᵀ = U := by
    rw [hU, transpose_mul, transpose_nonsing_inv]
    calc Aᵀ⁻¹ * Bᵀ = Aᵀ⁻¹ * (Bᵀ * A) * A⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hdu, Matrix.mul_one]
      _ = Aᵀ⁻¹ * (Aᵀ * B) * A⁻¹ := by rw [hH]
      _ = B * A⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdtu, Matrix.one_mul]
  -- the basic identities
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
  have hsq := trace_sq_le_card_mul_trace_mul_self U hUsym
  rw [Fintype.card_fin] at hsq
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_smul, trace_smul, e1, e2,
    e3, e4, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_smul, e5, e6]
  simp only [smul_eq_mul]
  have : U.trace ^ 2 / m ≤ (U * U).trace := by
    rw [div_le_iff₀ hm']; linarith
  have h2 : (1 / 2 * (2 * U.trace)) ^ 2 / m = U.trace ^ 2 / m := by ring
  linarith

end MatrixAlg

/-! ### Pointwise Riccati inequality for Gram matrices -/

section Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- `⟪R(x,e)e, y⟫ = ⟪R(y,e)e, x⟫`. -/
lemma AlgCurvatureTensor.inner_jacobiOp_symm (R : AlgCurvatureTensor V) (x e y : V) :
    ⟪R x e e, y⟫ = ⟪R y e e, x⟫ := by
  rw [R.pair_symm, R.antisymm, inner_neg_left, R.skew, neg_neg]

/-- **Pointwise Riccati inequality** for the Gram matrix of Jacobi fields (see module doc). -/
theorem riccati_pointwise {m : ℕ} (hm : 0 < m) (hdim : finrank ℝ V = m + 1)
    (R : AlgCurvatureTensor V) {e : V} (he : ‖e‖ = 1) (J W : Fin m → V)
    (hJe : ∀ i, ⟪J i, e⟫ = 0) (hWe : ∀ i, ⟪W i, e⟫ = 0) (hdet : (gram ℝ J).det ≠ 0)
    (hsym : ∀ i j, ⟪W i, J j⟫ = ⟪J i, W j⟫) :
    1 / 2 * ((gram ℝ J)⁻¹ * (of fun i j ↦ -⟪R (J i) e e, J j⟫ + 2 * ⟪W i, W j⟫ -
        ⟪J i, R (J j) e e⟫)).trace -
      1 / 2 * ((gram ℝ J)⁻¹ * (of fun i j ↦ ⟪W i, J j⟫ + ⟪J i, W j⟫) *
        ((gram ℝ J)⁻¹ * (of fun i j ↦ ⟪W i, J j⟫ + ⟪J i, W j⟫))).trace +
      (1 / 2 * ((gram ℝ J)⁻¹ * (of fun i j ↦ ⟪W i, J j⟫ + ⟪J i, W j⟫)).trace) ^ 2 / m +
      R.ricci e e ≤ 0 := by
  -- an orthonormal basis `(e, f₁, …, f_m)`
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_first (n := m + 1) (Nat.le_add_left 1 m)
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)) he
  have hb0 : b 0 = e := hb
  set f : Fin m → V := fun k ↦ b k.succ with hf
  -- Parseval for vectors orthogonal to `e`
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
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.mul_apply, of_apply,
      smul_eq_mul]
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
  rw [hG2, hG1, hG, hric]
  exact riccati_matrix_ineq hm A B Rf hAdet hH

end Pointwise

end IntermediateCurvature
