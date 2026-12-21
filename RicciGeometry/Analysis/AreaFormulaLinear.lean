module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities

/-!
# Linear algebra for the area inequality

Ingredients of the Jacobian bound `J_u ≤ L^n` used in the area inequality on manifolds:

* `det_inner_sq_eq_det_gram_mul` — for `v, w : Fin n → E`, `E` of dimension `n`:
  `det(⟨v_i, w_j⟩)² = det(gram v) · det(gram w)` (Cauchy–Binet in equal dimension);
* `prod_le_pow_of_sum_le` — AM–GM: `∏ z_i ≤ c^n` if `z ≥ 0` and `∑ z_i ≤ n c`;
* `det_gram_le_pow` — `det(gram v) ≤ L^{2n}` when `‖v_i‖ ≤ L` (a weak Hadamard inequality,
  through the eigenvalues of the positive semidefinite Gram matrix);
* `abs_det_inner_le` — `|det(⟨v_i, w_j⟩)| ≤ L^n √det(gram w)` when `‖v_i‖ ≤ L`.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped RealInnerProductSpace

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The coordinate matrix `V i k = ⟪b k, v i⟫` of a family in an orthonormal basis. -/
theorem inner_eq_coord_mul_transpose {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (v w : Fin n → E) :
    (Matrix.of fun i j ↦ ⟪v i, w j⟫) =
      (Matrix.of fun i k ↦ ⟪b k, v i⟫) * (Matrix.of fun j k ↦ ⟪b k, w j⟫)ᵀ := by
  ext i j
  rw [Matrix.mul_apply, of_apply, ← b.sum_inner_mul_inner (v i) (w j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [transpose_apply, of_apply, of_apply, real_inner_comm (v i) (b k)]

/-- **Cauchy–Binet in equal dimension**: `det(⟨v_i, w_j⟩)² = det(gram v) det(gram w)`. -/
theorem det_inner_sq_eq_det_gram_mul {n : ℕ} (hn : Module.finrank ℝ E = n)
    (v w : Fin n → E) :
    (Matrix.of fun i j ↦ ⟪v i, w j⟫).det ^ 2 = (gram ℝ v).det * (gram ℝ w).det := by
  let b : OrthonormalBasis (Fin n) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  have hv : gram ℝ v = Matrix.of fun i j ↦ ⟪v i, v j⟫ := rfl
  have hw : gram ℝ w = Matrix.of fun i j ↦ ⟪w i, w j⟫ := rfl
  rw [hv, hw, inner_eq_coord_mul_transpose b, inner_eq_coord_mul_transpose b v v,
    inner_eq_coord_mul_transpose b w w]
  simp only [det_mul, det_transpose]
  ring

/-- **AM–GM** in product form: `∏ z_i ≤ c^n` when `z_i ≥ 0` and `∑ z_i ≤ n c`. -/
theorem prod_le_pow_of_sum_le {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) {c : ℝ}
    (hsum : ∑ i, z i ≤ n * c) : ∏ i, z i ≤ c ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hamgm := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (fun _ ↦ (n : ℝ)⁻¹) z (fun _ _ ↦ by positivity) (by simp [hn'.ne']) (fun i _ ↦ hz i)
  have hrhs : ∑ i, (n : ℝ)⁻¹ * z i ≤ c := by
    rw [← Finset.mul_sum]
    calc (n : ℝ)⁻¹ * ∑ i, z i ≤ (n : ℝ)⁻¹ * (n * c) := by gcongr
      _ = c := by field_simp
  have h1 : ∏ i, z i ^ ((n : ℝ)⁻¹) ≤ c := hamgm.trans hrhs
  have h0 : 0 ≤ ∏ i, z i ^ ((n : ℝ)⁻¹) :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hz i) _
  calc ∏ i, z i = ∏ i, (z i ^ ((n : ℝ)⁻¹)) ^ n := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Real.rpow_inv_natCast_pow (hz i) hn.ne']
    _ = (∏ i, z i ^ ((n : ℝ)⁻¹)) ^ n := by rw [Finset.prod_pow]
    _ ≤ c ^ n := pow_le_pow_left₀ h0 h1 n

omit [FiniteDimensional ℝ E] in
/-- **Weak Hadamard inequality**: if `‖v_i‖ ≤ L` for all `i`, then `det(gram v) ≤ (L²)^n`. -/
theorem det_gram_le_pow {n : ℕ} (v : Fin n → E) {L : ℝ} (hL : ∀ i, ‖v i‖ ≤ L) :
    (gram ℝ v).det ≤ (L ^ 2) ^ n := by
  have hpsd := posSemidef_gram ℝ v
  have hH := hpsd.isHermitian
  rw [hH.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  refine prod_le_pow_of_sum_le _ (fun i ↦ hpsd.eigenvalues_nonneg i) ?_
  have htr := hH.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at htr
  rw [← htr]
  have : (gram ℝ v).trace = ∑ i, ‖v i‖ ^ 2 := by
    simp [Matrix.trace, gram]
  rw [this]
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin n, L ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hL i) 2
    _ = n * L ^ 2 := by simp

/-- **Jacobian bound**: in an `n`-dimensional inner product space, if `‖v_i‖ ≤ L`, then
`|det(⟨v_i, w_j⟩)| ≤ L^n √det(gram w)`. -/
theorem abs_det_inner_le {n : ℕ} (hn : Module.finrank ℝ E = n) (v w : Fin n → E) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ i, ‖v i‖ ≤ L) :
    |(Matrix.of fun i j ↦ ⟪v i, w j⟫).det| ≤ L ^ n * √(gram ℝ w).det := by
  have hsq := det_inner_sq_eq_det_gram_mul hn v w
  have hw0 : 0 ≤ (gram ℝ w).det := (posSemidef_gram ℝ w).det_nonneg
  have hv0 : 0 ≤ (gram ℝ v).det := (posSemidef_gram ℝ v).det_nonneg
  have hvL := det_gram_le_pow v hL
  rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_mul hv0]
  gcongr
  calc √(gram ℝ v).det ≤ √((L ^ 2) ^ n) := Real.sqrt_le_sqrt hvL
    _ = L ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg hL0 n)]

end RicciGeometry
