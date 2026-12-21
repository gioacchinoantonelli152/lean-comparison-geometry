module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace ReifenbergCheegerColding

/-- An entrywise bound gives the correct square-root dimension norm bound. -/
theorem norm_le_sqrt_dim_mul_of_coordinate_bound (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i, |x i| ≤ M) : ‖x‖ ≤ Real.sqrt n * M := by
  apply (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Real.sqrt_nonneg _) hM)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i : Fin n, x i ^ 2 ≤ ∑ _i : Fin n, M ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr (hx i)
    _ = (n : ℝ) * M ^ 2 := by simp

/-- The Euclidean operator norm is bounded by n times a uniform entry bound.
This is the dimension factor needed to repair source equation (4.1). -/
theorem opNorm_le_dim_mul_of_entry_bound (n : ℕ)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {M : ℝ} (hM : 0 ≤ M)
    (hentry : ∀ i j, |(T (EuclideanSpace.basisFun (Fin n) ℝ j)) i| ≤ M) :
    ‖T‖ ≤ (n : ℝ) * M := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hrow (i : Fin n) : ‖T.adjoint (e i)‖ ≤ Real.sqrt n * M := by
    apply norm_le_sqrt_dim_mul_of_coordinate_bound n _ hM
    intro j
    calc
      |(T.adjoint (e i)) j| = |(T (e j)) i| := by
        rw [← EuclideanSpace.basisFun_inner, T.adjoint_inner_right,
          real_inner_comm, EuclideanSpace.basisFun_inner]
      _ ≤ M := hentry i j
  apply T.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hM)
  intro x
  have hcoord (i : Fin n) : |(T x) i| ≤ (Real.sqrt n * M) * ‖x‖ := by
    rw [← EuclideanSpace.basisFun_inner, ← T.adjoint_inner_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg x))
  calc
    ‖T x‖ ≤ Real.sqrt n * ((Real.sqrt n * M) * ‖x‖) :=
      norm_le_sqrt_dim_mul_of_coordinate_bound n _ (by positivity) hcoord
    _ = ((n : ℝ) * M) * ‖x‖ := by
      rw [← mul_assoc, ← mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- A two-dimensional all-ones operator refutes the printed sqrt(n) factor. -/
theorem exists_operator_refuting_sqrt_dim_factor :
    ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ‖T‖ = 2 ∧
      (∀ i j, (T (EuclideanSpace.basisFun (Fin 2) ℝ j)) i = 1) ∧
      1 < ‖T‖ / Real.sqrt 2 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => 1)
  let T := InnerProductSpace.rankOne ℝ v v
  have hv : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [v, Fin.sum_univ_two]
  have hT : ‖T‖ = 2 := by
    rw [InnerProductSpace.norm_rankOne]
    simpa only [pow_two] using hv
  refine ⟨T, hT, ?_, ?_⟩
  · intro i j
    change inner ℝ v (EuclideanSpace.basisFun (Fin 2) ℝ j) * v i = 1
    rw [EuclideanSpace.inner_basisFun_real]
    norm_num [v]
  · rw [hT]
    apply (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mpr
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hp := Real.sqrt_nonneg (2 : ℝ)
    nlinarith only [hs, hp]

end ReifenbergCheegerColding
