module

public import RicciGeometry.Hodge.PetersenWinkSphere
public import RicciGeometry.Hodge.PetersenWinkBound

/-!
# A uniform bound for the Weitzenböck term from a bound on the curvature tensor

For an algebraic curvature tensor `R` on a finite-dimensional inner product space `V`
(`dim V = N`) with `|⟨R(u,v)w, z⟩| ≤ C ‖u‖ ‖v‖ ‖w‖ ‖z‖`:

* `abs_curvB_self_le`: `|⟨ℜ ξ, ξ⟩| ≤ (C N / 2) ‖ξ‖²` for `ξ ∈ ⋀²V` (write `ξ = ½ ∑ eᵢ ∧ φ(ξ) eᵢ`);
* `abs_inner_weitzenbockCurvature_le`: `|⟨R_p w, w⟩| ≤ (C N / 2) · p N · ‖w‖²`
  (Petersen–Wink Proposition 5.10 and identity (2)).
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem abs_curvB_self_le (R : AlgCurvatureTensor E) (C : ℝ)
    (hC0 : 0 ≤ C)
    (hC : ∀ u v w z : E, |⟪R u v w, z⟫| ≤ C * (‖u‖ * ‖v‖ * ‖w‖ * ‖z‖)) (Ξ : ⋀[ℝ]^2 E) :
    |R.curvB Ξ Ξ| ≤ (C * (finrank ℝ E : ℝ) / 2) * ‖Ξ‖ ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e, e = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = soMap Ξ := ⟨_, rfl⟩
  have hΞ : Ξ = (1 / 2 : ℝ) • ∑ i, wedge2 (e i) (A (e i)) := by
    conv_lhs => rw [← soInv_soMap Ξ]
    rw [soInv_apply, he, hA]
  have hB : R.curvB Ξ Ξ = (1 / 4 : ℝ) * ∑ i, ∑ j, ⟪R (e i) (A (e i)) (A (e j)), e j⟫ := by
    have h1 : ∀ S T : ⋀[ℝ]^2 E, R.curvB ((1 / 2 : ℝ) • S) ((1 / 2 : ℝ) • T) =
        (1 / 4 : ℝ) * R.curvB S T := fun S T ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    have h2 : R.curvB (∑ i, wedge2 (e i) (A (e i))) (∑ j, wedge2 (e j) (A (e j))) =
        ∑ i, ∑ j, ⟪R (e i) (A (e i)) (A (e j)), e j⟫ := by
      simp only [map_sum, LinearMap.sum_apply]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [wedge2_apply, wedge2_apply, R.curvB_ιMulti]
    calc R.curvB Ξ Ξ = R.curvB ((1 / 2 : ℝ) • ∑ i, wedge2 (e i) (A (e i)))
          ((1 / 2 : ℝ) • ∑ j, wedge2 (e j) (A (e j))) := by rw [← hΞ]
      _ = _ := by rw [h1, h2]
  have hnorm : ‖Ξ‖ ^ 2 = 1 / 2 * ∑ i, ‖A (e i)‖ ^ 2 := by
    rw [hA]; exact norm_sq_eq_half_sum Ξ e
  rw [hB, abs_mul]
  have hterm : ∀ i j, |⟪R (e i) (A (e i)) (A (e j)), e j⟫| ≤ C * (‖A (e i)‖ * ‖A (e j)‖) := by
    intro i j
    refine (hC _ _ _ _).trans (le_of_eq ?_)
    rw [e.norm_eq_one, e.norm_eq_one]; ring
  have hsum : |∑ i, ∑ j, ⟪R (e i) (A (e i)) (A (e j)), e j⟫| ≤
      C * (∑ i, ‖A (e i)‖) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, ⟪R (e i) (A (e i)) (A (e j)), e j⟫|
        ≤ ∑ i, ∑ j, C * (‖A (e i)‖ * ‖A (e j)‖) :=
          Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ hterm i j)
      _ = C * (∑ i, ‖A (e i)‖) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  have hcs : (∑ i, ‖A (e i)‖) ^ 2 ≤ (finrank ℝ E : ℝ) * ∑ i, ‖A (e i)‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (finrank ℝ E)))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖A (e i)‖)
    simpa using this
  have h14 : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
  rw [h14]
  have hfin : (0 : ℝ) ≤ ∑ i, ‖A (e i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : C * (∑ i, ‖A (e i)‖) ^ 2 ≤ C * ((finrank ℝ E : ℝ) * ∑ i, ‖A (e i)‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hcs hC0
  rw [hnorm]
  nlinarith [hsum, h3]

/-- **Pointwise bound for the Weitzenböck term.** -/
theorem abs_inner_weitzenbockCurvature_le (R : AlgCurvatureTensor E) (C : ℝ)
    (hC0 : 0 ≤ C)
    (hC : ∀ u v w z : E, |⟪R u v w, z⟫| ≤ C * (‖u‖ * ‖v‖ * ‖w‖ * ‖z‖)) (p : ℕ)
    (w : ⋀[ℝ]^p E) :
    |⟪weitzenbockCurvature p R w, w⟫| ≤
      (C * (finrank ℝ E : ℝ) / 2) * ((p : ℝ) * (finrank ℝ E : ℝ)) * ‖w‖ ^ 2 := by
  obtain ⟨-, -, Ξ, lam, -, hΞ⟩ := exercise_5_8 R
  have hL0 : 0 ≤ C * (finrank ℝ E : ℝ) / 2 := by positivity
  have hlam : ∀ α, |lam α| ≤ C * (finrank ℝ E : ℝ) / 2 := fun α ↦ by
    have h1 : R.curvB (Ξ α) (Ξ α) = lam α := by
      rw [← R.inner_curvOp, hΞ, real_inner_smul_left, real_inner_self_eq_norm_sq, Ξ.norm_eq_one]
      simp
    have := abs_curvB_self_le R C hC0 hC (Ξ α)
    rw [h1, Ξ.norm_eq_one] at this
    simpa using this
  rw [(proposition_5_10 R Ξ lam hΞ p).2 w]
  have hS := sum_norm_sq_wedgeDeriv_soMap Ξ p w
  calc |∑ α, lam α * ‖wedgeDeriv p (soMap (Ξ α)) w‖ ^ 2|
      ≤ ∑ α, |lam α * ‖wedgeDeriv p (soMap (Ξ α)) w‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α, (C * (finrank ℝ E : ℝ) / 2) * ‖wedgeDeriv p (soMap (Ξ α)) w‖ ^ 2 :=
        Finset.sum_le_sum fun α _ ↦ by
          rw [abs_mul, abs_pow, abs_norm]
          exact mul_le_mul_of_nonneg_right (hlam α) (sq_nonneg _)
    _ = (C * (finrank ℝ E : ℝ) / 2) * ((p : ℝ) * ((finrank ℝ E : ℝ) - p) * ‖w‖ ^ 2) := by
        rw [← Finset.mul_sum, hS]
    _ ≤ (C * (finrank ℝ E : ℝ) / 2) * ((p : ℝ) * (finrank ℝ E : ℝ)) * ‖w‖ ^ 2 := by
        have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        have : (p : ℝ) * ((finrank ℝ E : ℝ) - p) * ‖w‖ ^ 2 ≤
            (p : ℝ) * (finrank ℝ E : ℝ) * ‖w‖ ^ 2 := by
          have : (0 : ℝ) ≤ (p : ℝ) * p * ‖w‖ ^ 2 := by positivity
          nlinarith
        calc _ ≤ (C * (finrank ℝ E : ℝ) / 2) * ((p : ℝ) * (finrank ℝ E : ℝ) * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left this hL0
          _ = _ := by ring

end RicciGeometry
