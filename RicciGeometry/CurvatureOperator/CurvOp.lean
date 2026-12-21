module

public import RicciGeometry.CurvatureOperator.WedgeGen
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Exercise 5.8: the curvature operator `ℜ : Λ²E → Λ²E`

Lecture notes, p. 27 (Exercise 5.8): `⟨ℜ(X∧Y), Z∧W⟩ = ⟨R(X,Y)W, Z⟩` defines a self-adjoint operator
on `Λ²E`, hence has an orthonormal eigenbasis with eigenvalues `λ₁ ≤ ⋯ ≤ λ_{(n choose 2)}`.

Construction: `curvHat : Λ²E → End E` is the lift of `(X,Y) ↦ R(X,Y)`; for fixed `ξ` the map
`(Z,W) ↦ ⟨curvHat ξ W, Z⟩` is alternating (because `curvHat ξ` is skew), giving a bilinear form
`curvB` on `Λ²E`; `curvOp` is the operator representing `curvB` (via an orthonormal basis).
The declarations live in the namespace `IntermediateCurvature.AlgCurvatureTensor` so that
`R.curvOp` works for `R : AlgCurvatureTensor E`.
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace IntermediateCurvature

namespace AlgCurvatureTensor

open RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : AlgCurvatureTensor E)

/-- The alternating map `(X,Y) ↦ R(X,Y)` into `End E`. -/
def curvAlt : E [⋀^Fin 2]→ₗ[ℝ] (E →ₗ[ℝ] E) where
  toFun v := R.toFun (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i
    · simp
    · simp
  map_update_smul' v i c x := by
    fin_cases i
    · simp
    · simp
  map_eq_zero_of_eq' v i j h hne := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · simp only [Fin.zero_eta, Fin.mk_one] at h
      show R.toFun (v 0) (v 1) = 0
      rw [← h]; ext w; exact R.self_eq_zero _ _
    · simp only [Fin.zero_eta, Fin.mk_one] at h
      show R.toFun (v 0) (v 1) = 0
      rw [h]; ext w; exact R.self_eq_zero _ _
    · exact absurd rfl hne

/-- `Λ²E → End E`, `X ∧ Y ↦ R(X,Y)`. -/
def curvHat : ⋀[ℝ]^2 E →ₗ[ℝ] (E →ₗ[ℝ] E) := alternatingMapLinearEquiv R.curvAlt

omit [FiniteDimensional ℝ E] in
theorem curvHat_ιMulti (X Y : E) : R.curvHat (ιMulti ℝ 2 ![X, Y]) = R.toFun X Y := by
  rw [curvHat, alternatingMapLinearEquiv_apply_ιMulti]
  rfl

omit [FiniteDimensional ℝ E] in
theorem curvHat_skew (ξ : ⋀[ℝ]^2 E) (w z : E) :
    ⟪R.curvHat ξ w, z⟫ = -⟪R.curvHat ξ z, w⟫ := by
  induction ξ using wedge2_induction with
  | h0 => simp
  | hadd a b ha hb => simp [inner_add_left, ha, hb]; ring
  | hsmul c a ha => simp [inner_smul_left, ha]
  | hgen X Y => rw [curvHat_ιMulti]; exact R.skew X Y w z

/-- For fixed `ξ`, the alternating map `(Z,W) ↦ ⟨curvHat ξ W, Z⟩`. -/
def curvAlt₂ (ξ : ⋀[ℝ]^2 E) : E [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v := ⟪R.curvHat ξ (v 1), v 0⟫
  map_update_add' v i x y := by
    fin_cases i
    · simp [inner_add_right]
    · simp [inner_add_left]
  map_update_smul' v i c x := by
    fin_cases i
    · simp [real_inner_smul_right]
    · simp [real_inner_smul_left]
  map_eq_zero_of_eq' v i j h hne := by
    have hz : ∀ w : E, ⟪R.curvHat ξ w, w⟫ = 0 := fun w ↦ by
      have := R.curvHat_skew ξ w w; linarith
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · simp only [Fin.zero_eta, Fin.mk_one] at h
      show ⟪R.curvHat ξ (v 1), v 0⟫ = 0
      rw [← h]; exact hz _
    · simp only [Fin.zero_eta, Fin.mk_one] at h
      show ⟪R.curvHat ξ (v 1), v 0⟫ = 0
      rw [h]; exact hz _
    · exact absurd rfl hne

/-- For fixed `ξ`, the linear form `Z ∧ W ↦ ⟨curvHat ξ W, Z⟩` on `Λ²E`. -/
def curvForm (ξ : ⋀[ℝ]^2 E) : ⋀[ℝ]^2 E →ₗ[ℝ] ℝ := alternatingMapLinearEquiv (R.curvAlt₂ ξ)

omit [FiniteDimensional ℝ E] in
theorem curvForm_ιMulti (ξ : ⋀[ℝ]^2 E) (Z W : E) :
    R.curvForm ξ (ιMulti ℝ 2 ![Z, W]) = ⟪R.curvHat ξ W, Z⟫ := by
  rw [curvForm, alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The bilinear form `(ξ, η) ↦ ⟨ℜ ξ, η⟩` on `Λ²E`. -/
def curvB : ⋀[ℝ]^2 E →ₗ[ℝ] ⋀[ℝ]^2 E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun ξ η ↦ R.curvForm ξ η)
    (fun ξ ξ' η ↦ by
      induction η using wedge2_induction with
      | h0 => simp
      | hadd a b ha hb => simp only [map_add, ha, hb]; ring
      | hsmul c a ha => simp only [map_smul, ha, smul_eq_mul]; ring
      | hgen Z W => simp only [curvForm_ιMulti, map_add, LinearMap.add_apply, inner_add_left])
    (fun c ξ η ↦ by
      induction η using wedge2_induction with
      | h0 => simp
      | hadd a b ha hb => simp only [map_add, ha, hb, smul_eq_mul]; ring
      | hsmul d a ha => simp only [map_smul, ha, smul_eq_mul]; ring
      | hgen Z W => simp only [curvForm_ιMulti, map_smul, LinearMap.smul_apply, inner_smul_left,
          smul_eq_mul, RCLike.conj_to_real])
    (fun ξ η η' ↦ map_add _ _ _)
    (fun c ξ η ↦ map_smul _ _ _)

omit [FiniteDimensional ℝ E] in
theorem curvB_ιMulti (X Y Z W : E) :
    R.curvB (ιMulti ℝ 2 ![X, Y]) (ιMulti ℝ 2 ![Z, W]) = ⟪R X Y W, Z⟫ := by
  show R.curvForm _ _ = _
  rw [curvForm_ιMulti, curvHat_ιMulti]

/-- The curvature operator `ℜ` (Exercise 5.8): `⟨ℜ(X∧Y), Z∧W⟩ = ⟨R(X,Y)W, Z⟩`. -/
def curvOp : ⋀[ℝ]^2 E →ₗ[ℝ] ⋀[ℝ]^2 E :=
  ∑ i, (R.curvB.flip (stdOrthonormalBasis ℝ (⋀[ℝ]^2 E) i)).smulRight
    (stdOrthonormalBasis ℝ (⋀[ℝ]^2 E) i)

theorem inner_curvOp (ξ η : ⋀[ℝ]^2 E) : ⟪R.curvOp ξ, η⟫ = R.curvB ξ η := by
  obtain ⟨b, hb⟩ : ∃ b, b = stdOrthonormalBasis ℝ (⋀[ℝ]^2 E) := ⟨_, rfl⟩
  have h : ⟪R.curvOp ξ, η⟫ = ∑ i, R.curvB ξ (b i) * ⟪b i, η⟫ := by
    subst hb
    simp [curvOp, sum_inner, inner_smul_left]
  rw [h]
  conv_rhs => rw [← b.sum_repr' η]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, mul_comm]

theorem inner_curvOp_ιMulti (X Y Z W : E) :
    ⟪R.curvOp (ιMulti ℝ 2 ![X, Y]), ιMulti ℝ 2 ![Z, W]⟫ = ⟪R X Y W, Z⟫ := by
  rw [inner_curvOp, curvB_ιMulti]

theorem curvOp_unique (T : ⋀[ℝ]^2 E →ₗ[ℝ] ⋀[ℝ]^2 E)
    (hT : ∀ X Y Z W : E,
      ⟪T (ιMulti ℝ 2 ![X, Y]), ιMulti ℝ 2 ![Z, W]⟫ = ⟪R X Y W, Z⟫) : T = R.curvOp := by
  refine LinearMap.ext fun ξ ↦ ext_inner_right ℝ fun η ↦ ?_
  induction ξ using wedge2_induction generalizing η with
  | h0 => simp
  | hadd a b ha hb => simp [inner_add_left, ha, hb]
  | hsmul c a ha => simp [inner_smul_left, ha]
  | hgen X Y =>
    induction η using wedge2_induction with
    | h0 => simp
    | hadd a b ha hb => simp [inner_add_right, ha, hb]
    | hsmul c a ha => simp [inner_smul_right, ha]
    | hgen Z W => rw [hT, inner_curvOp_ιMulti]

theorem curvOp_isSymmetric : R.curvOp.IsSymmetric := fun ξ η ↦ by
  induction ξ using wedge2_induction generalizing η with
  | h0 => simp
  | hadd a b ha hb => simp [inner_add_left, ha, hb]
  | hsmul c a ha => simp [inner_smul_left, ha]
  | hgen X Y =>
    induction η using wedge2_induction with
    | h0 => simp
    | hadd a b ha hb => simp [inner_add_right, ha, hb]
    | hsmul c a ha => simp [inner_smul_right, ha]
    | hgen Z W =>
      have key : ⟪R X Y W, Z⟫ = ⟪R Z W Y, X⟫ := by
        rw [R.pair_symm X Y W Z, R.antisymm W Z X, inner_neg_left, R.skew Z W X Y, neg_neg]
      calc ⟪R.curvOp (ιMulti ℝ 2 ![X, Y]), ιMulti ℝ 2 ![Z, W]⟫ = ⟪R X Y W, Z⟫ :=
            inner_curvOp_ιMulti R X Y Z W
        _ = ⟪R Z W Y, X⟫ := key
        _ = ⟪R.curvOp (ιMulti ℝ 2 ![Z, W]), ιMulti ℝ 2 ![X, Y]⟫ :=
            (inner_curvOp_ιMulti R Z W X Y).symm
        _ = _ := real_inner_comm _ _

end AlgCurvatureTensor

end IntermediateCurvature

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exercise 5.8.** Uniqueness, self-adjointness, ordered orthonormal eigenbasis of the curvature
operator `ℜ`. -/
theorem exercise_5_8 (R : AlgCurvatureTensor E) :
    (∀ T : ⋀[ℝ]^2 E →ₗ[ℝ] ⋀[ℝ]^2 E,
      (∀ X Y Z W : E, ⟪T (ιMulti ℝ 2 ![X, Y]), ιMulti ℝ 2 ![Z, W]⟫ = ⟪R X Y W, Z⟫) →
        T = R.curvOp) ∧
    R.curvOp.IsSymmetric ∧
    ∃ (Ξ : OrthonormalBasis (Fin ((finrank ℝ E).choose 2)) ℝ (⋀[ℝ]^2 E))
      (lam : Fin ((finrank ℝ E).choose 2) → ℝ),
      Monotone lam ∧ ∀ α, R.curvOp (Ξ α) = lam α • Ξ α := by
  have hsym := R.curvOp_isSymmetric
  have hn : finrank ℝ (⋀[ℝ]^2 E) = (finrank ℝ E).choose 2 := exteriorPower.finrank_eq ℝ E 2
  refine ⟨R.curvOp_unique, hsym, (hsym.eigenvectorBasis hn).reindex Fin.revPerm,
    fun α ↦ hsym.eigenvalues hn (Fin.rev α), ?_, fun α ↦ ?_⟩
  · intro a b hab
    exact hsym.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hab)
  · simp

end RicciGeometry
