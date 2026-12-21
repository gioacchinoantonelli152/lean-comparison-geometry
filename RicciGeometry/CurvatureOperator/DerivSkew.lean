module

public import RicciGeometry.CurvatureOperator.WedgeGen

/-!
# Skew-adjointness of the derivation extension `wedgeDeriv p A`

For `A, B : E →ₗ E` with `⟨A u, v⟩ = ⟨u, B v⟩`, the derivation extensions satisfy
`⟨D_A x, y⟩ = ⟨x, D_B y⟩` on `⋀[ℝ]^p E` (Gram determinants and the adjugate identity
`tr (adj M · G)` computed by rows and by columns).  In particular `D_A` is skew-adjoint when
`A` is skew-adjoint (used in Proposition 5.10, Petersen–Wink).
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

section Matrix

variable {p : ℕ}

/-- `∑ᵢ det (M with column i replaced by column i of G) = ∑ₗ det (M with row l replaced by row l
of G)` (both are `tr (adj M · G)`). -/
theorem sum_det_updateCol_eq_sum_det_updateRow (M G : Matrix (Fin p) (Fin p) ℝ) :
    ∑ i, (M.updateCol i (fun a ↦ G a i)).det = ∑ l, (M.updateRow l (G l)).det := by
  have hc : ∀ i, (M.updateCol i (fun a ↦ G a i)).det = ∑ a, M.adjugate i a * G a i := fun i ↦ by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  have hr : ∀ l, (M.updateRow l (G l)).det = ∑ a, M.adjugate a l * G l a := fun l ↦ by
    rw [← Matrix.det_transpose, ← Matrix.updateCol_transpose, ← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp only [hc, hr]
  exact Finset.sum_comm

end Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ℕ}

theorem inner_wedgeDeriv_ιMulti (A B : E →ₗ[ℝ] E) (hAB : ∀ u v, ⟪A u, v⟫ = ⟪u, B v⟫)
    (v w : Fin p → E) :
    ⟪wedgeDeriv p A (ιMulti ℝ p v), ιMulti ℝ p w⟫ =
      ⟪ιMulti ℝ p v, wedgeDeriv p B (ιMulti ℝ p w)⟫ := by
  classical
  rw [wedgeDeriv_ιMulti, wedgeDeriv_ιMulti, sum_inner, inner_sum]
  simp only [inner_ιMulti_ιMulti]
  set M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun a b ↦ ⟪v b, w a⟫ with hM
  set G : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun a b ↦ ⟪A (v b), w a⟫ with hG
  have h1 : ∀ i, (Matrix.of fun a b ↦ ⟪Function.update v i (A (v i)) b, w a⟫) =
      M.updateCol i (fun a ↦ G a i) := fun i ↦ by
    ext a b
    by_cases hb : b = i
    · subst hb; simp [hG]
    · simp [hM, Function.update_of_ne hb, Matrix.updateCol_ne hb]
  have h2 : ∀ l, (Matrix.of fun a b ↦ ⟪v b, Function.update w l (B (w l)) a⟫) =
      M.updateRow l (G l) := fun l ↦ by
    ext a b
    by_cases ha : a = l
    · subst ha; simp [hG, hAB]
    · simp [hM, Function.update_of_ne ha, Matrix.updateRow_ne ha]
  simp only [h1, h2]
  exact sum_det_updateCol_eq_sum_det_updateRow M G

/-- The derivation extension of the adjoint is the adjoint of the derivation extension. -/
theorem inner_wedgeDeriv_adjoint (A B : E →ₗ[ℝ] E) (hAB : ∀ u v, ⟪A u, v⟫ = ⟪u, B v⟫)
    (x y : ⋀[ℝ]^p E) : ⟪wedgeDeriv p A x, y⟫ = ⟪x, wedgeDeriv p B y⟫ := by
  induction x using wedge_induction generalizing y with
  | h0 => simp
  | hadd a b ha hb => simp [inner_add_left, ha, hb]
  | hsmul c a ha => simp [inner_smul_left, ha]
  | hgen v =>
    induction y using wedge_induction with
    | h0 => simp
    | hadd a b ha hb => simp [inner_add_right, ha, hb]
    | hsmul c a ha => simp [inner_smul_right, ha]
    | hgen w => exact inner_wedgeDeriv_ιMulti A B hAB v w

/-- **Skew-adjointness of the derivation extension**: if `A` is skew-adjoint, then so
is `wedgeDeriv p A` on `⋀[ℝ]^p E`. -/
theorem inner_wedgeDeriv_skew (A : E →ₗ[ℝ] E) (hA : ∀ u v : E, ⟪A u, v⟫ = -⟪u, A v⟫)
    (x y : ⋀[ℝ]^p E) : ⟪wedgeDeriv p A x, y⟫ = -⟪x, wedgeDeriv p A y⟫ := by
  have hneg : wedgeDeriv p (-A) = -wedgeDeriv p A := (wedgeDerivₗ p).map_neg A
  have h := inner_wedgeDeriv_adjoint A (-A) (fun u v ↦ by simp [hA]) x y
  rw [hneg] at h
  simpa using h

end RicciGeometry
