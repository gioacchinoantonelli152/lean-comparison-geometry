module

public import RicciGeometry.CurvatureOperator.WedgeGen

/-!
# Exercise 5.9: `Λ²V ≃ so(V)`

Lecture notes, p. 27 (Exercise 5.9): for an inner product space `V`, the map
`X ∧ Y ↦ (z ↦ ⟨X,z⟩Y − ⟨Y,z⟩X)` identifies `Λ²V` with `so(V) = {A | ⟨Au,v⟩ = −⟨u,Av⟩}`.
`soMap` is the lift of the alternating map `(X,Y) ↦ rankOne X Y − rankOne Y X`; the inverse on
`so(V)` is `A ↦ ½ ∑ᵢ eᵢ ∧ A eᵢ`.
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The alternating map `(X, Y) ↦ rankOne X Y − rankOne Y X` on `Fin 2 → E`. -/
def soAlt : E [⋀^Fin 2]→ₗ[ℝ] (E →ₗ[ℝ] E) where
  toFun v := rankOne (v 0) (v 1) - rankOne (v 1) (v 0)
  map_update_add' v i x y := by
    fin_cases i
    · simp [rankOne_add_left, rankOne_add_right]; abel
    · simp [rankOne_add_left, rankOne_add_right]; abel
  map_update_smul' v i c x := by
    fin_cases i
    · simp [rankOne_smul_left, rankOne_smul_right, smul_sub]
    · simp [rankOne_smul_left, rankOne_smul_right, smul_sub]
  map_eq_zero_of_eq' v i j h hne := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · simp only [Fin.zero_eta, Fin.mk_one] at h
      simp [h]
    · simp only [Fin.zero_eta, Fin.mk_one] at h
      simp [h]
    · exact absurd rfl hne

/-- `Λ²V → End V`, `X ∧ Y ↦ (z ↦ ⟨X,z⟩Y − ⟨Y,z⟩X)` (Exercise 5.9). -/
def soMap : ⋀[ℝ]^2 E →ₗ[ℝ] (E →ₗ[ℝ] E) := alternatingMapLinearEquiv soAlt

theorem soMap_ιMulti (X Y z : E) :
    soMap (ιMulti ℝ 2 ![X, Y]) z = ⟪X, z⟫ • Y - ⟪Y, z⟫ • X := by
  rw [soMap, alternatingMapLinearEquiv_apply_ιMulti]
  simp [soAlt]

theorem soMap_wedge2 (X Y z : E) : soMap (wedge2 X Y) z = ⟪X, z⟫ • Y - ⟪Y, z⟫ • X :=
  soMap_ιMulti X Y z

/-- `soMap ξ` is skew-adjoint. -/
theorem soMap_skew (ξ : ⋀[ℝ]^2 E) (x y : E) : ⟪soMap ξ x, y⟫ = -⟪x, soMap ξ y⟫ := by
  induction ξ using wedge2_induction with
  | h0 => simp
  | hadd a b ha hb => simp [inner_add_left, inner_add_right, ha, hb]; ring
  | hsmul c a ha => simp [inner_smul_left, inner_smul_right, ha]
  | hgen X Y =>
    simp only [soMap_ιMulti, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm X x, real_inner_comm Y x]
    ring

/-- The inverse of `soMap` on `so(E)`: `A ↦ ½ ∑ᵢ eᵢ ∧ A eᵢ`. -/
def soInv : (E →ₗ[ℝ] E) →ₗ[ℝ] ⋀[ℝ]^2 E :=
  (1 / 2 : ℝ) • ∑ i, (wedge2 ((stdOrthonormalBasis ℝ E) i)) ∘ₗ
    (LinearMap.applyₗ ((stdOrthonormalBasis ℝ E) i))

theorem soInv_apply (A : E →ₗ[ℝ] E) :
    soInv A = (1 / 2 : ℝ) • ∑ i, wedge2 ((stdOrthonormalBasis ℝ E) i)
      (A ((stdOrthonormalBasis ℝ E) i)) := by
  simp [soInv]

theorem soInv_soMap (ξ : ⋀[ℝ]^2 E) : soInv (soMap ξ) = ξ := by
  induction ξ using wedge2_induction with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha => simp [ha]
  | hgen X Y =>
    obtain ⟨b, hb⟩ : ∃ b, b = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
    have h1 : ∀ i, wedge2 (b i) (soMap (ιMulti ℝ 2 ![X, Y]) (b i)) =
        ⟪X, b i⟫ • wedge2 (b i) Y - ⟪Y, b i⟫ • wedge2 (b i) X := fun i ↦ by
      rw [soMap_ιMulti, map_sub, map_smul, map_smul]
    have hX : ∑ i, ⟪X, b i⟫ • wedge2 (b i) Y = wedge2 X Y := by
      have := b.sum_repr' X
      conv_rhs => rw [← this]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm]
    have hY : ∑ i, ⟪Y, b i⟫ • wedge2 (b i) X = wedge2 Y X := by
      have := b.sum_repr' Y
      conv_rhs => rw [← this]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm]
    rw [soInv_apply, ← hb]
    simp only [h1, Finset.sum_sub_distrib, hX, hY]
    rw [wedge2_apply Y X, ιMulti_two_swap, wedge2_apply X Y, sub_neg_eq_add, ← two_smul ℝ,
      smul_smul]
    norm_num

theorem soMap_injective : Function.Injective (soMap (E := E)) := fun a b h ↦ by
  rw [← soInv_soMap a, ← soInv_soMap b, h]

theorem soMap_soInv (A : E →ₗ[ℝ] E) (hA : ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫) :
    soMap (soInv A) = A := by
  obtain ⟨b, hb⟩ : ∃ b, b = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  ext z
  rw [soInv_apply, ← hb, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  simp only [soMap_wedge2]
  have h1 : ∑ i, ⟪b i, z⟫ • A (b i) = A z := by
    conv_rhs => rw [← b.sum_repr' z]
    simp only [map_sum, map_smul]
  have h2 : ∑ i, ⟪A (b i), z⟫ • b i = -A z := by
    have : ∀ i, ⟪A (b i), z⟫ • b i = -(⟪b i, A z⟫ • b i) := fun i ↦ by
      rw [hA, neg_smul]
    simp only [this, Finset.sum_neg_distrib, b.sum_repr']
  simp only [Finset.sum_sub_distrib, h1, h2]
  rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- **Exercise 5.9.** `Λ²V ≃ so(V)`: the map `X ∧ Y ↦ (z ↦ ⟨X,z⟩Y − ⟨Y,z⟩X)` is injective with
range the skew-adjoint endomorphisms. -/
theorem exercise_5_9 :
    Function.Injective (soMap (E := E)) ∧
      Set.range (soMap (E := E)) = {A | ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫} := by
  refine ⟨soMap_injective, Set.ext fun A ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨ξ, rfl⟩ x y
    exact soMap_skew ξ x y
  · intro hA
    exact ⟨soInv A, soMap_soInv A hA⟩

end RicciGeometry
