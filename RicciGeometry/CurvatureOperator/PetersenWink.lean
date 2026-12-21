module

public import RicciGeometry.CurvatureOperator.SoMap
public import RicciGeometry.CurvatureOperator.CurvOp
public import RicciGeometry.CurvatureOperator.DerivSkew

/-!
# Proposition 5.10 (Petersen–Wink) and Note 5.14 (pointwise half)

Lecture notes, pp. 27 and 29.  For an orthonormal eigenbasis `Ξ_α` of the curvature operator
(`ℜ Ξ_α = λ_α Ξ_α`), the Weitzenböck term is `R_p = -∑ λ_α D(φ Ξ_α)²`, hence
`⟨R_p w, w⟩ = ∑ λ_α ‖D(φ Ξ_α) w‖²`; if `ℜ ≥ 0` then `⟨R_p w, w⟩ ≥ 0`.
The key identity is
`R(u,v) = -φ(ℜ(u ∧ v))`.
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem inner_wedge2_wedge2 (X Y Z W : E) :
    ⟪wedge2 X Y, wedge2 Z W⟫ = ⟪X, Z⟫ * ⟪Y, W⟫ - ⟪X, W⟫ * ⟪Y, Z⟫ := by
  rw [wedge2_apply, wedge2_apply, inner_ιMulti_ιMulti, Matrix.det_fin_two]
  simp
  ring

/-- `⟨φ ξ w, z⟩ = -⟨ξ, z ∧ w⟩`. -/
theorem inner_soMap_apply (ξ : ⋀[ℝ]^2 E) (w z : E) :
    ⟪soMap ξ w, z⟫ = -⟪ξ, wedge2 z w⟫ := by
  induction ξ using wedge2_induction with
  | h0 => simp
  | hadd a b ha hb => simp [inner_add_left, ha, hb]; ring
  | hsmul c a ha => simp [inner_smul_left, ha]
  | hgen X Y =>
    rw [← wedge2_apply, soMap_wedge2, inner_wedge2_wedge2, inner_sub_left, inner_smul_left,
      inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm z X, real_inner_comm z Y, real_inner_comm w X, real_inner_comm w Y]
    ring

/-- `R(u,v) = -φ(ℜ(u ∧ v))`. -/
theorem op_eq_neg_soMap_curvOp (R : AlgCurvatureTensor E) (u v : E) :
    R.op u v = -soMap (R.curvOp (wedge2 u v)) := by
  refine LinearMap.ext fun w ↦ ext_inner_right ℝ fun z ↦ ?_
  rw [LinearMap.neg_apply, inner_neg_left, inner_soMap_apply, neg_neg, wedge2_apply,
    wedge2_apply, R.inner_curvOp_ιMulti]
  rfl

/-- `∑_{ij} ⟨ξ, e_i ∧ e_j⟩ rankOne e_i e_j = φ ξ`. -/
theorem sum_inner_wedge2_rankOne {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (ξ : ⋀[ℝ]^2 E) :
    ∑ i, ∑ j, ⟪ξ, wedge2 (b i) (b j)⟫ • rankOne (b i) (b j) = soMap ξ := by
  induction ξ using wedge2_induction with
  | h0 => simp
  | hadd a c ha hc =>
    simp only [map_add, inner_add_left, add_smul, Finset.sum_add_distrib]
    rw [ha, hc]
  | hsmul c a ha =>
    simp only [map_smul, inner_smul_left, RCLike.conj_to_real, mul_smul, ← Finset.smul_sum]
    rw [ha]
  | hgen X Y =>
    rw [← wedge2_apply]
    ext w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply, inner_wedge2_wedge2,
      soMap_wedge2]
    have h1 : ∀ i j, (⟪X, b i⟫ * ⟪Y, b j⟫ - ⟪X, b j⟫ * ⟪Y, b i⟫) • (⟪b i, w⟫ • b j) =
        (⟪X, b i⟫ * ⟪b i, w⟫) • (⟪Y, b j⟫ • b j) - (⟪Y, b i⟫ * ⟪b i, w⟫) • (⟪X, b j⟫ • b j) :=
      fun i j ↦ by
        rw [smul_smul, smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
    have e1 : ∀ A : E, ∑ i, ⟪A, b i⟫ * ⟪b i, w⟫ = ⟪A, w⟫ := fun A ↦ by
      simpa using b.sum_inner_mul_inner A w
    have e2 : ∀ A : E, ∑ j, ⟪A, b j⟫ • b j = A := fun A ↦ by
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (b.sum_repr' A)
      rw [real_inner_comm]
    simp only [h1, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, e1, e2]

theorem curvOp_wedge2_eq_sum (R : AlgCurvatureTensor E) {ι : Type*} [Fintype ι]
    (Ξ : OrthonormalBasis ι ℝ (⋀[ℝ]^2 E)) (lam : ι → ℝ) (hΞ : ∀ α, R.curvOp (Ξ α) = lam α • Ξ α)
    (ξ : ⋀[ℝ]^2 E) : R.curvOp ξ = ∑ α, (lam α * ⟪Ξ α, ξ⟫) • Ξ α := by
  conv_lhs => rw [← Ξ.sum_repr' (R.curvOp ξ)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← R.curvOp_isSymmetric (Ξ α) ξ, hΞ, inner_smul_left]
  simp

theorem wedgeDeriv_soMap_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (p : ℕ)
    (ξ : ⋀[ℝ]^2 E) :
    wedgeDeriv p (soMap ξ) =
      ∑ i, ∑ j, ⟪ξ, wedge2 (b i) (b j)⟫ • wedgeDeriv p (rankOne (b i) (b j)) := by
  rw [← sum_inner_wedge2_rankOne b ξ]
  change wedgeDerivₗ p _ = _
  simp only [map_sum, map_smul]
  rfl

/-- **Proposition 5.10** (Petersen–Wink), for every orthonormal eigenbasis of `ℜ`. -/
theorem proposition_5_10 (R : AlgCurvatureTensor E) {ι : Type*} [Fintype ι]
    (Ξ : OrthonormalBasis ι ℝ (⋀[ℝ]^2 E)) (lam : ι → ℝ) (hΞ : ∀ α, R.curvOp (Ξ α) = lam α • Ξ α)
    (p : ℕ) :
    weitzenbockCurvature p R =
        -∑ α, lam α • (wedgeDeriv p (soMap (Ξ α)) ∘ₗ wedgeDeriv p (soMap (Ξ α))) ∧
      ∀ w : ⋀[ℝ]^p E, ⟪weitzenbockCurvature p R w, w⟫ =
        ∑ α, lam α * ‖wedgeDeriv p (soMap (Ξ α)) w‖ ^ 2 := by
  have key : weitzenbockCurvature p R =
      -∑ α, lam α • (wedgeDeriv p (soMap (Ξ α)) ∘ₗ wedgeDeriv p (soMap (Ξ α))) := by
    set b := stdOrthonormalBasis ℝ E
    rw [weitzenbockCurvature_eq_sum R b, weitzenbockSum]
    have h1 : ∀ i j, wedgeDeriv p (R.op (b i) (b j)) =
        -∑ α, (lam α * ⟪Ξ α, wedge2 (b i) (b j)⟫) • wedgeDeriv p (soMap (Ξ α)) := fun i j ↦ by
      rw [op_eq_neg_soMap_curvOp, curvOp_wedge2_eq_sum R Ξ lam hΞ]
      change wedgeDerivₗ p _ = _
      simp only [map_neg, map_sum, map_smul]
      rfl
    have h2 : ∀ α, lam α • (wedgeDeriv p (soMap (Ξ α)) ∘ₗ wedgeDeriv p (soMap (Ξ α))) =
        ∑ i, ∑ j, (lam α * ⟪Ξ α, wedge2 (b i) (b j)⟫) •
          (wedgeDeriv p (rankOne (b i) (b j)) ∘ₗ wedgeDeriv p (soMap (Ξ α))) := fun α ↦ by
      refine LinearMap.ext fun w ↦ ?_
      have hD := congrArg (fun T ↦ T (wedgeDeriv p (soMap (Ξ α)) w))
        (wedgeDeriv_soMap_eq_sum b p (Ξ α))
      simp only [LinearMap.sum_apply, LinearMap.smul_apply] at hD
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply]
      rw [hD, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul]
    have h3 : ∀ i j, wedgeDeriv p (rankOne (b i) (b j)) ∘ₗ wedgeDeriv p (R.op (b i) (b j)) =
        -∑ α, (lam α * ⟪Ξ α, wedge2 (b i) (b j)⟫) •
          (wedgeDeriv p (rankOne (b i) (b j)) ∘ₗ wedgeDeriv p (soMap (Ξ α))) := fun i j ↦ by
      rw [h1]
      refine LinearMap.ext fun w ↦ ?_
      simp [map_sum, LinearMap.sum_apply]
    simp only [h3, h2, Finset.sum_neg_distrib]
    congr 1
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  refine ⟨key, fun w ↦ ?_⟩
  have hskew := fun α ↦ inner_wedgeDeriv_skew (p := p) (soMap (Ξ α)) (soMap_skew (Ξ α))
  rw [key, LinearMap.neg_apply, inner_neg_left, LinearMap.sum_apply, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [LinearMap.smul_apply, inner_smul_left, LinearMap.comp_apply, hskew α, real_inner_self_eq_norm_sq]
  simp

/-- **Note 5.14**, pointwise half: nonnegative curvature operator gives `⟨R_p w, w⟩ ≥ 0`. -/
theorem note_5_14_pointwise (R : AlgCurvatureTensor E) (hR : ∀ ξ, 0 ≤ ⟪R.curvOp ξ, ξ⟫) (p : ℕ)
    (w : ⋀[ℝ]^p E) : 0 ≤ ⟪weitzenbockCurvature p R w, w⟫ := by
  obtain ⟨-, -, Ξ, lam, -, hΞ⟩ := exercise_5_8 R
  rw [(proposition_5_10 R Ξ lam hΞ p).2 w]
  refine Finset.sum_nonneg fun α _ ↦ mul_nonneg ?_ (sq_nonneg _)
  have h := hR (Ξ α)
  rw [hΞ α, inner_smul_left, real_inner_self_eq_norm_sq, Ξ.orthonormal.1 α] at h
  simpa using h

end RicciGeometry
