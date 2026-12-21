module

public import RicciGeometry.CurvatureOperator.PetersenWink
public import RicciGeometry.CurvatureOperator.WeitzenbockConstant

/-!
# Petersen–Wink, Exercise (2): `∑_α ‖D_{φ Ξ_α} ω‖² = p (n - p) ‖ω‖²`

Lecture notes, Theorem 5.11 and the exercise after Proposition 5.10 (pp. 27–28).  For an
orthonormal basis `Ξ_α` of `⋀²V`, `V` of dimension `n`, and `ω ∈ ⋀^p V`: the algebraic curvature
tensor of constant curvature one has curvature operator `ℜ = id` and `R_p = p (n - p) id`;
Proposition 5.10 then expresses `⟨R_p ω, ω⟩` as the left-hand side.
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The algebraic curvature tensor of constant sectional curvature one:
`R(u,v)w = ⟨v,w⟩u - ⟨u,w⟩v`. -/
def unitCurv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : AlgCurvatureTensor E where
  toFun := LinearMap.mk₂ ℝ (fun u v : E ↦ -(soMap (wedge2 u v)))
    (fun u u' v ↦ by simp [map_add]; abel)
    (fun c u v ↦ by simp [map_smul])
    (fun u v v' ↦ by simp [map_add]; abel)
    (fun c u v ↦ by simp [map_smul])
  antisymm' u v w := by
    simp [soMap_wedge2]
  skew' u v w z := by
    simp only [LinearMap.mk₂_apply, LinearMap.neg_apply, soMap_wedge2, inner_neg_left,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm z u, real_inner_comm z v, real_inner_comm w u, real_inner_comm w v]
    ring
  bianchi' u v w := by
    simp only [LinearMap.mk₂_apply, LinearMap.neg_apply, soMap_wedge2]
    rw [real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
    module

theorem unitCurv_apply (u v w : E) :
    unitCurv E u v w = ⟪v, w⟫ • u - ⟪u, w⟫ • v := by
  show -(soMap (wedge2 u v) w) = _
  rw [soMap_wedge2]
  module

theorem unitCurv_curvOp : (unitCurv E).curvOp = LinearMap.id := by
  symm
  apply (unitCurv E).curvOp_unique
  intro X Y Z W
  rw [LinearMap.id_apply, ← wedge2_apply, ← wedge2_apply, inner_wedge2_wedge2, unitCurv_apply,
    inner_sub_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  ring

theorem unitCurv_sect (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    (unitCurv E).sect u v = 1 := by
  have h : (unitCurv E).sect u v = ⟪u, u⟫ * ⟪v, v⟫ - ⟪v, u⟫ * ⟪u, v⟫ := by
    show ⟪unitCurv E u v v, u⟫ = _
    rw [unitCurv_apply, inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm u v]
    ring
  rw [h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm, huv]
  norm_num

/-- **Petersen–Wink, identity (2).** For an orthonormal basis `Ξ_α` of `⋀²E` and every
`p`-vector `w`, `∑_α ‖D_{φ Ξ_α} w‖² = p (n - p) ‖w‖²`, `n = dim E`. -/
theorem sum_norm_sq_wedgeDeriv_soMap {ι : Type*} [Fintype ι]
    (Ξ : OrthonormalBasis ι ℝ (⋀[ℝ]^2 E)) (p : ℕ) (w : ⋀[ℝ]^p E) :
    ∑ α, ‖wedgeDeriv p (soMap (Ξ α)) w‖ ^ 2 =
      (p : ℝ) * ((finrank ℝ E : ℝ) - p) * ‖w‖ ^ 2 := by
  have hΞ : ∀ α, (unitCurv E).curvOp (Ξ α) = (fun _ ↦ (1 : ℝ)) α • Ξ α := fun α ↦ by
    rw [unitCurv_curvOp]; simp
  have h1 := (proposition_5_10 (unitCurv E) Ξ (fun _ ↦ 1) hΞ p).2 w
  have h2 := exercise_4_6_three (unitCurv E) 1 unitCurv_sect p
  rw [h2] at h1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, one_mul] at h1
  simpa only [one_mul] using h1.symm

end RicciGeometry
