module

public import IntermediateCurvature.Foundations.CurvatureAlgebra

/-!
# Constant sectional curvature determines the curvature tensor

For an
algebraic curvature tensor `R` on an inner product space, if `R.sect u v = k` for all orthonormal
pairs, then `R(u,v)w = k (⟨v,w⟩ u - ⟨u,w⟩ v)` for all `u, v, w`.

The proof polarizes: `T = R - k R₁` is a real-valued 4-tensor with the algebraic curvature
symmetries and `T(u,v,v,u) = 0`; `tensor_zero_of_diag_zero` shows that such a tensor vanishes.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

section Polarization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- A multi-additive real 4-tensor with the symmetries of the Riemann tensor and vanishing
`F(u,v,v,u)` vanishes. -/
theorem tensor_zero_of_diag_zero (F : E → E → E → E → ℝ)
    (a1 : ∀ u u' v w z, F (u + u') v w z = F u v w z + F u' v w z)
    (a2 : ∀ u v v' w z, F u (v + v') w z = F u v w z + F u v' w z)
    (a3 : ∀ u v w w' z, F u v (w + w') z = F u v w z + F u v w' z)
    (a4 : ∀ u v w z z', F u v w (z + z') = F u v w z + F u v w z')
    (hA : ∀ u v w z, F u v w z = -F v u w z) (hS : ∀ u v w z, F u v w z = -F u v z w)
    (hB : ∀ u v w z, F u v w z + F v w u z + F w u v z = 0)
    (h0 : ∀ u v, F u v v u = 0) (u v w z : E) : F u v w z = 0 := by
  have hP := pair_symm_of_identities F hA hS hB
  have step1 : ∀ u v w, F u v v w = 0 := by
    intro u v w
    have h := h0 (u + w) v
    rw [a1, a4, a4, h0 u v, h0 w v] at h
    have e1 := hP w v v u
    have e2 := hS v u w v
    have e3 := hA v u v w
    linarith
  have step2 : ∀ u v x w, F u v x w + F u x v w = 0 := by
    intro u v x w
    have h := step1 u (v + x) w
    rw [a2, a3, a3, step1 u v w, step1 u x w] at h
    linarith
  have h1 := hB u v w z
  have e1 := hA v w u z
  have e2 := step2 v w u z
  have e3 := hA w u v z
  have e4 := step2 u w v z
  have e5 := hA u w v z
  have e6 := hA w v u z
  have e7 := step2 w v u z
  have e8 := hA w u v z
  have e9 := step2 w u v z
  have e10 := step2 v u w z
  have e11 := hA v u w z
  have e12 := step2 u v w z
  linarith

end Polarization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sectional curvature of an algebraic curvature tensor is quadratic-homogeneous. -/
lemma AlgCurvatureTensor.sect_smul_smul (R : AlgCurvatureTensor E) (c d : ℝ) (u v : E) :
    R.sect (c • u) (d • v) = c ^ 2 * d ^ 2 * R.sect u v := by
  simp only [AlgCurvatureTensor.sect, map_smul, LinearMap.smul_apply,
    inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- **Constant sectional curvature.** If `R.sect u v = k` for all orthonormal pairs `u, v`, then
`R(u,v)w = k (⟨v,w⟩ u - ⟨u,w⟩ v)` for all `u, v, w`. -/
theorem constCurv_of_sect (R : AlgCurvatureTensor E) (k : ℝ)
    (hk : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 → R.sect u v = k) (u v w : E) :
    R u v w = k • (⟪v, w⟫ • u - ⟪u, w⟫ • v) := by
  -- homogeneous form on orthogonal pairs
  have hk' : ∀ u v : E, ⟪u, v⟫ = 0 → R.sect u v = k * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    intro u v huv
    by_cases hu : u = 0
    · subst hu; simp [AlgCurvatureTensor.sect]
    by_cases hv : v = 0
    · subst hv; simp [AlgCurvatureTensor.sect]
    have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have h := hk (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) (by rw [norm_smul]; simp [hu'])
      (by rw [norm_smul]; simp [hv']) (by rw [inner_smul_left, inner_smul_right, huv]; simp)
    rw [AlgCurvatureTensor.sect_smul_smul] at h
    field_simp at h
    linarith
  let F : E → E → E → E → ℝ := fun u v w z ↦
    ⟪R u v w, z⟫ - k * (⟪v, w⟫ * ⟪u, z⟫ - ⟪u, w⟫ * ⟪v, z⟫)
  have hFa : ∀ u v w z, F u v w z = -F v u w z := by
    intro u v w z
    simp only [F, R.antisymm u v w, inner_neg_left]
    ring
  have hFs : ∀ u v w z, F u v w z = -F u v z w := by
    intro u v w z
    simp only [F, R.skew u v w z]
    ring
  have hFb : ∀ u v w z, F u v w z + F v w u z + F w u v z = 0 := by
    intro u v w z
    have h := congrArg (fun t ↦ ⟪t, z⟫) (R.bianchi u v w)
    simp only [inner_add_left, inner_zero_left] at h
    simp only [F, real_inner_comm u v, real_inner_comm v w, real_inner_comm u w]
    linarith
  -- F(u,u,·,·) = 0 and F(·,·,u,u) = 0
  have hF1 : ∀ u w z, F u u w z = 0 := by
    intro u w z
    have := hFa u u w z
    linarith
  have hF2 : ∀ u v w, F u v w w = 0 := by
    intro u v w
    have := hFs u v w w
    linarith
  have hFadd1 : ∀ u u' v w z, F (u + u') v w z = F u v w z + F u' v w z := by
    intro u u' v w z
    simp only [F, map_add, LinearMap.add_apply, inner_add_left]
    ring
  have hFadd2 : ∀ u v v' w z, F u (v + v') w z = F u v w z + F u v' w z := by
    intro u v v' w z
    simp only [F, map_add, LinearMap.add_apply, inner_add_left]
    ring
  have hFadd3 : ∀ u v w w' z, F u v (w + w') z = F u v w z + F u v w' z := by
    intro u v w w' z
    simp only [F, map_add, inner_add_left, inner_add_right]
    ring
  have hFadd4 : ∀ u v w z z', F u v w (z + z') = F u v w z + F u v w z' := by
    intro u v w z z'
    simp only [F, inner_add_right]
    ring
  -- F(u,v,v,u) = 0 for orthogonal u, v
  have hFo : ∀ u v, ⟪u, v⟫ = 0 → F u v v u = 0 := by
    intro u v huv
    have h := hk' u v huv
    have h2 : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have h3 : ⟪u, u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    simp only [F, AlgCurvatureTensor.sect] at h ⊢
    rw [real_inner_comm v u] at *
    rw [h, h2, h3, huv]
    ring
  -- F(u,v,v,u) = 0 for all u, v
  have h0 : ∀ u v, F u v v u = 0 := by
    intro u v
    by_cases hu : u = 0
    · subst hu; simp only [F]; simp
    have huu : ⟪u, u⟫ ≠ 0 := by simpa using hu
    set c : ℝ := ⟪u, v⟫ / ⟪u, u⟫ with hc
    set v' : E := v - c • u with hv'
    have horth : ⟪u, v'⟫ = 0 := by
      rw [hv', inner_sub_right, inner_smul_right, hc]
      field_simp
      ring
    have hv : v = v' + c • u := by rw [hv']; abel
    have hcu : ∀ x y z : E, F x y z (c • u) = c * F x y z u := by
      intro x y z
      simp only [F, inner_smul_right]
      ring
    have hcu2 : ∀ x y z : E, F x (c • u) y z = c * F x u y z := by
      intro x y z
      simp only [F, map_smul, LinearMap.smul_apply, inner_smul_left, conj_trivial]
      ring
    have hcu3 : ∀ x y z : E, F x y (c • u) z = c * F x y u z := by
      intro x y z
      simp only [F, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hv]
    simp only [hFadd2, hFadd3, hcu2, hcu3, hFo u v' horth, hF1, hF2, mul_zero, add_zero]
  refine ext_inner_right ℝ fun z ↦ ?_
  have h := tensor_zero_of_diag_zero F hFadd1 hFadd2 hFadd3 hFadd4 hFa hFs hFb h0 u v w z
  simp only [F] at h
  rw [inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  linarith

end RicciGeometry
