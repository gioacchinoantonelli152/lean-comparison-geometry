module

public import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The intermediate curvature `C_k(W)` in an arbitrary basis of `W`

Pointwise algebra behind Lemma 2.4 (7)–(8) of the paper, in basis-free form. For a `k`-plane
`W` with an adapted orthonormal basis `e` and **any** basis `θ_1, …, θ_k` of `W` with Gram matrix
`G = (⟪θ_a, θ_b⟫)`:

`2 C_k(W) = 2 Σ_{a,b} G^{ab} Ric(θ_a, θ_b) - Σ_{a,b,c,d} G^{ac} G^{bd} ⟪R(θ_a, θ_b) θ_d, θ_c⟫`

(`two_mul_defSum_eq_gram` for an algebraic curvature tensor, `two_mul_intermediateSum_eq_gram`
for the Riemann tensor at a point). The proof uses the orthogonal projection onto `W` written
through the inverse Gram matrix (`gramProj`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Module Matrix
open scoped RealInnerProductSpace Manifold ContDiff

namespace IntermediateCurvature

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ}

/-- The orthogonal projection onto `span θ`, through the inverse Gram matrix:
`π w = Σ_{a,c} G^{ac} ⟪θ_c, w⟫ θ_a`. -/
def gramProj (θ : Fin k → V) : V →ₗ[ℝ] V :=
  ∑ a, ∑ c, (gram ℝ θ)⁻¹ a c • rankOne (θ c) (θ a)

lemma gramProj_apply (θ : Fin k → V) (w : V) :
    gramProj θ w = ∑ a, ∑ c, ((gram ℝ θ)⁻¹ a c * ⟪θ c, w⟫) • θ a := by
  simp only [gramProj, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  refine Fintype.sum_congr _ _ fun a ↦ Fintype.sum_congr _ _ fun c ↦ ?_
  rw [rankOne_apply, smul_smul]

lemma gramProj_self {θ : Fin k → V} (hθ : LinearIndependent ℝ θ) (d : Fin k) :
    gramProj θ (θ d) = θ d := by
  have hdet : IsUnit (gram ℝ θ).det :=
    Ne.isUnit (det_gram_ne_zero_iff_linearIndependent.mpr hθ)
  have hinv := nonsing_inv_mul (gram ℝ θ) hdet
  rw [gramProj_apply]
  have h : ∀ a, ∑ c, (gram ℝ θ)⁻¹ a c * ⟪θ c, θ d⟫ = if a = d then 1 else 0 := by
    intro a
    have := congrFun (congrFun hinv a) d
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa only [gram_apply] using this
  simp_rw [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']
  simp

lemma gramProj_of_mem_span {θ : Fin k → V} (hθ : LinearIndependent ℝ θ) {w : V}
    (hw : w ∈ Submodule.span ℝ (Set.range θ)) : gramProj θ w = w := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  simp only [map_sum, map_smul, gramProj_self hθ]

lemma gramProj_of_orth {θ : Fin k → V} {w : V} (hw : ∀ c, ⟪θ c, w⟫ = 0) : gramProj θ w = 0 := by
  simp [gramProj_apply, hw]

/-- Trace of a bilinear form over `span θ`: `Σ_i β(π e_i, e_i) = Σ_{a,c} G^{ac} β(θ_a, θ_c)`. -/
lemma sum_bilin_gramProj {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (θ : Fin k → V) (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ i, β (gramProj θ (b i)) (b i) = ∑ a, ∑ c, (gram ℝ θ)⁻¹ a c * β (θ a) (θ c) := by
  have hθ : ∀ c, θ c = ∑ i, ⟪θ c, b i⟫ • b i := fun c ↦ by
    conv_lhs => rw [← b.sum_repr' (θ c)]
    simp_rw [real_inner_comm (θ c)]
  simp_rw [gramProj_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun c ↦ ?_
  conv_rhs => rw [hθ c]
  simp_rw [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  ring

/-- Reordering of the quadruple sum. -/
lemma sum4_reorder {ι : Type*} [Fintype ι] (g : Fin k → Fin k → ℝ) (X : ι → Fin k → Fin k → ℝ)
    (Y : Fin k → Fin k → Fin k → Fin k → ℝ)
    (hX : ∀ b d, ∑ i, X i b d = ∑ a, ∑ c, g a c * Y a b c d) :
    ∑ i, ∑ b, ∑ d, g b d * X i b d = ∑ a, ∑ b, ∑ c, ∑ d, g a c * g b d * Y a b c d := by
  calc ∑ i, ∑ b, ∑ d, g b d * X i b d = ∑ b, ∑ i, ∑ d, g b d * X i b d := Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ i, g b d * X i b d := Fintype.sum_congr _ _ fun b ↦ Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ a, ∑ c, g a c * g b d * Y a b c d := by
        refine Fintype.sum_congr _ _ fun b ↦ Fintype.sum_congr _ _ fun d ↦ ?_
        rw [← Finset.mul_sum, hX, Finset.mul_sum]
        refine Fintype.sum_congr _ _ fun a ↦ ?_
        rw [Finset.mul_sum]
        refine Fintype.sum_congr _ _ fun c ↦ ?_
        ring
    _ = ∑ b, ∑ a, ∑ d, ∑ c, g a c * g b d * Y a b c d :=
        Fintype.sum_congr _ _ fun b ↦ Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ d, ∑ c, g a c * g b d * Y a b c d := Finset.sum_comm
    _ = _ := Fintype.sum_congr _ _ fun a ↦ Fintype.sum_congr _ _ fun b ↦ Finset.sum_comm


/-- The bilinear form `(v, w) ↦ ⟪R(u, v) w, z⟫`. -/
def curvBilinMid (R : AlgCurvatureTensor V) (u z : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w ↦ ⟪R u v w, z⟫)
    (fun v v' w ↦ by simp [inner_add_left])
    (fun c v w ↦ by simp [real_inner_smul_left])
    (fun v w w' ↦ by simp [inner_add_left])
    (fun c v w ↦ by simp [real_inner_smul_left])

/-- The bilinear form `(u, z) ↦ ⟪R(u, v) w, z⟫`. -/
def curvBilinOut (R : AlgCurvatureTensor V) (v w : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u z ↦ ⟪R u v w, z⟫)
    (fun u u' z ↦ by simp [inner_add_left])
    (fun c u z ↦ by simp [real_inner_smul_left])
    (fun u z z' ↦ by simp [inner_add_right])
    (fun c u z ↦ by simp [real_inner_smul_right])

/-- **`2 C_k(W)` in an arbitrary basis of `W`** (algebraic curvature tensors). -/
theorem two_mul_defSum_eq_gram (R : AlgCurvatureTensor V) {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ V) {W : Submodule ℝ V}
    (he : IsAdaptedOrthonormalBasis e W k) (θ : Fin k → V) (hθ : LinearIndependent ℝ θ)
    (hW : Submodule.span ℝ (Set.range θ) = W) :
    2 * defSum R e k =
      2 * ∑ a, ∑ b, (gram ℝ θ)⁻¹ a b * R.ricci (θ a) (θ b) -
        ∑ a, ∑ b, ∑ c, ∑ d, (gram ℝ θ)⁻¹ a c * (gram ℝ θ)⁻¹ b d *
          ⟪R (θ a) (θ b) (θ d), θ c⟫ := by
  -- the projection on the adapted basis
  have hP : ∀ i, gramProj θ (e i) = if i.val < k then e i else 0 := by
    intro i
    split_ifs with h
    · exact gramProj_of_mem_span hθ (hW ▸ (he i).1 h)
    · refine gramProj_of_orth fun c ↦ ?_
      exact Submodule.inner_right_of_mem_orthogonal
        (hW ▸ Submodule.subset_span (Set.mem_range_self c)) ((he i).2 (not_lt.mp h))
  -- Ricci trace
  have hric : ∑ a : Fin n with a.val < k, R.ricci (e a) (e a) =
      ∑ a, ∑ b, (gram ℝ θ)⁻¹ a b * R.ricci (θ a) (θ b) := by
    have := sum_bilin_gramProj e θ (ricciₗ R)
    simp only [ricciₗ, LinearMap.mk₂_apply] at this
    rw [← this, Finset.sum_filter]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    rw [hP i]
    split_ifs
    · rfl
    · rw [R.ricci_eq_sum e]; simp
  -- scalar curvature of `W`
  have hsc : ∑ a : Fin n with a.val < k, ∑ c : Fin n with c.val < k, R.sect (e a) (e c) =
      ∑ a, ∑ b, ∑ c, ∑ d, (gram ℝ θ)⁻¹ a c * (gram ℝ θ)⁻¹ b d *
        ⟪R (θ a) (θ b) (θ d), θ c⟫ := by
    have h1 : ∑ a : Fin n with a.val < k, ∑ c : Fin n with c.val < k, R.sect (e a) (e c) =
        ∑ i, ∑ j, ⟪R (gramProj θ (e i)) (gramProj θ (e j)) (e j), e i⟫ := by
      rw [Finset.sum_filter]
      refine Fintype.sum_congr _ _ fun i ↦ ?_
      rw [Finset.sum_filter]
      by_cases hi : i.val < k
      · simp only [hi, ite_true]
        refine Fintype.sum_congr _ _ fun j ↦ ?_
        by_cases hj : j.val < k <;> simp [hP, hi, hj, AlgCurvatureTensor.sect,
          AlgCurvatureTensor.coe_def]
      · simp [hP, hi]
    -- inner sum over `j`
    have h2 : ∀ i, ∑ j, ⟪R (gramProj θ (e i)) (gramProj θ (e j)) (e j), e i⟫ =
        ∑ b, ∑ d, (gram ℝ θ)⁻¹ b d * ⟪R (gramProj θ (e i)) (θ b) (θ d), e i⟫ := fun i ↦
      sum_bilin_gramProj e θ (curvBilinMid R (gramProj θ (e i)) (e i))
    -- outer sum over `i`
    have h3 : ∀ b d, ∑ i, ⟪R (gramProj θ (e i)) (θ b) (θ d), e i⟫ =
        ∑ a, ∑ c, (gram ℝ θ)⁻¹ a c * ⟪R (θ a) (θ b) (θ d), θ c⟫ := fun b d ↦
      sum_bilin_gramProj e θ (curvBilinOut R (θ b) (θ d))
    rw [h1]
    simp_rw [h2]
    exact sum4_reorder _ _ _ h3
  rw [defSum_eq_trace, hric, hsc]
  ring

end Algebra

section Riemann

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **`2 C_k(W)` in an arbitrary basis `θ` of `W`** (paper Lemma 2.4 (7)–(8), basis-free):
`2 C_k(W) = 2 Σ G^{ab} Ric(θ_a, θ_b) - Σ G^{ac} G^{bd} ⟪R(θ_a, θ_b) θ_d, θ_c⟫`, where `G` is the
Gram matrix of `θ` and `C_k(W)` is the Definition 1.1 sum in an adapted orthonormal basis. -/
theorem two_mul_intermediateSum_eq_gram (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) {k : ℕ}
    {W : Submodule ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)} (he : IsAdaptedBasis e W k)
    (θ : Fin k → TangentSpace 𝓘(ℝ, 𝔼 n) x) (hθ : LinearIndependent ℝ θ)
    (hW : Submodule.span ℝ (Set.range θ) = W) :
    2 * intermediateSum x e k =
      2 * ∑ a, ∑ b, (gram ℝ θ)⁻¹ a b * (curvTensor (E := 𝔼 n) x).ricci (θ a) (θ b) -
        ∑ a, ∑ b, ∑ c, ∑ d, (gram ℝ θ)⁻¹ a c * (gram ℝ θ)⁻¹ b d *
          ⟪riemannCurvature x (θ a) (θ b) (θ d), θ c⟫ := by
  rw [intermediateSum_eq_defSum]
  exact two_mul_defSum_eq_gram (curvTensor (E := 𝔼 n) x) e he θ hθ hW

end Riemann

end IntermediateCurvature
