module

public import IntermediateCurvature.Analysis.DivergenceChart
public import IntermediateCurvature.Statement.ChartGram
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Jacobi's formula and the trace of the Christoffel symbols

* `hasFDerivAt_det_of_entries` (Jacobi's formula): if the entries of a matrix-valued function
  `G` have derivatives `G' i j` at `y`, then `det ∘ G` has a derivative `L` at `y` with
  `L u = tr (adj G(y) · G'(u))`.
* `chartGram_eq_chartMetric`: the chart Gram matrix is the chart metric on the standard basis;
  `det_chartGram_pos`: its determinant is positive on the chart target.
* `det_mul_trace_christoffelLin`: `det G · tr Γ(·, u) = ½ ∂_u det G` (the antisymmetric part of
  the Koszul formula drops out of the trace against the symmetric adjugate).
* **`hasFDerivAt_sqrt_det_chartGram`**: `∂_u √det G = √det G · tr Γ(·, u)` on the chart target
  (the classical `Γ^i_{iu} = ∂_u log √det g`), and `contDiffOn_sqrt_det_chartGram`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Matrix
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

/-! ### Jacobi's formula -/

section JacobiFormula

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Jacobi's formula** for the derivative of a determinant, entrywise version. -/
theorem hasFDerivAt_det_of_entries {G : F → Matrix (Fin n) (Fin n) ℝ}
    {G' : Fin n → Fin n → F →L[ℝ] ℝ} {y : F}
    (h : ∀ i j, HasFDerivAt (fun y ↦ G y i j) (G' i j) y) :
    ∃ L : F →L[ℝ] ℝ, HasFDerivAt (fun y ↦ (G y).det) L y ∧
      ∀ u, L u = ((G y).adjugate * Matrix.of fun i j ↦ G' i j u).trace := by
  classical
  have hprod : ∀ σ : Equiv.Perm (Fin n), HasFDerivAt (fun y ↦ ∏ i, G y (σ i) i)
      (∑ k, (∏ j ∈ Finset.univ.erase k, G y (σ j) j) • G' (σ k) k) y :=
    fun σ ↦ HasFDerivAt.finsetProd fun k _ ↦ h (σ k) k
  have hdet : HasFDerivAt (fun y ↦ (G y).det)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ∑ k, (∏ j ∈ Finset.univ.erase k, G y (σ j) j) • G' (σ k) k) y := by
    simp_rw [Matrix.det_apply']
    exact HasFDerivAt.fun_sum fun σ _ ↦ (hprod σ).const_mul _ |>.congr_fderiv (by
      ext u; simp [smul_eq_mul])
  refine ⟨_, hdet, fun u ↦ ?_⟩
  -- column-replacement form of the right-hand side
  have hcol : ∀ k, ∑ r, (G y).adjugate k r * G' r k u =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (G' (σ k) k u * ∏ j ∈ Finset.univ.erase k, G y (σ j) j) := by
    intro k
    have h1 : ∑ r, (G y).adjugate k r * G' r k u =
        cramer (G y) (fun r ↦ G' r k u) k := by
      rw [cramer_eq_adjugate_mulVec]; rfl
    rw [h1, cramer_apply, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp [Matrix.updateCol_self]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, hcol]
  rw [Finset.sum_comm]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For a symmetric `S` and an antisymmetric `A`, `tr (S A) = 0`. -/
theorem trace_mul_eq_zero_of_symm_antisymm {S A : Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i j, S i j = S j i) (hA : ∀ i j, A i j = -A j i) : (S * A).trace = 0 := by
  have h : (S * A).trace = -(S * A).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS j i, hA i j]; ring
  linarith

end JacobiFormula

/-! ### The chart Gram matrix -/

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The standard basis vector `eᵢ` of `𝔼 n`. -/
abbrev stdVec (i : Fin n) : 𝔼 n := EuclideanSpace.single i 1

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
set_option backward.isDefEq.respectTransparency false in
theorem mfderiv_extChartAt_symm_eq_chartFrame {x₀ : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y : (𝔼 n) →L[ℝ] (𝔼 n)) =
      chartFrame (E := 𝔼 n) x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
  have hz : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  have h := mfderivWithin_extChartAt_symm_eq_chartFrame (E := 𝔼 n) hz
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy] at h
  rw [← h, ← mfderivWithin_univ]
  congr 1
  simp

/-- On the chart target, the chart Gram matrix is the chart metric on the standard basis. -/
theorem chartGram_eq_chartMetric {x₀ : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (i j : Fin n) :
    chartGram x₀ y i j = chartMetric x₀ y (stdVec i) (stdVec j) := by
  rw [chartMetric_apply, chartGram, Matrix.of_apply, mfderiv_extChartAt_symm_eq_chartFrame hy]
  rfl

theorem chartGram_symm {x₀ : M} (y : 𝔼 n) (i j : Fin n) :
    chartGram x₀ y i j = chartGram x₀ y j i := by
  simp only [chartGram, Matrix.of_apply]
  exact real_inner_comm _ _

set_option backward.isDefEq.respectTransparency false in
/-- The chart Gram matrix is positive definite on the chart target. -/
theorem det_chartGram_pos {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    0 < (chartGram x₀ y).det := by
  set L := mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y
  have hL : (L : (𝔼 n) →L[ℝ] (𝔼 n)).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, 𝔼 n)) hy
    rwa [show range (𝓘(ℝ, 𝔼 n)) = univ by simp, mfderivWithin_univ] at h
  have hli : LinearIndependent ℝ
      (fun i : Fin n ↦ (L (stdVec i) : TangentSpace 𝓘(ℝ, 𝔼 n)
        ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))) := by
    obtain ⟨e, he⟩ := hL
    have hb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent
    have := hb.map' (e.toLinearEquiv.toLinearMap) (LinearEquiv.ker _)
    convert this using 1
    ext i
    simp [← he, stdVec]
    rfl
  have hpd := Matrix.posDef_gram_of_linearIndependent hli
  have : chartGram x₀ y = Matrix.gram ℝ
      (fun i : Fin n ↦ (L (stdVec i) : TangentSpace 𝓘(ℝ, 𝔼 n)
        ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))) := by
    ext i j; rfl
  rw [this]
  exact hpd.det_pos

/-! ### Derivatives of the chart Gram matrix -/

theorem chartGram_eventuallyEq {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (i j : Fin n) :
    (fun y' ↦ chartGram x₀ y' i j) =ᶠ[𝓝 y] fun y' ↦ chartMetric x₀ y' (stdVec i) (stdVec j) := by
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with y' hy'
  exact chartGram_eq_chartMetric hy' i j

theorem hasFDerivAt_chartMetric_apply {x₀ : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (a b : 𝔼 n) :
    HasFDerivAt (fun y' ↦ chartMetric x₀ y' a b)
      (fderiv ℝ (fun y' ↦ chartMetric x₀ y' a b) y) y ∧
    ∀ u, fderiv ℝ (fun y' ↦ chartMetric x₀ y' a b) y u = chartMetricDeriv x₀ y u a b := by
  have h := ((contDiffAt_chartMetric hy).differentiableAt (by simp)).hasFDerivAt
  have h2 := (h.clm_apply (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)
  refine ⟨h2.differentiableAt.hasFDerivAt, fun u ↦ ?_⟩
  rw [h2.fderiv]
  simp

/-- The adjugate of the chart Gram matrix is symmetric. -/
theorem adjugate_chartGram_symm {x₀ : M} (y : 𝔼 n) (i j : Fin n) :
    (chartGram x₀ y).adjugate i j = (chartGram x₀ y).adjugate j i := by
  have hT : (chartGram x₀ y)ᵀ = chartGram x₀ y := by
    ext a b; exact chartGram_symm y b a
  have h := congrFun (congrFun (Matrix.adjugate_transpose (chartGram x₀ y)) j) i
  rw [hT, Matrix.transpose_apply] at h
  exact h

/-- **Trace of the Christoffel symbols**: `det G · tr Γ(·, u) = ½ tr (adj G · ∂_u G)`. -/
theorem det_mul_trace_christoffelLin {x₀ : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (u : 𝔼 n) :
    (chartGram x₀ y).det * LinearMap.trace ℝ (𝔼 n) (christoffelLin x₀ y u) =
      1 / 2 * ((chartGram x₀ y).adjugate *
        Matrix.of fun i j ↦ chartMetricDeriv x₀ y u (stdVec i) (stdVec j)).trace := by
  classical
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hb
  set G := chartGram x₀ y with hG
  set P := LinearMap.toMatrix b b (christoffelLin x₀ y u) with hP
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ chartMetricDeriv x₀ y u (stdVec i) (stdVec j)
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦
    chartMetricDeriv x₀ y (stdVec k) u (stdVec j) - chartMetricDeriv x₀ y (stdVec j) (stdVec k) u
  have hbk : ∀ k, b k = stdVec k := fun k ↦ by simp [hb]
  -- `G P = ½ (D + A)` (Koszul formula)
  have hGP : G * P = (1 / 2 : ℝ) • (D + A) := by
    ext j k
    have hv : ∀ v : 𝔼 n, ∑ r, G j r * b.repr v r = chartMetric x₀ y (stdVec j) v := by
      intro v
      conv_rhs => rw [← b.sum_repr v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hG, chartGram_eq_chartMetric hy, map_smul, hbk r]
      simp [mul_comm]
    simp only [Matrix.mul_apply, hP, LinearMap.toMatrix_apply, hbk,
      christoffelLin_apply hy]
    rw [hv, chartMetric_symm, chartMetric_christoffelBilin hy]
    simp only [D, A, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
    rw [chartMetricDeriv_symm hy u (stdVec k) (stdVec j)]
    ring
  have hA : ∀ i j, A i j = -A j i := by
    intro i j
    simp only [A, Matrix.of_apply]
    rw [chartMetricDeriv_symm hy (stdVec i) (stdVec j) u,
      chartMetricDeriv_symm hy (stdVec j) u (stdVec i)]
    ring
  have htr : LinearMap.trace ℝ (𝔼 n) (christoffelLin x₀ y u) = P.trace :=
    LinearMap.trace_eq_matrix_trace ℝ b _
  rw [htr]
  calc G.det * P.trace = (G.adjugate * G * P).trace := by
        rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    _ = 1 / 2 * ((G.adjugate * D).trace + (G.adjugate * A).trace) := by
        rw [Matrix.mul_assoc, hGP, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul,
          Matrix.trace_add, smul_eq_mul]
    _ = 1 / 2 * (G.adjugate * D).trace := by
        rw [trace_mul_eq_zero_of_symm_antisymm (adjugate_chartGram_symm y) hA, add_zero]

/-- **Derivative of the Riemannian density**: on the chart target,
`∂_u √det G = √det G · tr Γ(·, u)`. -/
theorem hasFDerivAt_sqrt_det_chartGram {x₀ : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ L : (𝔼 n) →L[ℝ] ℝ, HasFDerivAt (fun y' ↦ √(chartGram x₀ y').det) L y ∧
      ∀ u, L u = √(chartGram x₀ y).det * LinearMap.trace ℝ (𝔼 n) (christoffelLin x₀ y u) := by
  have hent : ∀ i j, HasFDerivAt (fun y' ↦ chartGram x₀ y' i j)
      (fderiv ℝ (fun y' ↦ chartMetric x₀ y' (stdVec i) (stdVec j)) y) y := fun i j ↦
    (hasFDerivAt_chartMetric_apply hy (stdVec i) (stdVec j)).1.congr_of_eventuallyEq
      (chartGram_eventuallyEq hy i j)
  obtain ⟨L, hL, hLu⟩ := hasFDerivAt_det_of_entries hent
  have hpos := det_chartGram_pos (x₀ := x₀) hy
  refine ⟨_, hL.sqrt hpos.ne', fun u ↦ ?_⟩
  have h1 : L u = 2 * ((chartGram x₀ y).det *
      LinearMap.trace ℝ (𝔼 n) (christoffelLin x₀ y u)) := by
    rw [hLu, det_mul_trace_christoffelLin hy u]
    have : (Matrix.of fun i j ↦ fderiv ℝ (fun y' ↦ chartMetric x₀ y' (stdVec i) (stdVec j)) y u) =
        Matrix.of fun i j ↦ chartMetricDeriv x₀ y u (stdVec i) (stdVec j) := by
      ext i j; exact (hasFDerivAt_chartMetric_apply hy _ _).2 u
    rw [this]; ring
  have hs : √(chartGram x₀ y).det ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : √(chartGram x₀ y).det * √(chartGram x₀ y).det = (chartGram x₀ y).det :=
    Real.mul_self_sqrt hpos.le
  rw [smul_apply, h1, smul_eq_mul]
  generalize √(chartGram x₀ y).det = S at hs hsq ⊢
  rw [← hsq]
  field_simp

/-- The Riemannian density `√det G` is smooth on the chart target. -/
theorem contDiffOn_sqrt_det_chartGram (x₀ : M) :
    ContDiffOn ℝ ∞ (fun y ↦ √(chartGram x₀ y).det) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
  intro y hy
  have hent : ∀ i j, ContDiffAt ℝ ∞ (fun y' ↦ chartGram x₀ y' i j) y := fun i j ↦
    (((contDiffAt_chartMetric hy).clm_apply (contDiffAt_const (c := stdVec i))).clm_apply
      (contDiffAt_const (c := stdVec j))).congr_of_eventuallyEq (chartGram_eventuallyEq hy i j)
  have hdet : ContDiffAt ℝ ∞ (fun y' ↦ (chartGram x₀ y').det) y := by
    simp_rw [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hent _ _)
  exact (hdet.sqrt (det_chartGram_pos hy).ne').contDiffWithinAt

end IntermediateCurvature
