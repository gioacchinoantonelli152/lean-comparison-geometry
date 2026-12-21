module

public import IntermediateCurvature.Statement.ChartGram
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Chart compatibility of the Riemannian density

For two preferred charts `φ = extChartAt x`, `φ' = extChartAt x'` and the transition
`τ = φ' ∘ φ⁻¹`, the chart Gram matrices satisfy `g^{(x)}(y) = Jᵀ g^{(x')}(τ y) J` with
`J` the matrix of `Dτ(y)` (`chartGram_eq_transpose_mul`), hence
`√det g^{(x)}(y) = |det Dτ(y)| √det g^{(x')}(τ y)`. By the change of variables formula,
`∫_{φ(A)} √det g^{(x)} = ∫_{φ'(A)} √det g^{(x')}` for every measurable `A` in both chart sources
(`setLIntegral_chartDensity_eq`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Matrix
open scoped RealInnerProductSpace ContDiff Manifold ENNReal Topology

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Gram matrices transform by congruence under a change of spanning family. -/
theorem gram_sum_smul {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u : ι → V) (J : Matrix ι ι ℝ) :
    (Matrix.of fun i j ↦ ⟪∑ k, J k i • u k, ∑ l, J l j • u l⟫) =
      Jᵀ * Matrix.of (fun k l ↦ ⟪u k, u l⟫) * J := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `√det (Jᵀ G J) = |det J| √det G`. -/
theorem sqrt_det_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (G J : Matrix ι ι ℝ) :
    √(Jᵀ * G * J).det = |J.det| * √G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show J.det * G.det * J.det = J.det ^ 2 * G.det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]

/-- The chart transition `φ_{x'} ∘ φ_x⁻¹`. -/
abbrev chartTransition (x x' : M) : (𝔼 n) → (𝔼 n) :=
  extChartAt 𝓘(ℝ, 𝔼 n) x' ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x).symm

theorem isOpen_chartTransition_source (x x' : M) :
    IsOpen ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm ≫ extChartAt 𝓘(ℝ, 𝔼 n) x').source := by
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
    (isOpen_extChartAt_source x')

theorem chartTransition_source_iff {x x' : M} {y : 𝔼 n} :
    y ∈ ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm ≫ extChartAt 𝓘(ℝ, 𝔼 n) x').source ↔
      y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target ∧
        (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x').source := by
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  rfl

variable [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

theorem differentiableAt_chartTransition {x x' : M} {y : 𝔼 n}
    (hy : y ∈ ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm ≫ extChartAt 𝓘(ℝ, 𝔼 n) x').source) :
    DifferentiableAt ℝ (chartTransition x x') y :=
  ((contDiffOn_ext_coord_change (n := ∞) x' x).contDiffAt
    ((isOpen_chartTransition_source x x').mem_nhds hy)).differentiableAt (by simp)

/-- Chain rule for the inverse preferred charts. -/
theorem mfderiv_extChartAt_symm_apply_eq {x x' : M} {y : 𝔼 n}
    (hy : y ∈ ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm ≫ extChartAt 𝓘(ℝ, 𝔼 n) x').source) (v : 𝔼 n) :
    (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y v : 𝔼 n) =
      mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x').symm (chartTransition x x' y)
        (fderiv ℝ (chartTransition x x') y v) := by
  have hy' := chartTransition_source_iff.1 hy
  have heq : (extChartAt 𝓘(ℝ, 𝔼 n) x).symm =ᶠ[𝓝 y]
      (extChartAt 𝓘(ℝ, 𝔼 n) x').symm ∘ chartTransition x x' := by
    filter_upwards [(isOpen_chartTransition_source x x').mem_nhds hy] with z hz
    have hz' := chartTransition_source_iff.1 hz
    simp only [Function.comp_apply, chartTransition]
    rw [(extChartAt 𝓘(ℝ, 𝔼 n) x').left_inv hz'.2]
  have hty : chartTransition x x' y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x').target :=
    (extChartAt 𝓘(ℝ, 𝔼 n) x').map_source hy'.2
  have hg : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x').symm
      (chartTransition x x' y) :=
    (mdifferentiableWithinAt_extChartAt_symm hty).mdifferentiableAt (by simp)
  have hτ := differentiableAt_chartTransition hy
  rw [heq.mfderiv_eq, mfderiv_comp y hg hτ.mdifferentiableAt]
  have h1 : (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (chartTransition x x') y v : 𝔼 n) =
      fderiv ℝ (chartTransition x x') y v := by
    rw [mfderiv_eq_fderiv]; rfl
  exact congrArg (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x').symm
    (chartTransition x x' y)) h1

/-- The matrix of a linear endomorphism of `𝔼 n` in the standard basis. -/
abbrev stdMatrix (A : (𝔼 n) →L[ℝ] (𝔼 n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (A : (𝔼 n) →ₗ[ℝ] (𝔼 n))

theorem det_stdMatrix (A : (𝔼 n) →L[ℝ] (𝔼 n)) : (stdMatrix A).det = A.det :=
  LinearMap.det_toMatrix _ _

theorem apply_single_eq_sum (A : (𝔼 n) →L[ℝ] (𝔼 n)) (i : Fin n) :
    A (EuclideanSpace.single i 1) = ∑ k, stdMatrix A k i • EuclideanSpace.single k (1 : ℝ) := by
  ext m
  simp [LinearMap.toMatrix_apply, Pi.single_apply]

section Gram

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem inner_tangentSpace_congr {p q : M} (h : p = q) (v w : 𝔼 n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v w = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ v w := by
  subst h; rfl

/-- Transformation law of the chart Gram matrix under a change of preferred chart. -/
theorem chartGram_eq_transpose_mul {x x' : M} {y : 𝔼 n}
    (hy : y ∈ ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm ≫ extChartAt 𝓘(ℝ, 𝔼 n) x').source) :
    chartGram x y = (stdMatrix (fderiv ℝ (chartTransition x x') y))ᵀ *
      chartGram x' (chartTransition x x' y) * stdMatrix (fderiv ℝ (chartTransition x x') y) := by
  set J := stdMatrix (fderiv ℝ (chartTransition x x') y) with hJ
  set p := (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y with hpdef
  set L := mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x').symm
    (chartTransition x x' y) with hL
  have hp : p = (extChartAt 𝓘(ℝ, 𝔼 n) x').symm (chartTransition x x' y) := by
    simp only [hpdef, chartTransition, Function.comp_apply,
      (extChartAt 𝓘(ℝ, 𝔼 n) x').left_inv (chartTransition_source_iff.1 hy).2]
  have hcol : ∀ i, (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y
      (EuclideanSpace.single i 1) : 𝔼 n) = ∑ k, J k i • (L (EuclideanSpace.single k 1) : 𝔼 n) := by
    intro i
    rw [mfderiv_extChartAt_symm_apply_eq hy, apply_single_eq_sum]
    exact (map_sum L _ _).trans (Finset.sum_congr rfl fun k _ ↦ L.map_smul _ _)
  calc chartGram x y = Matrix.of fun i j ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _
          (∑ k, J k i • (L (EuclideanSpace.single k 1) : TangentSpace 𝓘(ℝ, 𝔼 n) p))
          (∑ l, J l j • (L (EuclideanSpace.single l 1) : TangentSpace 𝓘(ℝ, 𝔼 n) p)) := by
        ext i j
        simp only [chartGram, Matrix.of_apply]
        exact congrArg₂ (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _) (hcol i) (hcol j)
    _ = Jᵀ * Matrix.of (fun k l ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _
          (L (EuclideanSpace.single k 1)) (L (EuclideanSpace.single l 1))) * J :=
        gram_sum_smul (V := TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _
    _ = Jᵀ * chartGram x' (chartTransition x x' y) * J := by
        congr 2
        ext k l
        simp only [chartGram, Matrix.of_apply]
        exact inner_tangentSpace_congr hp _ _

/-- The chart densities transform with the absolute Jacobian determinant. -/
theorem sqrt_det_chartGram_eq {x x' : M} {y : 𝔼 n}
    (hy : y ∈ ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm ≫ extChartAt 𝓘(ℝ, 𝔼 n) x').source) :
    √(chartGram x y).det =
      |(fderiv ℝ (chartTransition x x') y).det| * √(chartGram x' (chartTransition x x' y)).det := by
  rw [chartGram_eq_transpose_mul hy, sqrt_det_transpose_mul, det_stdMatrix]

end Gram

end IntermediateCurvature
