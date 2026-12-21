module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smoothness of sections from inner products with a local frame

If `s` is a section of a `C^n` Riemannian vector bundle and the functions `y ↦ ⟪s y, E_l y⟫`
are `C^k` at `x` for a local frame `E` coming from a trivialization, then `s` is `C^k` at `x`
(`k ≤ n`). The proof solves the Gram system by Cramer's rule.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Matrix
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The determinant of a matrix of `C^k` functions is `C^k`. -/
lemma contMDiffAt_det {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ∞} {x : M}
    {A : M → Matrix ι ι ℝ} (hA : ∀ i j, CMDiffAt k (fun y ↦ A y i j) x) :
    CMDiffAt k (fun y ↦ (A y).det) x := by
  simp_rw [Matrix.det_apply']
  refine contMDiffAt_finsetSum fun σ _ ↦ ?_
  exact contMDiffAt_const.mul (contMDiffAt_finsetProd fun i _ ↦ hA _ _)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- A section whose inner products with the local frame of a trivialization are `C^k` at `x`
is `C^k` at `x`. -/
theorem contMDiffAt_section_of_inner_localFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ F) {x : M} {k : ℕ∞} {s : Π y : M, V y}
    (hs : ∀ l, CMDiffAt k
      (fun y ↦ ⟪s y, (trivializationAt F V x).localFrame b l y⟫) x) :
    CMDiffAt k (T% s) x := by
  have : IsContMDiffRiemannianBundle I k F V :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  set e := trivializationAt F V x with he
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  set Ef := e.localFrame b with hEf
  -- the frame fields are `C^k` at `x`
  have hE : ∀ l, CMDiffAt k (T% (Ef l)) x := fun l ↦
    (contMDiffAt_localFrame_of_mem (I := I) ∞ e b l hx).of_le (by exact_mod_cast le_top)
  -- Gram matrix and right-hand side
  set G : M → Matrix ι ι ℝ := fun y ↦ gram ℝ (fun l ↦ Ef l y) with hG
  set a : M → ι → ℝ := fun y l ↦ ⟪s y, Ef l y⟫ with ha
  have hGs : ∀ i j, CMDiffAt k (fun y ↦ G y i j) x := fun i j ↦
    ((hE i).inner_bundle (hE j)).of_le le_rfl
  -- on the base set the frame is a basis, so the Gram matrix is invertible
  have hdet : ∀ y ∈ e.baseSet, (G y).det ≠ 0 := by
    intro y hy
    rw [hG, ne_eq, ← ne_eq, det_gram_ne_zero_iff_linearIndependent]
    simpa [hEf, Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hy] using
      (e.basisAt b hy).linearIndependent
  -- coefficient identity: `a = G *ᵥ c` on the base set
  have hcoef : ∀ y ∈ e.baseSet, ∀ l,
      (G y).det * e.localFrameCoeff I b l y (s y) = cramer (G y) (a y) l := by
    intro y hy l
    have hsum := e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := s) hy
    set c : ι → ℝ := fun i ↦ e.localFrameCoeff I b i y (s y) with hc
    have hGc : G y *ᵥ c = a y := by
      funext j
      simp only [hG, ha, mulVec, dotProduct, gram_apply]
      conv_rhs => rw [hsum]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm, mul_comm]
    have hinj : Function.Injective (G y).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((G y).isUnit_iff_isUnit_det.mpr
        (Ne.isUnit (hdet y hy)))
    have : G y *ᵥ ((G y).det • c) = G y *ᵥ cramer (G y) (a y) := by
      rw [mulVec_cramer, Matrix.mulVec_smul, hGc]
    have := congrFun (hinj this) l
    simpa [hc] using this
  refine (contMDiffAt_iff_localFrameCoeff (I := I) b hx).mpr fun l ↦ ?_
  have hcr : CMDiffAt k (fun y ↦ cramer (G y) (a y) l) x := by
    simp_rw [cramer_apply]
    refine contMDiffAt_det fun i j ↦ ?_
    by_cases hj : j = l
    · subst hj; simpa [updateCol_self, ha] using hs i
    · simpa [updateCol_ne hj] using hGs i j
  have hd : CMDiffAt k (fun y ↦ (G y).det) x := contMDiffAt_det hGs
  have hev : (fun y ↦ cramer (G y) (a y) l / (G y).det) =ᶠ[𝓝 x]
      (LinearMap.piApply (e.localFrameCoeff I b l)) s := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [LinearMap.piApply_apply, ← hcoef y hy l]
    field_simp [hdet y hy]
  exact (hcr.div₀ hd (hdet x hx)).congr_of_eventuallyEq hev.symm

end IntermediateCurvature
