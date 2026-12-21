module

public import IntermediateCurvature.PDE.Poisson
public import IntermediateCurvature.PDE.Regularity
public import RicciGeometry.HodgeAnalysis.PrimitiveSobolev

/-!
# Local regularity of a coupled elliptic system

Euclidean part of the chart-local regularity: `lreg_exists_smooth_of_system`.  A family
`u_j ∈ H¹_loc(Ω)` (weak gradients `G_j`) with
`∫ ⟨A G_j − ∑_K u_K b_{jK}, ∇ψ⟩ = −∫ (∑_K d_{jK} u_K + z_j) ψ` for all test functions `ψ` on `Ω`,
with smooth coefficients, has smooth representatives.  The proof is the bootstrap on shrinking balls:
if the `G_j` are in `H^k` on a ball, then `u_K ∈ H^{k+1}`, the scalar right-hand side
`f_j = ∑ d u + z` is in `H^{k+1}`, its primitive field `primLine e (χ f_j) • e` has components in
`H^{k+1}`, and IC's scalar theorem `IsWeakSolutionDivOn.memWLoc_inner` gives `G_j ∈ H^{k+1}` on the
smaller ball.

`lreg_integral_inner_mul`: the integration by parts `∫ ⟨G, C⟩ ψ = −∫ u (⟨C, ∇ψ⟩ + div C · ψ)` for a
weak gradient `G` of `u` and a smooth vector field `C` (used to move first order terms into the
divergence part).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The divergence of a vector field in an orthonormal basis. -/
def lregDiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (C : V → V) (x : V) : ℝ :=
  ∑ i, ⟪fderiv ℝ C x (b i), b i⟫

theorem contDiffOn_lregDiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {Ω : Set V}
    (hΩ : IsOpen Ω) {C : V → V} (hC : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (lregDiv b C) Ω := by
  have hd : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ C y) Ω := hC.fderiv_of_isOpen hΩ (by simp)
  unfold lregDiv
  exact ContDiffOn.sum fun i _ ↦
    (hd.clm_apply contDiffOn_const).inner ℝ contDiffOn_const

theorem lreg_fderiv_mul_apply {Ω : Set V} (hΩ : IsOpen Ω)
    {C : V → V} (hC : ContDiffOn ℝ ∞ C Ω) {ψ : V → ℝ} (hψ : IsTestFunctionOn Ω ψ) (w : V) (x : V) :
    fderiv ℝ (fun y ↦ ⟪w, C y⟫ * ψ y) x w =
      ⟪w, C x⟫ * fderiv ℝ ψ x w + ⟪w, fderiv ℝ C x w⟫ * ψ x := by
  by_cases hx : x ∈ Ω
  · have hCd : DifferentiableAt ℝ C x :=
      (hC.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hx)
    have h1 : HasFDerivAt (fun y ↦ ⟪w, C y⟫) ((innerSL ℝ w).comp (fderiv ℝ C x)) x :=
      (innerSL ℝ w).hasFDerivAt.comp x hCd.hasFDerivAt
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ.differentiable x).hasFDerivAt
    rw [(h1.fun_mul h2).fderiv]
    simp [add_comm]
    ring
  · have hx' : x ∉ tsupport ψ := fun h ↦ hx (hψ.2.2 h)
    have hev : ψ =ᶠ[nhds x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hx'
    have hev2 : (fun y ↦ ⟪w, C y⟫ * ψ y) =ᶠ[nhds x] fun _ ↦ 0 := by
      filter_upwards [hev] with y hy
      simp [hy]
    rw [hev2.fderiv_eq, hev.fderiv_eq, hev.self_of_nhds]
    simp

/-- **Integration by parts with a weak gradient**: `∫ ⟨G, C⟩ ψ = −∫ u (⟨C, ∇ψ⟩ + div C · ψ)`. -/
theorem lreg_integral_inner_mul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {Ω : Set V}
    (hΩ : IsOpen Ω) {u : V → ℝ} {G : V → V} (hG : HasWeakGradOn Ω u G) {C : V → V}
    (hC : ContDiffOn ℝ ∞ C Ω) {ψ : V → ℝ} (hψ : IsTestFunctionOn Ω ψ) :
    ∫ x, ⟪G x, C x⟫ * ψ x = -∫ x, u x * (⟪C x, gradient ψ x⟫ + lregDiv b C x * ψ x) := by
  set φ : ι → V → ℝ := fun i x ↦ ⟪b i, C x⟫ * ψ x with hφdef
  have hφ : ∀ i, IsTestFunctionOn Ω (φ i) := fun i ↦
    hψ.mul_contDiffOn hΩ (c := fun y ↦ ⟪b i, C y⟫) (contDiffOn_const.inner ℝ hC)
  have hφ' : ∀ i, IsTestFunctionOn Ω (fun x ↦ fderiv ℝ (φ i) x (b i)) := fun i ↦
    (hφ i).fderiv_apply (b i)
  have hw : ∀ i, ∫ x, u x * fderiv ℝ (φ i) x (b i) = -∫ x, ⟪G x, b i⟫ * φ i x := fun i ↦
    (hG (b i)).integral_eq (hφ i)
  have hint1 : ∀ i, Integrable (fun x ↦ u x * fderiv ℝ (φ i) x (b i)) := fun i ↦
    (hφ' i).integrable_mul (hG (b i)).1
  have hint2 : ∀ i, Integrable (fun x ↦ ⟪G x, b i⟫ * φ i x) := fun i ↦
    (hφ i).integrable_mul (hG (b i)).2.1
  have hsum1 : ∑ i, ∫ x, u x * fderiv ℝ (φ i) x (b i) =
      -∫ x, ⟪G x, C x⟫ * ψ x := by
    simp_rw [hw]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint2 i]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [hφdef]
    rw [← b.sum_inner_mul_inner (G x) (C x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hpt : ∀ x, ∑ i, u x * fderiv ℝ (φ i) x (b i) =
      u x * (⟪C x, gradient ψ x⟫ + lregDiv b C x * ψ x) := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    simp only [hφdef]
    simp_rw [lreg_fderiv_mul_apply hΩ hC hψ (b _) x]
    rw [Finset.sum_add_distrib]
    congr 1
    · have h1 : ∑ i, ⟪b i, C x⟫ * fderiv ℝ ψ x (b i) = fderiv ℝ ψ x (C x) := by
        conv_rhs => rw [← b.sum_repr' (C x)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      rw [h1, real_inner_comm, inner_gradient_apply']
    · unfold lregDiv
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (b i)]
  have hfin : ∑ i, ∫ x, u x * fderiv ℝ (φ i) x (b i) =
      ∫ x, u x * (⟪C x, gradient ψ x⟫ + lregDiv b C x * ψ x) := by
    rw [← integral_finsetSum _ fun i _ ↦ hint1 i]
    exact integral_congr_ae (Eventually.of_forall hpt)
  linarith

end RicciGeometry
