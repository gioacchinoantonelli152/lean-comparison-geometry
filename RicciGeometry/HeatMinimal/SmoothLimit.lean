module

public import RicciGeometry.HeatMinimal.SmoothLimitAux
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smooth limits

Pure real analysis on a finite-dimensional real normed space `V`.

* `contDiffOn_of_tendsto_of_bounded`: if `f j` are `C^∞` on a ball with all derivatives bounded
  uniformly in `j` and `f j → g` pointwise, then `g` is `C^∞`, every `iteratedFDeriv m (f j)`
  converges locally uniformly to `iteratedFDeriv m g`, and the derivative bounds pass to `g`.
  (On the open ball, `iteratedFDeriv` is the same as `iteratedFDerivWithin`
  by `iteratedFDerivWithin_of_isOpen`.)
* `hmNorm_multilinear_eq_sup`: the norm of a Hilbert-valued continuous multilinear map is the
  supremum of the norms of its scalar pairings with unit vectors.

Proof: the first-order step `hmSL_step` (auxiliary file) is applied to `φ j = iteratedFDeriv m (f j)`,
using `iteratedFDeriv (m+1) f = (curry equiv) ∘ fderiv (iteratedFDeriv m f)`, which preserves norms.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace RicciGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ V] in
/-- Composition with a linear isometry equivalence does not change the norm of the derivative. -/
theorem hmSL_norm_fderiv_comp {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : G ≃ₗᵢ[ℝ] H) (ψ : V → G) (y : V) :
    ‖fderiv ℝ (fun x => L (ψ x)) y‖ = ‖fderiv ℝ ψ y‖ := by
  rw [← norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_one (f := ψ)]
  exact L.norm_iteratedFDeriv_comp_left ψ y 1

/-- The three consequences at level `m`, given pointwise convergence of the `m`-th derivatives. -/
theorem hmSL_stepm [CompleteSpace F] {B : Set V} (hB : IsOpen B) {f : ℕ → V → F} {g : V → F}
    (hca : ∀ j, ∀ y ∈ B, ContDiffAt ℝ ∞ (f j) y)
    (hb : ∀ m, ∃ C, ∀ j, ∀ y ∈ B, ‖iteratedFDeriv ℝ m (f j) y‖ ≤ C) (m : ℕ)
    (hp : ∀ y ∈ B, Tendsto (fun j => iteratedFDeriv ℝ m (f j) y) atTop
      (𝓝 (iteratedFDeriv ℝ m g y))) :
    TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ m (f j)) (iteratedFDeriv ℝ m g) atTop B ∧
      (∀ y ∈ B, DifferentiableAt ℝ (iteratedFDeriv ℝ m g) y) ∧
      TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ (m + 1) (f j))
        (iteratedFDeriv ℝ (m + 1) g) atTop B := by
  obtain ⟨C1, hC1⟩ := hb (m + 1)
  obtain ⟨C2, hC2⟩ := hb (m + 2)
  have hd1 : ∀ j, ∀ y ∈ B, DifferentiableAt ℝ (iteratedFDeriv ℝ m (f j)) y := fun j y hy =>
    ContDiffAt.differentiableAt (ContDiffAt.iteratedFDeriv_right (hca j y hy) (m := 1) (i := m)
      (by simp [add_comm])) one_ne_zero
  have hd2 : ∀ j, ∀ y ∈ B, DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ m (f j))) y :=
    fun j y hy =>
      ContDiffAt.differentiableAt (ContDiffAt.fderiv_right
        (ContDiffAt.iteratedFDeriv_right (hca j y hy) (m := 2) (i := m)
          (by simp [add_comm])) (m := 1) (by norm_num)) one_ne_zero
  obtain ⟨h0, h1, h2⟩ := hmSL_step hB hd1 hd2 (C1 := C1) (C2 := C2)
    (fun j y hy => by rw [norm_fderiv_iteratedFDeriv]; exact hC1 j y hy)
    (fun j y hy => by
      have e : fderiv ℝ (iteratedFDeriv ℝ m (f j)) = fun x =>
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) F)
            (iteratedFDeriv ℝ (m + 1) (f j) x) := fderiv_iteratedFDeriv
      rw [e, hmSL_norm_fderiv_comp, norm_fderiv_iteratedFDeriv]
      exact hC2 j y hy) hp
  refine ⟨h0, h1, ?_⟩
  exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) F).symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn h2

/-- Smooth limits of uniformly `C^∞`-bounded sequences.  The
conclusions are: `g` is `C^∞` on the ball; each `iteratedFDeriv m (f j)` converges locally uniformly
on the ball to `iteratedFDeriv m g`; and any uniform bound on the `m`-th derivatives of the `f j`
passes to `g`. -/
theorem contDiffOn_of_tendsto_of_bounded [CompleteSpace F] {f : ℕ → V → F} {g : V → F} {y₀ : V}
    {ε : ℝ} (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (ball y₀ ε))
    (hb : ∀ m, ∃ C, ∀ j, ∀ y ∈ ball y₀ ε, ‖iteratedFDeriv ℝ m (f j) y‖ ≤ C)
    (hlim : ∀ y ∈ ball y₀ ε, Tendsto (fun j => f j y) atTop (𝓝 (g y))) :
    ContDiffOn ℝ ∞ g (ball y₀ ε) ∧
      (∀ m, TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ m (f j))
        (iteratedFDeriv ℝ m g) atTop (ball y₀ ε)) ∧
      ∀ m C, (∀ j, ∀ y ∈ ball y₀ ε, ‖iteratedFDeriv ℝ m (f j) y‖ ≤ C) →
        ∀ y ∈ ball y₀ ε, ‖iteratedFDeriv ℝ m g y‖ ≤ C := by
  have hB : IsOpen (ball y₀ ε) := isOpen_ball
  have hca : ∀ j, ∀ y ∈ ball y₀ ε, ContDiffAt ℝ ∞ (f j) y := fun j y hy =>
    (hf j).contDiffAt (hB.mem_nhds hy)
  have hP : ∀ m, ∀ y ∈ ball y₀ ε, Tendsto (fun j => iteratedFDeriv ℝ m (f j) y) atTop
      (𝓝 (iteratedFDeriv ℝ m g y)) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [show (fun j => iteratedFDeriv ℝ 0 (f j) y) =
        fun j => (continuousMultilinearCurryFin0 ℝ V F).symm (f j y) from
          funext fun j => congrFun iteratedFDeriv_zero_eq_comp y,
        iteratedFDeriv_zero_eq_comp]
      exact ((continuousMultilinearCurryFin0 ℝ V F).symm.continuous.tendsto _).comp (hlim y hy)
    | succ m ih =>
      intro y hy
      exact (hmSL_stepm hB hca hb m ih).2.2.tendsto_at hy
  have hS := fun m => hmSL_stepm hB hca hb m (hP m)
  refine ⟨?_, fun m => (hS m).1, ?_⟩
  · have hD : ∀ m, ∀ y ∈ ball y₀ ε, DifferentiableAt ℝ (iteratedFDeriv ℝ m g) y :=
      fun m y hy => (hS m).2.1 y hy
    rw [contDiffOn_iff_continuousOn_differentiableOn hB.uniqueDiffOn]
    refine ⟨fun m _ => ?_, fun m _ => ?_⟩
    · have h1 : ContinuousOn (iteratedFDeriv ℝ m g) (ball y₀ ε) := fun y hy =>
        (hD m y hy).continuousAt.continuousWithinAt
      exact h1.congr (iteratedFDerivWithin_of_isOpen m hB)
    · have h1 : DifferentiableOn ℝ (iteratedFDeriv ℝ m g) (ball y₀ ε) := fun y hy =>
        (hD m y hy).differentiableWithinAt
      exact h1.congr (iteratedFDerivWithin_of_isOpen m hB)
  · intro m C hC y hy
    exact le_of_tendsto ((hP m y hy).norm) (Eventually.of_forall fun j => hC j y hy)

/-- The norm of a Hilbert-valued continuous multilinear map is the supremum of the norms of its
scalar pairings with unit vectors: `‖A‖ ≤ C` iff `‖⟪a, A ·⟫‖ ≤ C` for all `‖a‖ ≤ 1`. -/
theorem hmNorm_multilinear_eq_sup {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : ContinuousMultilinearMap ℝ E H) {C : ℝ} :
    ‖A‖ ≤ C ↔ ∀ a : H, ‖a‖ ≤ 1 → ‖(innerSL ℝ a).compContinuousMultilinearMap A‖ ≤ C := by
  constructor
  · intro h a ha
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    rw [innerSL_apply_norm]
    calc ‖a‖ * ‖A‖ ≤ 1 * ‖A‖ := by gcongr
      _ ≤ C := by simpa using h
  · intro h
    have hC : 0 ≤ C := (norm_nonneg _).trans (h 0 (by simp))
    refine A.opNorm_le_bound hC fun m => ?_
    by_cases hv : A m = 0
    · rw [hv, norm_zero]; positivity
    have hn : 0 < ‖A m‖ := norm_pos_iff.mpr hv
    set a : H := (‖A m‖⁻¹ : ℝ) • A m with ha
    have han : ‖a‖ ≤ 1 := by
      rw [ha, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h2 := ContinuousMultilinearMap.le_opNorm
      ((innerSL ℝ a).compContinuousMultilinearMap A) m
    have e : ((innerSL ℝ a).compContinuousMultilinearMap A) m = innerSL ℝ a (A m) := rfl
    rw [e] at h2
    have h3 : (innerSL ℝ a) (A m) = ‖A m‖ := by
      rw [innerSL_apply_apply, ha, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    rw [h3, Real.norm_of_nonneg hn.le] at h2
    exact h2.trans (by gcongr; exact h a han)

end RicciGeometry
