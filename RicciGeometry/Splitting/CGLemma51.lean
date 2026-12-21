module

public import RicciGeometry.Splitting.CGFlow
public import IntermediateCurvature.Statement.RiemannCurvatureEuclidean
public import IntermediateCurvature.Foundations.Flat

/-!
# Lemma 5.1: a harmonic function with `|grad u|^2 = 1` on `R^n` is affine

Lecture notes, Lemma 5.1 (p. 23).
Reading: "harmonic" means smooth with `Delta u = 0`.  Proof: `R^n` is flat
(`riemannCurvature_euclidean`), so `Ric >= 0` and the Bochner step of Lemma 5.2
(`cgRhess_eq_zero`) gives `Hess u = 0`.  By metric compatibility of the Levi-Civita connection and
`nabla (const c) = 0` (`leviCivita_constField`), `y -> du_y(c)` has zero derivative for each `c`,
hence `du` is constant and `u` is affine.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Flat Euclidean space has `Ric >= 0`. -/
theorem ricciGE_euclidean_zero (n : ℕ) : RicciGE n (𝔼 n) 0 := by
  intro x e v
  simp [riemannCurvature_euclidean]

/-- **Lemma 5.1** (lecture notes p. 23; "harmonic" = smooth with `Delta u = 0`):
if `u : R^n -> R` is harmonic with `|grad u|^2 = 1` then `u` is affine. -/
theorem lemma_5_1 {n : ℕ} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ x, rlap (𝔼 n) (M := 𝔼 n) u x = 0)
    (hg : ∀ x, ‖rgrad (E := 𝔼 n) (M := 𝔼 n) u x‖ ^ 2 = 1) :
    ∃ (a : 𝔼 n) (c : ℝ), ∀ x, u x = ⟪a, x⟫ + c := by
  have hCM : CMDiff ∞ u := contMDiff_iff_contDiff.2 hu
  have hH := cgRhess_eq_zero (ricciGE_euclidean_zero n) hCM hΔ hg
  have hdu : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  -- `y ↦ du_y(c)` has zero derivative
  have hc : ∀ c : 𝔼 n, ∀ y, fderiv ℝ (fun z ↦ fderiv ℝ u z c) y = 0 := by
    intro c y
    ext v
    have hA : MDiffAt (T% (fun z : 𝔼 n ↦ rgrad (E := 𝔼 n) u z)) y :=
      ((contMDiff_rgrad (hCM.of_le (by simp))) y).mdifferentiableAt one_ne_zero
    have hB := (contMDiffAt_constField c 1 y).mdifferentiableAt one_ne_zero
    have h := mvfderiv_inner_eq_cov (constField v) hA hB
    have hcov : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) (𝔼 n) (constField c) y
        (constField v y) = 0 := leviCivita_constField v c y
    have hr : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) (𝔼 n)
        (fun z : 𝔼 n ↦ rgrad (E := 𝔼 n) u z) y (constField v y) = 0 := by
      have := hH y
      exact DFunLike.congr_fun this (constField v y)
    have hfun : (fun z : 𝔼 n ↦ ⟪rgrad (E := 𝔼 n) u z, constField c z⟫) =
        fun z ↦ fderiv ℝ u z c := funext fun z ↦ by
      rw [inner_rgrad, mvfderiv_eq_fderiv]; rfl
    rw [hfun, hr, hcov] at h
    simp only [inner_zero_left, inner_zero_right, add_zero, mvfderiv_eq_fderiv] at h
    exact h
  have hdiff : Differentiable ℝ u := hu.differentiable (by simp)
  have hconst : ∀ y, fderiv ℝ u y = fderiv ℝ u 0 := fun y ↦
    ContinuousLinearMap.ext fun c ↦ is_const_of_fderiv_eq_zero
      ((hdu.differentiable (by simp)).clm_apply (differentiable_const c)) (hc c) y 0
  set L := fderiv ℝ u 0 with hL
  have hφ : ∀ y, fderiv ℝ (fun z ↦ u z - L z) y = 0 := fun y ↦ by
    show fderiv ℝ (u - ⇑L) y = 0
    rw [fderiv_sub (hdiff y) L.differentiableAt, L.fderiv, hconst y]; simp
  refine ⟨(InnerProductSpace.toDual ℝ (𝔼 n)).symm L, u 0, fun x ↦ ?_⟩
  have := is_const_of_fderiv_eq_zero (f := fun z ↦ u z - L z) (hdiff.sub L.differentiable) hφ x 0
  simp only [map_zero, sub_zero] at this
  rw [InnerProductSpace.toDual_symm_apply]
  linarith

end RicciGeometry
