module

public import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann

/-!
# Euclidean space is flat

On `𝔼 n` with its Euclidean Riemannian metric, the Levi-Civita derivative of a constant vector
field along a constant direction vanishes (Koszul formula: inner products of constant fields are
constant, their brackets vanish), hence `riemannCurvature = 0` via `riemannCurvature_eq_curvField`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold FiberBundle VectorField
open scoped RealInnerProductSpace ContDiff Manifold

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The constant vector field with value `a` on `𝔼 n`. -/
def constField (a : 𝔼 n) : Π y : 𝔼 n, TangentSpace 𝓘(ℝ, 𝔼 n) y := fun _ ↦ a

lemma contMDiffAt_constField (a : 𝔼 n) (k : ℕ∞ω) (x : 𝔼 n) :
    CMDiffAt k (T% (constField a)) x := by
  rw [contMDiffAt_vectorSpace_iff_contDiffAt]
  exact contDiffAt_const

lemma mlieBracket_constField (a b x : 𝔼 n) :
    mlieBracket 𝓘(ℝ, 𝔼 n) (constField a) (constField b) x = 0 := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  show VectorField.lieBracketWithin ℝ (fun _ : 𝔼 n ↦ a) (fun _ : 𝔼 n ↦ b) Set.univ x = 0
  simp [VectorField.lieBracketWithin]

lemma mvfderiv_inner_constField (a b c x : 𝔼 n) :
    mvfderiv 𝓘(ℝ, 𝔼 n) (fun y : 𝔼 n ↦ inner ℝ (constField a y) (constField b y)) x c = 0 := by
  have : (fun y : 𝔼 n ↦ inner ℝ (constField a y) (constField b y)) = fun _ ↦ inner ℝ a b := rfl
  rw [this, mvfderiv_const]
  rfl

/-- On Euclidean space, `∇_a (constField b) = 0`. -/
lemma leviCivita_constField (a b y : 𝔼 n) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) (𝔼 n) (constField b) y a = 0 := by
  set v : 𝔼 n := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) (𝔼 n) (constField b) y a
  have h := CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, 𝔼 n)
    (X := constField a) (Y := constField b) (Z := constField v) (x := y)
    ((contMDiffAt_constField a 1 y).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_constField b 1 y).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_constField v 1 y).mdifferentiableAt one_ne_zero)
  erw [mvfderiv_inner_constField b v a y, mvfderiv_inner_constField v a b y,
    mvfderiv_inner_constField a b v y] at h
  beta_reduce at h
  erw [mlieBracket_constField a v y, mlieBracket_constField b a y,
    mlieBracket_constField v b y] at h
  simp only [inner_zero_right, sub_zero, add_zero, zero_add, zero_sub, neg_zero, zero_div] at h
  exact inner_self_eq_zero.mp h

/-- Flat Euclidean space has zero curvature. -/
theorem riemannCurvature_euclidean_aux (x : 𝔼 n) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    riemannCurvature (M := 𝔼 n) x u v w = 0 := by
  have h := riemannCurvature_eq_curvField (M := 𝔼 n) x
    (X := constField u) (Y := constField v) (Z := constField w)
    (contMDiffAt_constField u 2 x) (contMDiffAt_constField v 2 x) (contMDiffAt_constField w 2 x)
  refine h.trans ?_
  have h0 : ∀ a b : 𝔼 n, (fun y : 𝔼 n ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) (𝔼 n)
      (constField b) y (constField a y)) = 0 := fun a b ↦ funext fun y ↦ leviCivita_constField a b y
  unfold curvField
  rw [h0 v w, h0 u w, mlieBracket_constField u v x]
  simp only [CovariantDerivative.zero, map_zero, sub_zero]
  simp

end IntermediateCurvature
