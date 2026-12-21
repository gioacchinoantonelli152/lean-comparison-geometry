module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-!
# Theorem 2.1 (Levi-Civita), lecture notes p. 5

Restatement, in the wording of the notes, of Mathlib's
`CovariantDerivative.leviCivitaConnection` and `IsLeviCivitaConnection.uniqueness`.

Readings. `M` is a smooth manifold modelled on a finite-dimensional real normed space `E` (with
model `I`) with a `C¹` Riemannian metric (here the repository's smooth setting). A connection is a
Mathlib `CovariantDerivative I E (TangentSpace I)`, written `∇_X Y = cov Y x (X x)`. Mathlib
connections are defined on all sections, not only differentiable ones, and are unconstrained on
non-differentiable sections; hence "symmetric" and "compatible" are required, and the uniqueness
is asserted, for vector fields differentiable at the point (these include the smooth fields
`𝔛(M)` of the notes, so the symmetry/compatibility hypotheses are the notes' ones; uniqueness is
on differentiable fields `Y`, any tangent direction). Lie bracket `[X, Y]` is `mlieBracket I X Y`
and `X(f)` at `x` is `mvfderiv I f x (X x)`.

* `leviCivita_exists_unique`: Theorem 2.1 (existence and uniqueness);
* `leviCivita_koszul`: the Koszul formula of Theorem 2.1.
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle VectorField
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A connection `cov` is symmetric: `∇_X Y - ∇_Y X = [X, Y]` for vector fields `X, Y`
(differentiable at the point). -/
def IsSymmetricConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ {X Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% X) x → MDiffAt (T% Y) x →
    cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x

/-- A connection `cov` is compatible with `g`: `X(⟨Y, Z⟩) = ⟨∇_X Y, Z⟩ + ⟨Y, ∇_X Z⟩`. -/
def IsMetricCompatibleConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ {X Y Z : Π x : M, TangentSpace I x} {x : M},
    MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
    mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x) =
      inner ℝ (cov Y x (X x)) (Z x) + inner ℝ (Y x) (cov Z x (X x))

omit [FiniteDimensional ℝ E] in
theorem isLeviCivitaConnection_iff_notes
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [FiniteDimensional ℝ E] :
    cov.IsLeviCivitaConnection ↔
      IsSymmetricConnection I cov ∧ IsMetricCompatibleConnection I cov := by
  constructor
  · intro h
    exact ⟨fun {X Y x} hX hY ↦ (CovariantDerivative.torsion_eq_zero_iff cov).1 h.torsion hX hY,
      fun {X Y Z x} hX hY hZ ↦ h.isMetricCompatible.mvfderiv_inner_eq X hY hZ⟩
  · rintro ⟨hs, hc⟩
    refine ⟨?_, (CovariantDerivative.torsion_eq_zero_iff cov).2 hs⟩
    rw [CovariantDerivative.isMetricCompatible_iff (M := M) (V := TangentSpace I) cov]
    intro x X σ τ hX hσ hτ
    exact hc hX hσ hτ

/-- **Theorem 2.1 (Levi-Civita)**, p. 5: on a Riemannian manifold there is a connection `∇` which
is symmetric (`∇_X Y - ∇_Y X = [X, Y]`) and compatible with `g`
(`X⟨Y, Z⟩ = ⟨∇_X Y, Z⟩ + ⟨Y, ∇_X Z⟩`), and any two such connections agree on differentiable
vector fields: `∇' Y x X₀ = ∇ Y x X₀` whenever `Y` is differentiable at `x`. -/
theorem leviCivita_exists_unique :
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
      IsSymmetricConnection I cov ∧ IsMetricCompatibleConnection I cov ∧
      ∀ cov' : CovariantDerivative I E (TangentSpace I : M → Type _),
        IsSymmetricConnection I cov' → IsMetricCompatibleConnection I cov' →
        ∀ {Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% Y) x →
          ∀ X₀ : TangentSpace I x, cov' Y x X₀ = cov Y x X₀ := by
  refine ⟨CovariantDerivative.leviCivitaConnection I M, ?_⟩
  have h0 := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := M) I
  obtain ⟨hs, hc⟩ := (isLeviCivitaConnection_iff_notes I _).1 h0
  refine ⟨hs, hc, fun cov' hs' hc' Y x hY X₀ ↦ ?_⟩
  exact ((isLeviCivitaConnection_iff_notes I cov').2 ⟨hs', hc'⟩).uniqueness I h0 hY X₀

/-- **Koszul formula** (Theorem 2.1, p. 5): for a Levi-Civita connection and vector fields
`X, Y, Z` differentiable at `x`,
`⟨∇_X Y, Z⟩ = ½ (X⟨Y,Z⟩ + Y⟨Z,X⟩ - Z⟨X,Y⟩ - ⟨X,[Y,Z]⟩ + ⟨Y,[Z,X]⟩ + ⟨Z,[X,Y]⟩)`. -/
theorem leviCivita_koszul
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hs : IsSymmetricConnection I cov) (hc : IsMetricCompatibleConnection I cov)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    inner ℝ (cov Y x (X x)) (Z x) =
      (mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y ↦ inner ℝ (Z y) (X y)) x (Y x) -
        mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (Z x) -
        inner ℝ (X x) (mlieBracket I Y Z x) + inner ℝ (Y x) (mlieBracket I Z X x) +
        inner ℝ (Z x) (mlieBracket I X Y x)) / 2 := by
  have h := ((isLeviCivitaConnection_iff_notes I cov).2 ⟨hs, hc⟩).apply_eq (I := I) hX hY hZ
  have e1 : mlieBracket I X Z x = - mlieBracket I Z X x := mlieBracket_swap_apply
  have e2 : mlieBracket I Y X x = - mlieBracket I X Y x := mlieBracket_swap_apply
  have e3 : mlieBracket I Z Y x = - mlieBracket I Y Z x := mlieBracket_swap_apply
  simp only [e1, e2, e3, inner_neg_right] at h
  rw [h]
  ring

end RicciGeometry
