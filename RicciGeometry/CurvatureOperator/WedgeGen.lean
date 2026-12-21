module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import IntermediateCurvature.Foundations.CurvatureAlgebra

/-!
# Generators of exterior powers (helper for Exercises 5.8, 5.9 and Proposition 5.10)

Induction principle over decomposable `p`-vectors, and the bilinear wedge `x ∧ y ∈ ⋀[ℝ]^2 E`.
-/

@[expose] public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Induction over decomposable `p`-vectors: a predicate closed under `0`, sums and scalar
multiples that holds on every `ιMulti ℝ p v` holds on all of `⋀[ℝ]^p E`. -/
theorem wedge_induction {p : ℕ} {P : ⋀[ℝ]^p E → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : ℝ) x, P x → P (c • x))
    (hgen : ∀ v : Fin p → E, P (ιMulti ℝ p v)) (ξ : ⋀[ℝ]^p E) : P ξ := by
  have hξ : ξ ∈ Submodule.span ℝ (Set.range (ιMulti ℝ p (M := E))) := by
    rw [ιMulti_span]; trivial
  induction hξ using Submodule.span_induction with
  | mem x hx => obtain ⟨v, rfl⟩ := hx; exact hgen v
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem fin_two_eta (v : Fin 2 → E) : v = ![v 0, v 1] := by
  ext i; fin_cases i <;> rfl

/-- Induction over `ιMulti ℝ 2 ![X, Y]`. -/
theorem wedge2_induction {P : ⋀[ℝ]^2 E → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : ℝ) x, P x → P (c • x))
    (hgen : ∀ X Y : E, P (ιMulti ℝ 2 ![X, Y])) (ξ : ⋀[ℝ]^2 E) : P ξ :=
  wedge_induction h0 hadd hsmul (fun v ↦ by rw [fin_two_eta v]; exact hgen _ _) ξ

theorem ιMulti_two_add_right (x y y' : E) :
    ιMulti ℝ 2 ![x, y + y'] = ιMulti ℝ 2 ![x, y] + ιMulti ℝ 2 ![x, y'] := by
  have h := (ιMulti ℝ 2 (M := E)).map_update_add ![x, 0] 1 y y'
  have e : ∀ z : E, Function.update ![x, (0 : E)] 1 z = ![x, z] := fun z ↦ by
    ext i; fin_cases i <;> simp
  simpa only [e] using h

theorem ιMulti_two_add_left (x x' y : E) :
    ιMulti ℝ 2 ![x + x', y] = ιMulti ℝ 2 ![x, y] + ιMulti ℝ 2 ![x', y] := by
  have h := (ιMulti ℝ 2 (M := E)).map_update_add ![0, y] 0 x x'
  have e : ∀ z : E, Function.update ![(0 : E), y] 0 z = ![z, y] := fun z ↦ by
    ext i; fin_cases i <;> simp
  simpa only [e] using h

theorem ιMulti_two_smul_right (c : ℝ) (x y : E) :
    ιMulti ℝ 2 ![x, c • y] = c • ιMulti ℝ 2 ![x, y] := by
  have h := (ιMulti ℝ 2 (M := E)).map_update_smul ![x, 0] 1 c y
  have e : ∀ z : E, Function.update ![x, (0 : E)] 1 z = ![x, z] := fun z ↦ by
    ext i; fin_cases i <;> simp
  simpa only [e] using h

theorem ιMulti_two_smul_left (c : ℝ) (x y : E) :
    ιMulti ℝ 2 ![c • x, y] = c • ιMulti ℝ 2 ![x, y] := by
  have h := (ιMulti ℝ 2 (M := E)).map_update_smul ![0, y] 0 c x
  have e : ∀ z : E, Function.update ![(0 : E), y] 0 z = ![z, y] := fun z ↦ by
    ext i; fin_cases i <;> simp
  simpa only [e] using h

theorem ιMulti_two_swap (x y : E) :
    ιMulti ℝ 2 ![y, x] = -ιMulti ℝ 2 ![x, y] := by
  have h := (ιMulti ℝ 2 (M := E)).map_swap ![x, y] (i := 0) (j := 1) (by decide)
  have e : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [e] at h
  exact h

/-- The bilinear wedge `x ∧ y ∈ ⋀[ℝ]^2 E`. -/
def wedge2 : E →ₗ[ℝ] E →ₗ[ℝ] ⋀[ℝ]^2 E :=
  LinearMap.mk₂ ℝ (fun x y ↦ ιMulti ℝ 2 ![x, y]) ιMulti_two_add_left ιMulti_two_smul_left
    ιMulti_two_add_right ιMulti_two_smul_right

theorem wedge2_apply (x y : E) : wedge2 x y = ιMulti ℝ 2 ![x, y] := rfl

end RicciGeometry
