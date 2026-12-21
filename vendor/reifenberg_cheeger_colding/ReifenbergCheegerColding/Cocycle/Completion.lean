module

public import ReifenbergCheegerColding.Cocycle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Quarantined provider for the positive-output specialization of Proposition 7.4.
The exact source-facing theorem is sealed only after independent verification. -/

public section
open Metric
namespace ReifenbergCheegerColding

/-- Complete all six indexed path laws on the smaller positive ball from
strict approximate compatibility and the single source path law. -/
theorem indexed_cocycle_completion_proof (n : ℕ)
    (I : {I : (a b : Fin 3) → a ≠ b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm})
    (r : {r : ℝ // 0 < r}) (ε : ℝ) (hε : 0 < ε) (hεr : ε < r.val)
    (happrox : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 r.val →
      ‖I.val c b hbc.symm (I.val b a hab.symm x) - I.val c a hac.symm x‖ < ε)
    (hone : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 r.val →
      I.val 1 0 (by decide) x ∈ Metric.ball 0 r.val →
      I.val 2 1 (by decide) (I.val 1 0 (by decide) x) ∈ Metric.ball 0 r.val →
      I.val 2 0 (by decide) x = I.val 2 1 (by decide) (I.val 1 0 (by decide) x)) :
    ReifenbergCheegerColding.indexed_cocycle n I ⟨r.val - ε, sub_pos.mpr hεr⟩ := by
  let E := EuclideanSpace ℝ (Fin n)
  let s : {s : ℝ // 0 < s} := ⟨r.val - ε, sub_pos.mpr hεr⟩
  have hball {x : E} (hx : x ∈ ball 0 (r.val - ε)) : x ∈ ball 0 r.val :=
    ball_subset_ball (sub_le_self _ hε.le) hx
  have hentry (u v : E) (hv : v ∈ ball 0 (r.val - ε)) (huv : ‖u - v‖ < ε) :
      u ∈ ball 0 r.val := by
    have hvnorm : ‖v‖ < r.val - ε := by
      simpa only [mem_ball, dist_zero_right] using hv
    have hunorm : ‖u‖ < r.val := by
      calc
        ‖u‖ ≤ ‖u - v‖ + ‖v‖ := norm_le_norm_sub_add u v
        _ < ε + (r.val - ε) := add_lt_add huv hvnorm
        _ = r.val := by ring
    simpa only [mem_ball, dist_zero_right] using hunorm
  have h012 : ∀ x : E, x ∈ ball 0 (r.val - ε) →
      I.val 1 0 (by decide) x ∈ ball 0 (r.val - ε) →
      I.val 2 1 (by decide) (I.val 1 0 (by decide) x) ∈ ball 0 (r.val - ε) →
      I.val 2 0 (by decide) x = I.val 2 1 (by decide) (I.val 1 0 (by decide) x) := by
    intro x hx hy hz
    exact hone x (hball hx) (hball hy) (hball hz)
  have h201 : ∀ x : E, x ∈ ball 0 (r.val - ε) →
      I.val 0 2 (by decide) x ∈ ball 0 (r.val - ε) →
      I.val 1 0 (by decide) (I.val 0 2 (by decide) x) ∈ ball 0 (r.val - ε) →
      I.val 1 2 (by decide) x = I.val 1 0 (by decide) (I.val 0 2 (by decide) x) := by
    intro x hx hy hz
    let y : E := I.val 0 2 (by decide) x
    have hcancel : I.val 2 0 (by decide) y = x := by
      dsimp only [y]
      rw [I.property 0 2 (by decide), Equiv.symm_apply_apply]
    have herr := happrox 0 1 2 (by decide) (by decide) (by decide) y (hball hy)
    rw [hcancel] at herr
    have hlast : I.val 2 1 (by decide) (I.val 1 0 (by decide) y) ∈ ball 0 r.val :=
      hentry _ x hx herr
    have he := hone y (hball hy) (hball hz) hlast
    rw [hcancel] at he
    have he' := congrArg (I.val 1 2 (by decide)) he
    rw [I.property 1 2 (by decide), Equiv.apply_symm_apply] at he'
    exact he'
  have h021 : ∀ x : E, x ∈ ball 0 (r.val - ε) →
      I.val 2 0 (by decide) x ∈ ball 0 (r.val - ε) →
      I.val 1 2 (by decide) (I.val 2 0 (by decide) x) ∈ ball 0 (r.val - ε) →
      I.val 1 0 (by decide) x = I.val 1 2 (by decide) (I.val 2 0 (by decide) x) := by
    intro x hx hy hz
    have herr₁ := happrox 0 2 1 (by decide) (by decide) (by decide) x (hball hx)
    have herr₁' : ‖I.val 1 0 (by decide) x -
        I.val 1 2 (by decide) (I.val 2 0 (by decide) x)‖ < ε := by
      rw [norm_sub_rev]
      exact herr₁
    have hmiddle : I.val 1 0 (by decide) x ∈ ball 0 r.val :=
      hentry _ _ hz herr₁'
    have herr₂ := happrox 0 1 2 (by decide) (by decide) (by decide) x (hball hx)
    have hlast : I.val 2 1 (by decide) (I.val 1 0 (by decide) x) ∈ ball 0 r.val :=
      hentry _ _ hy herr₂
    have he := hone x (hball hx) hmiddle hlast
    have he' := congrArg (I.val 1 2 (by decide)) he
    rw [I.property 1 2 (by decide), Equiv.apply_symm_apply] at he'
    exact he'.symm
  have h210 := indexed_cocycle_path_reverse n I s 0 1 2
    (by decide) (by decide) (by decide) h012
  have h102 := indexed_cocycle_path_reverse n I s 2 0 1
    (by decide) (by decide) (by decide) h201
  have h120 := indexed_cocycle_path_reverse n I s 0 2 1
    (by decide) (by decide) (by decide) h021
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
  all_goals first
    | exact h012
    | exact h021
    | exact h102
    | exact h120
    | exact h201
    | exact h210

end ReifenbergCheegerColding
