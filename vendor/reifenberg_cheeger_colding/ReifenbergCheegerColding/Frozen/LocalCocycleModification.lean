--
module

public import ReifenbergCheegerColding.Cocycle.LocalModification
import Mathlib.Tactic.Linarith

public section
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- Smooth operator-norm positive-radius specialization of the corrected
three-map modification lemma. All local construction is part of the conclusion. -/
theorem exists_smooth_local_cocycle_modification :
∀ (n P : ℕ) (hP : 2 ≤ P),
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (t r ε : ℝ) (ht : 0 < t) (hr : 2 ≤ r) (hε : 0 ≤ ε) (hsmall : ε < δ)
      (I : {I : (a b : Fin 3) → a ≠ b →
          (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
        ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm})
      (A : {A : (a b : Fin 3) → a ≠ b →
          (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
        ∀ (a b : Fin 3) (hab : a ≠ b), A b a hab.symm = (A a b hab).symm})
      (hsmooth : ∀ (a b : Fin 3) (hab : a ≠ b),
        ContDiff ℝ ∞ (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      (happrox : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
        (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (r * t) →
        ‖A.val c b hbc.symm (A.val b a hab.symm x) - A.val c a hac.symm x‖ ≤ ε * t)
      (hclose : ∀ (a b : Fin 3) (hab : a ≠ b) (x : EuclideanSpace ℝ (Fin n)),
        ‖I.val a b hab x - A.val a b hab x‖ ≤ ε * t ∧
        ‖fderiv ℝ (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ ε ∧
        ‖fderiv ℝ (fderiv ℝ
          (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ ε / t),
    ∃ L : {L : (a b : Fin 3) → a ≠ b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : Fin 3) (hab : a ≠ b), L b a hab.symm = (L a b hab).symm},
      (∀ (a b : Fin 3) (hab : a ≠ b),
        ContDiff ℝ ∞ (L.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
      L.val 1 0 (by decide) = I.val 1 0 (by decide) ∧
      L.val 2 0 (by decide) = I.val 2 0 (by decide) ∧
      (∀ y : EuclideanSpace ℝ (Fin n),
        y ∉ (I.val 1 0 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
          Metric.ball 0 (r * t) →
        L.val 2 1 (by decide) y = I.val 2 1 (by decide) y) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 (r * t) →
        I.val 2 1 (by decide) (I.val 1 0 (by decide) x) = I.val 2 0 (by decide) x →
        L.val 2 1 (by decide) (I.val 1 0 (by decide) x) =
          I.val 2 1 (by decide) (I.val 1 0 (by decide) x)) ∧
      ReifenbergCheegerColding.indexed_cocycle n L
        ⟨(1 - 1 / (P : ℝ)) * r * t, by
          have hP' : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
          have hPpos : (0 : ℝ) < (P : ℝ) := by linarith only [hP']
          have hrpos : 0 < r := by linarith only [hr]
          have hfactor : 0 < 1 - 1 / (P : ℝ) := by
            apply sub_pos.mpr
            apply (div_lt_iff₀ hPpos).mpr
            linarith only [hP']
          exact mul_pos (mul_pos hfactor hrpos) ht⟩ ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖L.val 2 1 (by decide) x - I.val 2 1 (by decide) x‖ ≤ C * ε * t ∧
        ‖fderiv ℝ (L.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (I.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ C * ε ∧
        ‖fderiv ℝ (fderiv ℝ
            (L.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
          fderiv ℝ (fderiv ℝ
            (I.val 2 1 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C * ε / t ∧
        ‖L.val 1 2 (by decide) x - I.val 1 2 (by decide) x‖ ≤ C * ε * t ∧
        ‖fderiv ℝ (L.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (I.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ C * ε ∧
        ‖fderiv ℝ (fderiv ℝ
            (L.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
          fderiv ℝ (fderiv ℝ
            (I.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C * ε / t) :=
--
by exact ReifenbergCheegerColding.smooth_local_cocycle_modification_proof
--
--
end ReifenbergCheegerColding
--
