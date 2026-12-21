/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Calculus.LocalCycleBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bounds for the actual indexed reverse cycle

The reciprocal indexed isometries and their initial approximate cocycle law
produce the reference-loop displacement needed by the generic cycle estimate.
The resulting bounds concern the actual smooth maps, with no additional loop
hypothesis and no local modification construction.
-/

public section

open scoped ContDiff

namespace ReifenbergCheegerColding

/-- The reverse cycle `I20 ∘ I01 ∘ I12` is smooth and close to identity, using
only the initial indexed isometry defects and global closeness of the actual
maps. The value bound is local, while both derivative bounds are global. -/
theorem contDiff_and_bounds_indexed_reverse_cycle
    (n : ℕ) (t r ε : ℝ) (ht : 0 < t) (hr : 2 ≤ r)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 6)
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
        (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ ε / t) :
    ContDiff ℝ ∞ (fun x => I.val 2 0 (by decide)
      (I.val 0 1 (by decide) (I.val 1 2 (by decide) x))) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 (r * t) →
        ‖I.val 2 0 (by decide) (I.val 0 1 (by decide) (I.val 1 2 (by decide) x)) - x‖ ≤
          13 * ε * t) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (fun y => I.val 2 0 (by decide)
            (I.val 0 1 (by decide) (I.val 1 2 (by decide) y))) x -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ 20 * ε ∧
        ‖fderiv ℝ (fderiv ℝ (fun y => I.val 2 0 (by decide)
          (I.val 0 1 (by decide) (I.val 1 2 (by decide) y)))) x‖ ≤ 36 * ε / t) := by
  have hloop (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < r * t) :
      ‖A.val 2 0 (by decide) (A.val 0 1 (by decide) (A.val 1 2 (by decide) x)) - x‖ ≤
        ε * t := by
    have hxball : x ∈ Metric.ball 0 (r * t) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hdef :
        ‖A.val 1 0 (by decide) (A.val 0 2 (by decide) x) - A.val 1 2 (by decide) x‖ ≤
          ε * t :=
      happrox 2 0 1 (by decide) (by decide) (by decide) x hxball
    have hcancel : A.val 2 0 (by decide)
        (A.val 0 1 (by decide) (A.val 1 0 (by decide) (A.val 0 2 (by decide) x))) = x := by
      rw [A.property 1 0 (by decide), IsometryEquiv.symm_apply_apply,
        A.property 0 2 (by decide), IsometryEquiv.symm_apply_apply]
    calc
      ‖A.val 2 0 (by decide) (A.val 0 1 (by decide) (A.val 1 2 (by decide) x)) - x‖ =
          ‖A.val 2 0 (by decide) (A.val 0 1 (by decide) (A.val 1 2 (by decide) x)) -
            A.val 2 0 (by decide) (A.val 0 1 (by decide)
              (A.val 1 0 (by decide) (A.val 0 2 (by decide) x)))‖ := by rw [hcancel]
      _ = ‖A.val 1 2 (by decide) x -
          A.val 1 0 (by decide) (A.val 0 2 (by decide) x)‖ := by
        simpa only [dist_eq_norm] using
          ((A.val 2 0 (by decide)).dist_eq
            (A.val 0 1 (by decide) (A.val 1 2 (by decide) x))
            (A.val 0 1 (by decide) (A.val 1 0 (by decide) (A.val 0 2 (by decide) x)))).trans
            ((A.val 0 1 (by decide)).dist_eq
              (A.val 1 2 (by decide) x)
              (A.val 1 0 (by decide) (A.val 0 2 (by decide) x)))
      _ = ‖A.val 1 0 (by decide) (A.val 0 2 (by decide) x) -
          A.val 1 2 (by decide) x‖ := norm_sub_rev _ _
      _ ≤ ε * t := hdef
  obtain ⟨hcycle, hvalue, hderiv⟩ :=
    contDiff_and_bounds_triple_comp_of_isometry_loop_bound
      (I.val 1 2 (by decide)) (I.val 0 1 (by decide)) (I.val 2 0 (by decide))
      (A.val 1 2 (by decide)) (A.val 0 1 (by decide)) (A.val 2 0 (by decide))
      r t ε hr ht hε hsmall
      (hsmooth 1 2 (by decide)) (hsmooth 0 1 (by decide)) (hsmooth 2 0 (by decide))
      (hclose 1 2 (by decide)) (hclose 0 1 (by decide)) (hclose 2 0 (by decide)) hloop
  refine ⟨hcycle, ?_, hderiv⟩
  intro x hx
  exact hvalue x (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

end ReifenbergCheegerColding
