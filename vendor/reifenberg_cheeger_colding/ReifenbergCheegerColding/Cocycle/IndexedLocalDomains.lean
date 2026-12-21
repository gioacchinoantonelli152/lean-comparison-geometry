/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Cocycle.LocalDomains
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# Indexed local overlap domains

The actual reciprocal smooth family produces the homeomorphism defining the
local overlap domains. Its distance from the corresponding isometry follows
from the two required global value estimates. No homeomorphism or composition
estimate is supplied as an additional input.
-/

public section

open Set Metric
open scoped ContDiff

namespace ReifenbergCheegerColding

/-- The actual composition `I21 ∘ I10` defines the local overlap domains with
a quantitative closure-to-complement gap. Only the value estimates for these
two maps are needed. The domains need not be nonempty. -/
theorem exists_indexed_local_domains
    (n : ℕ) (P r t ε : ℝ) (hP : 2 ≤ P) (hr : 2 ≤ r)
    (ht : 0 < t) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / (16 * P))
    (I : {I : (a b : Fin 3) → a ≠ b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm})
    (A : {A : (a b : Fin 3) → a ≠ b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : Fin 3) (hab : a ≠ b), A b a hab.symm = (A a b hab).symm})
    (hsmooth : ∀ (a b : Fin 3) (hab : a ≠ b),
      ContDiff ℝ ∞ (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hclose10 : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖I.val 1 0 (by decide) x - A.val 1 0 (by decide) x‖ ≤ ε * t)
    (hclose21 : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖I.val 2 1 (by decide) x - A.val 2 1 (by decide) x‖ ≤ ε * t) :
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        (fun x => I.val 2 1 (by decide) (I.val 1 0 (by decide) x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        dist (Q x) (A.val 2 1 (by decide) (A.val 1 0 (by decide) x)) ≤ 2 * ε * t) ∧
      Bornology.IsBounded
        (Q '' ball 0 ((1 - 1 / (2 * P)) * r * t) ∩
          ball 0 ((1 - 1 / (2 * P)) * r * t)) ∧
      IsOpen (Q '' ball 0 (r * t) ∩ ball 0 (r * t)) ∧
      (∀ x ∈ closure
        (Q '' ball 0 ((1 - 1 / (2 * P)) * r * t) ∩
          ball 0 ((1 - 1 / (2 * P)) * r * t)),
        ∀ y ∉ (Q '' ball 0 (r * t) ∩ ball 0 (r * t)),
          t / (2 * P) ≤ dist x y) := by
  let e := (I.val 1 0 (by decide)).trans (I.val 2 1 (by decide))
  have he : Continuous (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (hsmooth 2 1 (by decide)).continuous.comp (hsmooth 1 0 (by decide)).continuous
  have heinv : Continuous (e.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
    change Continuous (fun x => (I.val 1 0 (by decide)).symm
      ((I.val 2 1 (by decide)).symm x))
    rw [← I.property 1 0 (by decide), ← I.property 2 1 (by decide)]
    exact (hsmooth 0 1 (by decide)).continuous.comp (hsmooth 1 2 (by decide)).continuous
  let Q : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toEquiv := e
      continuous_toFun := he
      continuous_invFun := heinv }
  have hQclose (x : EuclideanSpace ℝ (Fin n)) :
      dist (Q x) (A.val 2 1 (by decide) (A.val 1 0 (by decide) x)) ≤ 2 * ε * t := by
    change dist (I.val 2 1 (by decide) (I.val 1 0 (by decide) x))
      (A.val 2 1 (by decide) (A.val 1 0 (by decide) x)) ≤ 2 * ε * t
    have hfirst : dist (I.val 2 1 (by decide) (I.val 1 0 (by decide) x))
        (A.val 2 1 (by decide) (I.val 1 0 (by decide) x)) ≤ ε * t := by
      simpa only [dist_eq_norm] using hclose21 (I.val 1 0 (by decide) x)
    have hsecond : dist (I.val 1 0 (by decide) x) (A.val 1 0 (by decide) x) ≤ ε * t := by
      simpa only [dist_eq_norm] using hclose10 x
    calc
      _ ≤ dist (I.val 2 1 (by decide) (I.val 1 0 (by decide) x))
            (A.val 2 1 (by decide) (I.val 1 0 (by decide) x)) +
          dist (A.val 2 1 (by decide) (I.val 1 0 (by decide) x))
            (A.val 2 1 (by decide) (A.val 1 0 (by decide) x)) := dist_triangle _ _ _
      _ = dist (I.val 2 1 (by decide) (I.val 1 0 (by decide) x))
            (A.val 2 1 (by decide) (I.val 1 0 (by decide) x)) +
          dist (I.val 1 0 (by decide) x) (A.val 1 0 (by decide) x) := by
        rw [(A.val 2 1 (by decide)).dist_eq]
      _ ≤ ε * t + ε * t := add_le_add hfirst hsecond
      _ = 2 * ε * t := by ring
  have hQclose' (x : EuclideanSpace ℝ (Fin n)) :
      dist (Q x) ((A.val 1 0 (by decide)).trans (A.val 2 1 (by decide)) x) ≤ 2 * ε * t := by
    simpa only [IsometryEquiv.trans_apply] using hQclose x
  obtain ⟨hbounded, hopen, hgap⟩ := image_ball_inter_local_domains Q
    ((A.val 1 0 (by decide)).trans (A.val 2 1 (by decide))) 0
    P r t ε hP hr ht hε hsmall hQclose'
  refine ⟨Q, rfl, hQclose, hbounded, hopen, ?_⟩
  intro x hx y hy
  calc
    t / (2 * P) = (1 / (2 * P)) * t := by ring
    _ ≤ dist x y := hgap x hx y hy

end ReifenbergCheegerColding
