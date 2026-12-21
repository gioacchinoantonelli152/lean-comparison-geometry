/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Calculus.ScaledLocalGlobalization
public import ReifenbergCheegerColding.Cocycle.IndexedCycleBounds
public import ReifenbergCheegerColding.Cocycle.IndexedLocalDomains
public import ReifenbergCheegerColding.Cocycle.ErrorBudget
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An actual cutoff for the indexed local reverse cycle

Constants are selected from dimension and the radius parameter before the
scale, maps or error. The indexed domain and cycle estimates supply every
premise of the scaled cutoff theorem. One homeomorphism supplies all agreement
clauses and both directions of the value, first and second derivative bounds.
-/

public section

open Set Metric
open scoped ContDiff

namespace ReifenbergCheegerColding

/-- Produce a smooth global cutoff for the actual indexed reverse cycle on
the actual local overlap domains. This does not yet construct the modified
reciprocal family or its completed cocycle law. -/
theorem exists_indexed_local_cutoff (n P : ℕ) (hP : 2 ≤ P) :
    ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ K * δ ≤ 1 ∧
      δ ≤ 1 / (2 * (P : ℝ) * (4 + 3 * (7 * K))) ∧
      δ ≤ 1 / (100 * (P : ℝ)) ∧
      ∀ (t r ε : ℝ) (_ : 0 < t) (_ : 2 ≤ r) (_ : 0 ≤ ε) (_ : ε < δ)
        (I : {I : (a b : Fin 3) → a ≠ b →
            (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm})
        (A : {A : (a b : Fin 3) → a ≠ b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : Fin 3) (hab : a ≠ b), A b a hab.symm = (A a b hab).symm})
        (_ : ∀ (a b : Fin 3) (hab : a ≠ b),
          ContDiff ℝ ∞ (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
        (_ : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
          (x : EuclideanSpace ℝ (Fin n)), x ∈ ball 0 (r * t) →
          ‖A.val c b hbc.symm (A.val b a hab.symm x) - A.val c a hac.symm x‖ ≤ ε * t)
        (_ : ∀ (a b : Fin 3) (hab : a ≠ b) (x : EuclideanSpace ℝ (Fin n)),
          ‖I.val a b hab x - A.val a b hab x‖ ≤ ε * t ∧
          ‖fderiv ℝ (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
            fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ ε ∧
          ‖fderiv ℝ (fderiv ℝ
            (I.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ ε / t),
      ∃ F : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
        ContDiff ℝ ∞ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
        ContDiff ℝ ∞ (F.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
        (∀ x ∈ closure
          ((fun y : EuclideanSpace ℝ (Fin n) => I.val 2 1 (by decide) (I.val 1 0 (by decide) y)) ''
              ball 0 ((1 - 1 / (2 * (P : ℝ))) * r * t) ∩
            ball 0 ((1 - 1 / (2 * (P : ℝ))) * r * t)),
          F x = I.val 2 0 (by decide) (I.val 0 1 (by decide) (I.val 1 2 (by decide) x))) ∧
        (∀ x ∉
          ((fun y : EuclideanSpace ℝ (Fin n) => I.val 2 1 (by decide) (I.val 1 0 (by decide) y)) ''
              ball 0 (r * t) ∩ ball 0 (r * t)), F x = x) ∧
        (∀ x ∈
          ((fun y : EuclideanSpace ℝ (Fin n) => I.val 2 1 (by decide) (I.val 1 0 (by decide) y)) ''
              ball 0 (r * t) ∩ ball 0 (r * t)),
          I.val 2 0 (by decide) (I.val 0 1 (by decide) (I.val 1 2 (by decide) x)) = x → F x = x) ∧
        (∀ x : EuclideanSpace ℝ (Fin n),
          ‖F x - x‖ ≤ K * ε * t ∧
          ‖fderiv ℝ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ K * ε ∧
          ‖fderiv ℝ (fderiv ℝ
            (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ K * ε / t ∧
          ‖F.symm x - x‖ ≤ K * ε * t ∧
          ‖fderiv ℝ (F.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ K * ε ∧
          ‖fderiv ℝ (fderiv ℝ
            (F.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ K * ε / t) := by
  have hP' : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (by norm_num) hP'
  let η : ℝ := 1 / (2 * (P : ℝ))
  have hη : 0 < η := one_div_pos.mpr (mul_pos (by norm_num) hPpos)
  obtain ⟨Dcut, δcut, _, hδcut, _, hcut⟩ :=
    exists_scaled_local_cutoff_homeomorph n η hη
  obtain ⟨K, D, δ₀, hK, hKcut, hD, _, hδ₀, hδsix, hδsixteen,
      hδcutcap, hKδ₀, hδradius⟩ :=
    exists_cocycle_cutoff_error_budget (P : ℝ) Dcut δcut hP' hδcut
  let δ : ℝ := min δ₀ (1 / (100 * (P : ℝ)))
  have hδpos : 0 < δ :=
    lt_min hδ₀ (one_div_pos.mpr (mul_pos (by norm_num) hPpos))
  have hδle : δ ≤ δ₀ := min_le_left _ _
  have hKnonneg : 0 ≤ K := le_trans zero_le_one hK
  rw [hD] at hδradius
  refine ⟨K, δ, hK, hδpos,
    (mul_le_mul_of_nonneg_left hδle hKnonneg).trans hKδ₀,
    hδle.trans hδradius, min_le_right _ _, ?_⟩
  intro t r ε ht hr hε hsmall I A hsmooth happrox hclose
  let E := EuclideanSpace ℝ (Fin n)
  let q : E → E := fun x => I.val 2 1 (by decide) (I.val 1 0 (by decide) x)
  let H : E → E := fun x => I.val 2 0 (by decide)
    (I.val 0 1 (by decide) (I.val 1 2 (by decide) x))
  let U : Set E := q '' ball 0 ((1 - 1 / (2 * (P : ℝ))) * r * t) ∩
    ball 0 ((1 - 1 / (2 * (P : ℝ))) * r * t)
  let V : Set E := q '' ball 0 (r * t) ∩ ball 0 (r * t)
  have hεsix : ε ≤ 1 / 6 := (hsmall.le.trans hδle).trans hδsix
  have hεsixteen : ε ≤ 1 / (16 * (P : ℝ)) :=
    (hsmall.le.trans hδle).trans hδsixteen
  have h40ε : 0 ≤ 40 * ε := mul_nonneg (by norm_num) hε
  have h40small : 40 * ε < δcut :=
    (mul_lt_mul_of_pos_left (hsmall.trans_le hδle) (by norm_num)).trans_le hδcutcap
  obtain ⟨Q, hQ, _, hbounded, hopen, hgap⟩ :=
    exists_indexed_local_domains n (P : ℝ) r t ε hP' hr ht hε hεsixteen
      I A hsmooth (fun x => (hclose 1 0 (by decide) x).1)
      (fun x => (hclose 2 1 (by decide) x).1)
  simp only [hQ] at hbounded hopen hgap
  have hU : Bornology.IsBounded U := hbounded
  have hV : IsOpen V := hopen
  have hsep : ∀ x ∈ closure U, ∀ y ∉ V, η * t ≤ dist x y := by
    intro x hx y hy
    calc
      η * t = t / (2 * (P : ℝ)) := by dsimp only [η]; ring
      _ ≤ dist x y := hgap x hx y hy
  obtain ⟨hHsmooth, hHvalue, hHderiv⟩ :=
    contDiff_and_bounds_indexed_reverse_cycle n t r ε ht hr hε hεsix I A hsmooth happrox hclose
  have hH : ContDiffOn ℝ ∞ H V := hHsmooth.contDiffOn
  have h13 : 13 * ε ≤ 40 * ε :=
    mul_le_mul_of_nonneg_right (by norm_num : (13 : ℝ) ≤ 40) hε
  have h20 : 20 * ε ≤ 40 * ε :=
    mul_le_mul_of_nonneg_right (by norm_num : (20 : ℝ) ≤ 40) hε
  have h36 : 36 * ε ≤ 40 * ε :=
    mul_le_mul_of_nonneg_right (by norm_num : (36 : ℝ) ≤ 40) hε
  have hHbound : ∀ x ∈ V, ‖H x - x‖ ≤ (40 * ε) * t ∧
      ‖fderiv ℝ H x - ContinuousLinearMap.id ℝ E‖ ≤ 40 * ε := by
    intro x hx
    have hxball : x ∈ ball 0 (r * t) := hx.2
    exact ⟨(hHvalue x hxball).trans (mul_le_mul_of_nonneg_right h13 ht.le),
      (hHderiv x).1.trans h20⟩
  have hHsecond : ∀ x ∈ V, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ (40 * ε) / t := by
    intro x _
    exact (hHderiv x).2.trans (div_le_div_of_nonneg_right h36 ht.le)
  obtain ⟨F, hF, hFi, hagree, hoff, hfixed, hfirst, hsecond⟩ :=
    hcut t ht U V hU hV hsep H hH (40 * ε) h40ε h40small hHbound
  have hbothsecond := hsecond hHsecond
  have hscale : Dcut * (40 * ε) ≤ K * ε := by
    calc
      Dcut * (40 * ε) = (40 * Dcut) * ε := by ring
      _ ≤ K * ε := mul_le_mul_of_nonneg_right hKcut hε
  have hscalezero : Dcut * (40 * ε) * t ≤ K * ε * t :=
    mul_le_mul_of_nonneg_right hscale ht.le
  have hscalesecond : Dcut * (40 * ε) / t ≤ K * ε / t :=
    div_le_div_of_nonneg_right hscale ht.le
  refine ⟨F, hF, hFi, hagree, hoff, hfixed, ?_⟩
  intro x
  obtain ⟨hz, hfirstderiv, hiz, hinvderiv⟩ := hfirst x
  obtain ⟨hsecondderiv, hinvsecond⟩ := hbothsecond x
  exact ⟨hz.trans hscalezero, hfirstderiv.trans hscale,
    hsecondderiv.trans hscalesecond, hiz.trans hscalezero,
    hinvderiv.trans hscale, hinvsecond.trans hscalesecond⟩

end ReifenbergCheegerColding
