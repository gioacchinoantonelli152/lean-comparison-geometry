/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Cocycle.IndexedLocalCutoff
public import ReifenbergCheegerColding.Calculus.ModificationBounds
public import ReifenbergCheegerColding.Cocycle.Family
public import ReifenbergCheegerColding.Cocycle.RadiusMargins
public import ReifenbergCheegerColding.Cocycle.ModificationAlgebra
public import ReifenbergCheegerColding.Cocycle.DefectStability
public import ReifenbergCheegerColding.Frozen.CocycleCompletion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth local modification of a reciprocal three-edge family

This provider has the exact smooth operator-norm positive-radius type.
It uses one actual cutoff and one actual reciprocal output family throughout.
-/

public section
open Set Metric
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- A small perturbation of a point in the inner radius lies in the larger ball. -/
private theorem norm_lt_of_norm_sub_le_of_radius_margin
    {E : Type*} [NormedAddCommGroup E] (u v : E) (e q R s : ℝ)
    (huv : ‖u - v‖ ≤ e) (hv : ‖v‖ < R) (he : e < q) (hs : s - R = q) :
    ‖u‖ < s := by
  have hsum : ‖u - v‖ + ‖v‖ < q + R := add_lt_add (huv.trans_lt he) hv
  have hbound : ‖u‖ < q + R := (norm_le_norm_sub_add u v).trans_lt hsum
  have hradius : q + R = s := by linarith only [hs]
  exact hradius ▸ hbound

/-- Exact provider for the smooth operator-norm local modification gate. -/
theorem smooth_local_cocycle_modification_proof :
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
            (I.val 1 2 (by decide) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ C * ε / t) := by
  intro n P hP
  obtain ⟨K, δ, hK, hδ, hKδ, hδradius, _, hcut⟩ := exists_indexed_local_cutoff n P hP
  have hKnonneg : 0 ≤ K := le_trans zero_le_one hK
  have hCpos : 0 < 7 * K := mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hK)
  have hCone : 1 ≤ 7 * K := by linarith only [hK]
  refine ⟨7 * K, δ, hCpos, hδ, ?_⟩
  intro t r ε ht hr hε hsmall I A hsmooth happrox hclose
  let E := EuclideanSpace ℝ (Fin n)
  have hP' : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hKε : K * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsmall.le hKnonneg).trans hKδ
  obtain ⟨F, hF, hFi, hagree, hoff, hfixed, hFbounds⟩ :=
    hcut t r ε ht hr hε hsmall I A hsmooth happrox hclose
  have hI01 : I.val 0 1 (by decide) = (I.val 1 0 (by decide)).symm :=
    I.property 1 0 (by decide)
  have hI02 : I.val 0 2 (by decide) = (I.val 2 0 (by decide)).symm :=
    I.property 2 0 (by decide)
  have hI12 : I.val 1 2 (by decide) = (I.val 2 1 (by decide)).symm :=
    I.property 2 1 (by decide)
  have hA12 : A.val 1 2 (by decide) = (A.val 2 1 (by decide)).symm :=
    A.property 2 1 (by decide)
  have hIinvsmooth : ContDiff ℝ ∞ ((I.val 2 1 (by decide)).symm : E → E) := by
    simpa only [hI12] using hsmooth 1 2 (by decide)
  have hIinvbounds (x : E) :
      ‖(I.val 2 1 (by decide)).symm x - (A.val 2 1 (by decide)).symm x‖ ≤ ε * t ∧
      ‖fderiv ℝ ((I.val 2 1 (by decide)).symm : E → E) x -
        fderiv ℝ ((A.val 2 1 (by decide)).symm : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ ((I.val 2 1 (by decide)).symm : E → E)) x‖ ≤ ε / t := by
    simpa only [hI12, hA12] using hclose 1 2 (by decide) x
  let J : E ≃ E := (I.val 2 1 (by decide)).trans F.toEquiv
  obtain ⟨hJsmooth, hJinvsmooth, hJbounds⟩ :=
    contDiff_and_bounds_modification_sub (I.val 2 1 (by decide)) F.toEquiv
      (A.val 2 1 (by decide)) t ε K ht hε hK hKε
      (hsmooth 2 1 (by decide)) hIinvsmooth hF hFi
      (hclose 2 1 (by decide)) hIinvbounds
      (fun x => ⟨(hFbounds x).1, (hFbounds x).2.1, (hFbounds x).2.2.1⟩)
      (fun x => (hFbounds x).2.2.2)
  obtain ⟨L, hL10, hL20, hL21⟩ :=
    exists_reciprocal_fin3_family (I.val 1 0 (by decide)) (I.val 2 0 (by decide)) J
  have hL01 : L.val 0 1 (by decide) = I.val 0 1 (by decide) := by
    rw [L.property 1 0 (by decide), hL10, ← hI01]
  have hL02 : L.val 0 2 (by decide) = I.val 0 2 (by decide) := by
    rw [L.property 2 0 (by decide), hL20, ← hI02]
  have hL12 : L.val 1 2 (by decide) = J.symm := by
    rw [L.property 2 1 (by decide), hL21]
  have hLsmooth : ∀ (a b : Fin 3) (hab : a ≠ b),
      ContDiff ℝ ∞ (L.val a b hab : E → E) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · change ContDiff ℝ ∞ (L.val 0 1 (by decide) : E → E)
      rw [hL01]
      exact hsmooth 0 1 (by decide)
    · change ContDiff ℝ ∞ (L.val 0 2 (by decide) : E → E)
      rw [hL02]
      exact hsmooth 0 2 (by decide)
    · change ContDiff ℝ ∞ (L.val 1 0 (by decide) : E → E)
      rw [hL10]
      exact hsmooth 1 0 (by decide)
    · exact (hab rfl).elim
    · change ContDiff ℝ ∞ (L.val 1 2 (by decide) : E → E)
      rw [hL12]
      exact hJinvsmooth
    · change ContDiff ℝ ∞ (L.val 2 0 (by decide) : E → E)
      rw [hL20]
      exact hsmooth 2 0 (by decide)
    · change ContDiff ℝ ∞ (L.val 2 1 (by decide) : E → E)
      rw [hL21]
      exact hJsmooth
    · exact (hab rfl).elim
  have hmod21 (x : E) :
      ‖L.val 2 1 (by decide) x - I.val 2 1 (by decide) x‖ ≤ (7 * K) * ε * t := by
    simpa only [hL21] using (hJbounds x).1
  have hmod12 (x : E) :
      ‖L.val 1 2 (by decide) x - I.val 1 2 (by decide) x‖ ≤ (7 * K) * ε * t := by
    simpa only [hL12, hI12] using (hJbounds x).2.2.2.1
  have hmodnonneg : 0 ≤ (7 * K) * ε * t :=
    mul_nonneg (mul_nonneg hCpos.le hε) ht.le
  have hmodall : ∀ (a b : Fin 3) (hab : a ≠ b) (x : E),
      ‖L.val a b hab x - I.val a b hab x‖ ≤ (7 * K) * ε * t := by
    intro a b hab x
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · change ‖L.val 0 1 (by decide) x - I.val 0 1 (by decide) x‖ ≤ (7 * K) * ε * t
      simpa only [hL01, sub_self, norm_zero] using hmodnonneg
    · change ‖L.val 0 2 (by decide) x - I.val 0 2 (by decide) x‖ ≤ (7 * K) * ε * t
      simpa only [hL02, sub_self, norm_zero] using hmodnonneg
    · change ‖L.val 1 0 (by decide) x - I.val 1 0 (by decide) x‖ ≤ (7 * K) * ε * t
      simpa only [hL10, sub_self, norm_zero] using hmodnonneg
    · exact (hab rfl).elim
    · exact hmod12 x
    · change ‖L.val 2 0 (by decide) x - I.val 2 0 (by decide) x‖ ≤ (7 * K) * ε * t
      simpa only [hL20, sub_self, norm_zero] using hmodnonneg
    · exact hmod21 x
    · exact (hab rfl).elim
  have hLclose (a b : Fin 3) (hab : a ≠ b) (x : E) :
      dist (L.val a b hab x) (A.val a b hab x) ≤ (7 * K + 1) * ε * t := by
    calc
      _ ≤ dist (L.val a b hab x) (I.val a b hab x) +
          dist (I.val a b hab x) (A.val a b hab x) := dist_triangle _ _ _
      _ ≤ (7 * K) * ε * t + ε * t := by
        apply add_le_add
        · simpa only [dist_eq_norm] using hmodall a b hab x
        · simpa only [dist_eq_norm] using (hclose a b hab x).1
      _ = (7 * K + 1) * ε * t := by ring
  let s : ℝ := (1 - 1 / (2 * (P : ℝ))) * r * t
  let R : ℝ := (1 - 3 / (4 * (P : ℝ))) * r * t
  let q : ℝ := r * t / (4 * (P : ℝ))
  obtain ⟨hTpos, hTR, hRs, hsrt, hqpos, hRT, hsR, hmodmargin, hdefmargin⟩ :=
    cocycle_radius_margins (P : ℝ) r t (7 * K) ε hP' hr ht hCone hε
      (hsmall.trans_le hδradius)
  have hRpos : 0 < R := hTpos.trans hTR
  have hqR : q < R := by
    change r * t / (4 * (P : ℝ)) < (1 - 3 / (4 * (P : ℝ))) * r * t
    linarith only [hTpos, hRT]
  have hRrt : R < r * t := hRs.trans hsrt
  obtain ⟨halgsupport, halgpreserve, halgpath⟩ :=
    equiv_postcomp_local_modification_properties
      (I.val 1 0 (by decide)) (I.val 2 0 (by decide)) (I.val 2 1 (by decide)) F.toEquiv
      (ball 0 (r * t)) (ball 0 s) hoff
      (by
        intro z hz hfix
        apply hfixed z hz
        simpa only [hI01, hI12] using hfix)
      (by
        intro z hz
        have hzclosure := subset_closure hz
        change F z = I.val 2 0 (by decide)
          ((I.val 1 0 (by decide)).symm ((I.val 2 1 (by decide)).symm z))
        rw [← hI01, ← hI12]
        exact hagree z hzclosure)
  have hone : ∀ x : E, x ∈ ball 0 R →
      L.val 1 0 (by decide) x ∈ ball 0 R →
      L.val 2 1 (by decide) (L.val 1 0 (by decide) x) ∈ ball 0 R →
      L.val 2 0 (by decide) x = L.val 2 1 (by decide) (L.val 1 0 (by decide) x) := by
    intro x hx _ hz
    have hxsmall : x ∈ ball 0 s := ball_subset_ball hRs.le hx
    have hnew : L.val 2 1 (by decide) (I.val 1 0 (by decide) x) ∈ ball 0 R := by
      simpa only [hL10] using hz
    have hnewnorm : ‖L.val 2 1 (by decide) (I.val 1 0 (by decide) x)‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hnew
    have hnear :
        ‖I.val 2 1 (by decide) (I.val 1 0 (by decide) x) -
          L.val 2 1 (by decide) (I.val 1 0 (by decide) x)‖ ≤ (7 * K) * ε * t := by
      rw [norm_sub_rev]
      exact hmod21 (I.val 1 0 (by decide) x)
    have holdnorm : ‖I.val 2 1 (by decide) (I.val 1 0 (by decide) x)‖ < s :=
      norm_lt_of_norm_sub_le_of_radius_margin
        (I.val 2 1 (by decide) (I.val 1 0 (by decide) x))
        (L.val 2 1 (by decide) (I.val 1 0 (by decide) x))
        ((7 * K) * ε * t) q R s hnear hnewnorm hmodmargin hsR
    have hold : I.val 2 1 (by decide) (I.val 1 0 (by decide) x) ∈ ball 0 s := by
      simpa only [mem_ball, dist_zero_right] using holdnorm
    rw [hL20, hL10, hL21]
    exact (halgpath x hxsmall hold).symm
  have happroxL : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (x : E), x ∈ ball 0 R →
      ‖L.val c b hbc.symm (L.val b a hab.symm x) - L.val c a hac.symm x‖ < q := by
    intro a b c hab hbc hac x hx
    have hreference : dist (A.val c b hbc.symm (A.val b a hab.symm x))
        (A.val c a hac.symm x) ≤ ε * t := by
      simpa only [dist_eq_norm] using
        happrox a b c hab hbc hac x (ball_subset_ball hRrt.le hx)
    have hdefect := dist_comp_defect_le_of_close_isometries
      (L.val b a hab.symm : E → E) (L.val c b hbc.symm : E → E)
      (L.val c a hac.symm : E → E)
      (A.val b a hab.symm) (A.val c b hbc.symm) (A.val c a hac.symm)
      ((7 * K + 1) * ε * t) (ε * t)
      (hLclose b a hab.symm) (hLclose c b hbc.symm) (hLclose c a hac.symm) x hreference
    have hstrict : dist (L.val c b hbc.symm (L.val b a hab.symm x))
        (L.val c a hac.symm x) < q := by
      calc
        _ ≤ 3 * ((7 * K + 1) * ε * t) + ε * t := hdefect
        _ = (4 + 3 * (7 * K)) * ε * t := by ring
        _ < q := hdefmargin
    simpa only [dist_eq_norm] using hstrict
  have hcomplete := indexed_cocycle_sub_of_approximate_of_one_path n L
    ⟨R, hRpos⟩ q hqpos hqR happroxL hone
  have hradius : (⟨R - q, sub_pos.mpr hqR⟩ : {a : ℝ // 0 < a}) =
      ⟨(1 - 1 / (P : ℝ)) * r * t, hTpos⟩ := Subtype.ext hRT
  rw [hradius] at hcomplete
  refine ⟨L, hLsmooth, hL10, hL20, ?_, ?_, hcomplete, ?_⟩
  · intro y hy
    rw [hL21]
    exact halgsupport y hy
  · intro x _ hx
    rw [hL21]
    exact halgpreserve x hx
  · intro x
    simpa only [hL21, hL12, hI12] using hJbounds x

end ReifenbergCheegerColding
