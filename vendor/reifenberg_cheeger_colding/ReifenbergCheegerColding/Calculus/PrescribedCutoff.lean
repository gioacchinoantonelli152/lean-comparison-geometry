module

public import ReifenbergCheegerColding.Calculus.QuantitativeCutoff
import Mathlib.Tactic.Linarith

public section
open Set Metric
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- A positive separation from the complement places the closed half-gap
neighborhood inside the prescribed set, including the empty-set case. -/
theorem cthickening_half_subset_of_separation
    {E : Type*} [PseudoMetricSpace E] {U V : Set E} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ x ∈ U, ∀ y ∉ V, η ≤ dist x y) :
    Metric.cthickening (η / 2) U ⊆ V := by
  intro y hy
  by_contra hyV
  have hyt : y ∈ Metric.thickening η U :=
    Metric.cthickening_subset_thickening' hη (by linarith only [hη]) U hy
  obtain ⟨x, hx, hdist⟩ := Metric.mem_thickening_iff.mp hyt
  have hlower := hsep x hx y hyV
  rw [dist_comm] at hdist
  exact (not_lt_of_ge hlower) hdist

/-- The cutoff constant depends only on dimension and gap, before either
set. Actual point-pair separation gives support inside the prescribed set. -/
theorem exists_cutoff_supported_in_separated_set (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ U V : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded U →
        (∀ x ∈ closure U, ∀ y ∉ V, η ≤ dist x y) →
        ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
          (∀ x ∈ closure U, χ x = 1) ∧ tsupport χ ⊆ V ∧
          HasCompactSupport χ ∧
          ∀ x, ‖fderiv ℝ χ x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C := by
  obtain ⟨C, hC, hcut⟩ := exists_cutoff_with_uniform_derivative_bounds n η hη
  refine ⟨C, hC, ?_⟩
  intro U V hU hsep
  obtain ⟨χ, hsmooth, hrange, hplateau, hsupport, hcompact, hderiv⟩ := hcut U hU
  exact ⟨χ, hsmooth, hrange, hplateau,
    hsupport.trans (cthickening_half_subset_of_separation hη hsep), hcompact, hderiv⟩

end ReifenbergCheegerColding
