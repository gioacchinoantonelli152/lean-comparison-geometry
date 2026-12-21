module

public import ReifenbergCheegerColding.Limit.Geometric
import Mathlib.Tactic.Linarith

public section
open Filter
open scoped Topology
namespace ReifenbergCheegerColding

/-- Multiplicative bounds at each scale and summable dyadic increments yield
uniform envelopes for the limiting scalar distance. -/
theorem exists_limit_with_dyadic_envelopes
    (s : ℕ → ℝ) (q D : ℝ) (hq : 0 < q)
    (hmul : ∀ k, q⁻¹ * s k ≤ s (k + 1) ∧ s (k + 1) ≤ q * s k)
    (hadd : ∀ k, |s (k + 1) - s k| ≤ D * (1 / 2 : ℝ) ^ k) :
    ∃ L : ℝ, Tendsto s atTop (𝓝 L) ∧
      ∀ k, (q⁻¹) ^ k * s 0 - 2 * D * (1 / 2 : ℝ) ^ k ≤ L ∧
        L ≤ q ^ k * s 0 + 2 * D * (1 / 2 : ℝ) ^ k := by
  obtain ⟨F, ⟨hF, htail⟩, _⟩ := existsUnique_limit_of_dyadic_increment
    (fun k (_ : Unit) => s k) D (fun k _ => by simpa only [Real.dist_eq] using hadd k)
  have hbounds : ∀ k, (q⁻¹) ^ k * s 0 ≤ s k ∧ s k ≤ q ^ k * s 0 := by
    intro k
    induction k with
    | zero => simp only [pow_zero, one_mul, le_refl, and_self]
    | succ k ih =>
      constructor
      · calc
          (q⁻¹) ^ (k + 1) * s 0 = q⁻¹ * ((q⁻¹) ^ k * s 0) := by rw [pow_succ]; ring
          _ ≤ q⁻¹ * s k := mul_le_mul_of_nonneg_left ih.1 (inv_nonneg.mpr hq.le)
          _ ≤ s (k + 1) := (hmul k).1
      · calc
          s (k + 1) ≤ q * s k := (hmul k).2
          _ ≤ q * (q ^ k * s 0) := mul_le_mul_of_nonneg_left ih.2 hq.le
          _ = q ^ (k + 1) * s 0 := by rw [pow_succ]; ring
  refine ⟨F (), hF (), ?_⟩
  intro k
  have ht := htail k ()
  rw [Real.dist_eq, abs_le] at ht
  have hb := hbounds k
  constructor <;> linarith only [ht.1, ht.2, hb.1, hb.2]

/-- A separate initial comparison is retained in the limit envelopes.
This is the form required when the scale recurrence starts at index one. -/
theorem exists_limit_with_dyadic_envelopes_from_one
    (s : ℕ → ℝ) (q A c₁ c₂ : ℝ) (hq : 0 < q)
    (hinitial : c₁ * s 0 ≤ s 1 ∧ s 1 ≤ c₂ * s 0)
    (hmul : ∀ k, 1 ≤ k → q⁻¹ * s k ≤ s (k + 1) ∧ s (k + 1) ≤ q * s k)
    (hadd : ∀ k, 1 ≤ k → |s (k + 1) - s k| ≤ A * (1 / 2 : ℝ) ^ k) :
    ∃ L : ℝ, Tendsto s atTop (𝓝 L) ∧
      ∀ k, (q⁻¹) ^ k * (c₁ * s 0) - A * (1 / 2 : ℝ) ^ k ≤ L ∧
        L ≤ q ^ k * (c₂ * s 0) + A * (1 / 2 : ℝ) ^ k := by
  have hshift : ∀ k, |s ((k + 1) + 1) - s (k + 1)| ≤
      (A / 2) * (1 / 2 : ℝ) ^ k := by
    intro k
    calc
      _ ≤ A * (1 / 2 : ℝ) ^ (k + 1) := hadd (k + 1) (Nat.le_add_left 1 k)
      _ = (A / 2) * (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring
  obtain ⟨L, hL, hb⟩ := exists_limit_with_dyadic_envelopes (fun k => s (k + 1))
    q (A / 2) hq (fun k => hmul (k + 1) (Nat.le_add_left 1 k)) hshift
  refine ⟨L, (tendsto_add_atTop_iff_nat 1).mp hL, ?_⟩
  intro k
  have hbk := hb k
  have hlo := mul_le_mul_of_nonneg_left hinitial.1 (pow_nonneg (inv_nonneg.mpr hq.le) k)
  have hhi := mul_le_mul_of_nonneg_left hinitial.2 (pow_nonneg hq.le k)
  have htwo : 2 * (A / 2) = A := by ring
  simp only [zero_add, htwo] at hbk
  constructor <;> linarith only [hlo, hhi, hbk.1, hbk.2]

end ReifenbergCheegerColding
