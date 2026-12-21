/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Local.UniformCover
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

/-! Iterated finite internal covers under the exact root-local flatness condition. -/

public section
open Set Metric
open scoped ENNReal

universe u

namespace ReifenbergCheegerColding

/-- A dimension-uniform cardinal bound for repeated half-radius refinement.
All centers remain in the fixed subset `S`, so the local flatness hypothesis
is used only at centers in the original open unit ball. No completeness or
ambient properness is required. -/
theorem exists_uniform_iterated_cover_of_local_flatness (n : ℕ) :
    ∃ N : ℕ, ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ),
      0 < ε → ε ≤ 1 / 16 →
      (∀ z ∈ Metric.ball z₀ 1, ∀ r : ℝ, 0 < r → r < 1 →
        ghEDist (Metric.ball z r)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
            ≤ ENNReal.ofReal (ε * r)) →
      ∀ S : Set Z, S ⊆ Metric.ball z₀ 1 →
      ∀ z ∈ Metric.ball z₀ 1, ∀ r : ℝ, 0 < r → r < 1 →
      S ⊆ Metric.ball z r → ∀ k : ℕ,
        ∃ T : Set Z, T ⊆ S ∧ T.Finite ∧ T.ncard ≤ N ^ (k + 1) ∧
          ∀ x ∈ S, ∃ y ∈ T, dist x y < r * (1 / 2 : ℝ) ^ (k + 1) := by
  classical
  obtain ⟨N, hN⟩ := exists_uniform_finite_half_cover_of_ghEDist_le.{u} n
  refine ⟨N, ?_⟩
  intro Z _ z₀ ε hε hεsmall hflat S hS z hz r hr₀ hr₁ hSr k
  induction k with
  | zero =>
    obtain ⟨T, hTS, hTfin, hTcard, hTcover⟩ :=
      hN Z z r ε hr₀ hε hεsmall (hflat z hz r hr₀ hr₁) S hSr
    refine ⟨T, hTS, hTfin, ?_, ?_⟩
    · simpa only [Nat.zero_add, pow_one] using hTcard
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hTcover x hx
      refine ⟨y, hy, ?_⟩
      simpa only [Nat.zero_add, pow_one, div_eq_mul_inv, one_mul] using hxy
  | succ k ih =>
    obtain ⟨T, hTS, hTfin, hTcard, hTcover⟩ := ih
    let : Fintype T := hTfin.fintype
    have hkr₀ : 0 < r * (1 / 2 : ℝ) ^ (k + 1) :=
      mul_pos hr₀ (pow_pos (by norm_num) (k + 1))
    have hkr₁ : r * (1 / 2 : ℝ) ^ (k + 1) < 1 := by
      have hk : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hle := mul_le_mul_of_nonneg_left hk hr₀.le
      have hle' : r * (1 / 2 : ℝ) ^ (k + 1) ≤ r := by
        simpa only [mul_one] using hle
      exact hle'.trans_lt hr₁
    have hstep : ∀ c : T, ∃ U : Set Z,
        U ⊆ S ∩ Metric.ball (c : Z) (r * (1 / 2 : ℝ) ^ (k + 1)) ∧
        U.Finite ∧ U.ncard ≤ N ∧
        ∀ x ∈ S ∩ Metric.ball (c : Z) (r * (1 / 2 : ℝ) ^ (k + 1)),
          ∃ y ∈ U, dist x y < (r * (1 / 2 : ℝ) ^ (k + 1)) / 2 := by
      intro c
      have hc : (c : Z) ∈ Metric.ball z₀ 1 := hS (hTS c.property)
      exact hN Z c (r * (1 / 2 : ℝ) ^ (k + 1)) ε hkr₀ hε hεsmall
        (hflat c hc _ hkr₀ hkr₁)
        (S ∩ Metric.ball (c : Z) (r * (1 / 2 : ℝ) ^ (k + 1)))
        Set.inter_subset_right
    choose U hUS hUfin hUcard hUcover using hstep
    refine ⟨⋃ c : T, U c, ?_, Set.finite_iUnion hUfin, ?_, ?_⟩
    · intro y hy
      obtain ⟨c, hcy⟩ := Set.mem_iUnion.mp hy
      exact (hUS c hcy).1
    · calc
        (⋃ c : T, U c).ncard ≤ ∑ c : T, (U c).ncard :=
          Set.ncard_iUnion_le_of_fintype U
        _ ≤ ∑ _c : T, N := Finset.sum_le_sum (fun c _ => hUcard c)
        _ = T.ncard * N := by simp [Set.fintypeCard_eq_ncard]
        _ ≤ N ^ (k + 1) * N := Nat.mul_le_mul_right N hTcard
        _ = N ^ (k.succ + 1) := (pow_succ N (k + 1)).symm
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := hTcover x hx
      let c' : T := ⟨c, hc⟩
      obtain ⟨y, hy, hxy⟩ := hUcover c' x ⟨hx, hxc⟩
      refine ⟨y, Set.mem_iUnion.mpr ⟨c', hy⟩, ?_⟩
      have hscale : r * (1 / 2 : ℝ) ^ (k.succ + 1) =
          (r * (1 / 2 : ℝ) ^ (k + 1)) / 2 := by
        rw [pow_succ]
        ring
      simpa only [hscale] using hxy

end ReifenbergCheegerColding
