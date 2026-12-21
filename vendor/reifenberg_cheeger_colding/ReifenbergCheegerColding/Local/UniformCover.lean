/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Metric.GHSingleton
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-! Dimension-uniform finite covers obtained from one fixed Euclidean net. -/

public section
open Set Metric
open scoped ENNReal

universe u

namespace ReifenbergCheegerColding

/-- One finite Euclidean unit-ball net bounds the number of half-radius covering
centers, uniformly over all sufficiently flat metric balls and their subsets.
The chosen centers belong to the subset being covered. -/
theorem exists_uniform_finite_half_cover_of_ghEDist_le (n : ℕ) :
    ∃ N : ℕ, ∀ (Z : Type u) [MetricSpace Z] (z : Z) (r ε : ℝ),
      0 < r → 0 < ε → ε ≤ 1 / 16 →
      ghEDist (Metric.ball z r)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
          ≤ ENNReal.ofReal (ε * r) →
      ∀ S : Set Z, S ⊆ Metric.ball z r →
        ∃ T : Set Z, T ⊆ S ∧ T.Finite ∧ T.ncard ≤ N ∧
          ∀ x ∈ S, ∃ y ∈ T, dist x y < r / 2 := by
  classical
  obtain ⟨V, _, hVfin, hVcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨V.ncard, ?_⟩
  intro Z _ z r ε hr hε hεsmall hgh S hS
  obtain ⟨f, hf, _⟩ := exists_approximation_of_positive_budget hε hr hgh
  let a : S → EuclideanSpace ℝ (Fin n) := fun x => (f ⟨x, hS x.property⟩ : _)
  let g : S → EuclideanSpace ℝ (Fin n) := fun x => r⁻¹ • a x
  have hunit (x : S) : g x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    have hax : ‖a x‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using (f ⟨x, hS x.property⟩).property
    have hgx : ‖g x‖ < 1 := by
      dsimp [g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div]
      exact (div_lt_one hr).mpr hax
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hgx.le)
  have hdist (x y : S) : dist (g x) (g y) = dist (a x) (a y) / r := by
    dsimp [g]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div]
  let W : Set (EuclideanSpace ℝ (Fin n)) :=
    {v | v ∈ V ∧ ∃ x : S, dist (g x) v < 1 / 8}
  have hWV : W ⊆ V := fun _ hv => hv.1
  have hWfin : W.Finite := hVfin.subset hWV
  let : Fintype W := hWfin.fintype
  have hpre : ∀ v : W, ∃ x : S, dist (g x) (v : EuclideanSpace ℝ (Fin n)) < 1 / 8 :=
    fun v => v.property.2
  choose p hp using hpre
  let T : Set Z := Set.range (fun v : W => ((p v : S) : Z))
  have hcard : T.ncard ≤ W.ncard := by
    change (Set.range (fun v : W => ((p v : S) : Z))).ncard ≤ W.ncard
    calc
      (Set.range (fun v : W => ((p v : S) : Z))).ncard =
          ((fun v : W => ((p v : S) : Z)) '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set W).ncard := Set.ncard_image_le Set.finite_univ
      _ = W.ncard := Set.ncard_coe W
  refine ⟨T, ?_, Set.finite_range _, hcard.trans (Set.ncard_le_ncard hWV hVfin), ?_⟩
  · rintro y ⟨v, rfl⟩
    exact (p v).property
  · intro x hx
    let sx : S := ⟨x, hx⟩
    obtain ⟨v, hv, hxv⟩ : ∃ v ∈ V, dist (g sx) v < 1 / 8 := by
      simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using hVcover (hunit sx)
    let v' : W := ⟨v, hv, sx, hxv⟩
    refine ⟨p v', ⟨v', rfl⟩, ?_⟩
    have hyv : dist (g (p v')) v < 1 / 8 := hp v'
    have hnearG : dist (g sx) (g (p v')) < 1 / 4 := by
      have ht := dist_triangle (g sx) v (g (p v'))
      rw [dist_comm v (g (p v'))] at ht
      linarith only [ht, hxv, hyv]
    have hnear : dist (a sx) (a (p v')) < r / 4 := by
      rw [hdist] at hnearG
      have hh := (div_lt_iff₀ hr).mp hnearG
      linarith only [hh]
    have hd := (abs_lt.mp (hf ⟨sx, hS sx.property⟩
      ⟨p v', hS (p v').property⟩)).1
    change -(4 * ε * r) < dist (a sx) (a (p v')) - dist x (p v' : Z) at hd
    have hbudget : 4 * ε * r ≤ r / 4 := by
      have hh := mul_le_mul_of_nonneg_right hεsmall hr.le
      linarith only [hh]
    change dist x (p v' : Z) < r / 2
    linarith only [hd, hnear, hbudget]

end ReifenbergCheegerColding
