/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Metric.GHSingleton
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-! Finite covers whose centers remain in a fixed protected region. -/

public section
open Set Metric
open scoped ENNReal

namespace ReifenbergCheegerColding

/-- A small GH error gives a finite half-radius cover of any subset of the
comparison ball, with all covering centers in that same subset. -/
theorem exists_finite_half_cover_of_ghEDist_le
    (n : ℕ) {Z : Type*} [MetricSpace Z]
    {z : Z} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 16)
    (hgh : ghEDist (Metric.ball z r)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
        ≤ ENNReal.ofReal (ε * r))
    (S : Set Z) (hS : S ⊆ Metric.ball z r) :
    ∃ T : Set Z, T ⊆ S ∧ T.Finite ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y < r / 2 := by
  classical
  obtain ⟨f, hf, _⟩ := exists_approximation_of_positive_budget hε hr hgh
  let g : S → EuclideanSpace ℝ (Fin n) := fun x => (f ⟨x, hS x.property⟩ : _)
  have hrange : Set.range g ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    rintro y ⟨x, rfl⟩
    exact (Metric.mem_ball.mp (f ⟨x, hS x.property⟩).property).le
  have htb : TotallyBounded (Set.range g) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).totallyBounded.subset hrange
  obtain ⟨V, hVA, hVfin, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded htb (r / 4) (by positivity)
  let : Fintype V := hVfin.fintype
  have hpre : ∀ v : V, ∃ x : S, g x = (v : EuclideanSpace ℝ (Fin n)) :=
    fun v => hVA v.property
  choose p hp using hpre
  let T : Set Z := Set.range (fun v : V => ((p v : S) : Z))
  refine ⟨T, ?_, Set.finite_range _, ?_⟩
  · rintro y ⟨v, rfl⟩
    exact (p v).property
  · intro x hx
    let sx : S := ⟨x, hx⟩
    obtain ⟨v, hv, hxv⟩ : ∃ v ∈ V, dist (g sx) v < r / 4 := by
      simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using
        hcover (Set.mem_range_self sx)
    let v' : V := ⟨v, hv⟩
    refine ⟨p v', ⟨v', rfl⟩, ?_⟩
    have hnear : dist (g sx) (g (p v')) < r / 4 := by
      rw [hp v']
      exact hxv
    have hd := (abs_lt.mp (hf ⟨sx, hS sx.property⟩
      ⟨p v', hS (p v').property⟩)).1
    change -(4 * ε * r) < dist (g sx) (g (p v')) - dist x (p v' : Z) at hd
    have hbudget : 4 * ε * r ≤ r / 4 := by
      have hh := mul_le_mul_of_nonneg_right hεsmall hr.le
      linarith only [hh]
    change dist x (p v' : Z) < r / 2
    linarith only [hd, hnear, hbudget]

/-- Root flatness at centers in the open unit ball makes each strictly smaller
closed ball totally bounded. The refinement keeps every center in that closed
ball, so it never needs flatness at a center outside the root hypothesis. -/
theorem totallyBounded_closedBall_of_local_flatness
    (n : ℕ) {Z : Type*} [MetricSpace Z] (z₀ : Z)
    {ε R : ℝ} (hε : 0 < ε) (hεsmall : ε ≤ 1 / 16)
    (hR₀ : 0 ≤ R) (hR₁ : R < 1)
    (hflat : ∀ z ∈ Metric.ball z₀ 1, ∀ r : ℝ, 0 < r → r < 1 →
      ghEDist (Metric.ball z r)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
          ≤ ENNReal.ofReal (ε * r)) :
    TotallyBounded (Metric.closedBall z₀ R) := by
  classical
  let t : ℝ := (1 + R) / 2
  have ht₀ : 0 < t := by dsimp [t]; linarith only [hR₀]
  have ht₁ : t < 1 := by dsimp [t]; linarith only [hR₁]
  have hRt : R < t := by dsimp [t]; linarith only [hR₁]
  have hcovers : ∀ k : ℕ, ∃ T : Set Z,
      T ⊆ Metric.closedBall z₀ R ∧ T.Finite ∧
      ∀ x ∈ Metric.closedBall z₀ R,
        ∃ y ∈ T, dist x y < t * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨{z₀}, ?_, Set.finite_singleton z₀, ?_⟩
      · intro y hy
        have hy₀ : y = z₀ := Set.mem_singleton_iff.mp hy
        rw [hy₀]
        exact Metric.mem_closedBall_self hR₀
      · intro x hx
        refine ⟨z₀, Set.mem_singleton z₀, ?_⟩
        simpa only [pow_zero, mul_one] using (Metric.mem_closedBall.mp hx).trans_lt hRt
    | succ k ih =>
      obtain ⟨T, hTS, hTfin, hTcover⟩ := ih
      let : Fintype T := hTfin.fintype
      have hkr₀ : 0 < t * (1 / 2 : ℝ) ^ k :=
        mul_pos ht₀ (pow_pos (by norm_num) k)
      have hkr₁ : t * (1 / 2 : ℝ) ^ k < 1 := by
        have hk : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hle := mul_le_mul_of_nonneg_left hk ht₀.le
        have hle' : t * (1 / 2 : ℝ) ^ k ≤ t := by simpa only [mul_one] using hle
        exact hle'.trans_lt ht₁
      have hstep : ∀ c : T, ∃ U : Set Z,
          U ⊆ Metric.closedBall z₀ R ∩ Metric.ball (c : Z) (t * (1 / 2 : ℝ) ^ k) ∧
          U.Finite ∧
          ∀ x ∈ Metric.closedBall z₀ R ∩ Metric.ball (c : Z) (t * (1 / 2 : ℝ) ^ k),
            ∃ y ∈ U, dist x y < (t * (1 / 2 : ℝ) ^ k) / 2 := by
        intro c
        have hc : (c : Z) ∈ Metric.ball z₀ 1 :=
          (Metric.mem_closedBall.mp (hTS c.property)).trans_lt hR₁
        exact exists_finite_half_cover_of_ghEDist_le n hkr₀ hε hεsmall
          (hflat c hc _ hkr₀ hkr₁)
          (Metric.closedBall z₀ R ∩ Metric.ball (c : Z) (t * (1 / 2 : ℝ) ^ k))
          Set.inter_subset_right
      choose U hUS hUfin hUcover using hstep
      refine ⟨⋃ c : T, U c, ?_, Set.finite_iUnion hUfin, ?_⟩
      · intro y hy
        obtain ⟨c, hcy⟩ := Set.mem_iUnion.mp hy
        exact (hUS c hcy).1
      · intro x hx
        obtain ⟨c, hc, hxc⟩ := hTcover x hx
        let c' : T := ⟨c, hc⟩
        obtain ⟨y, hy, hxy⟩ := hUcover c' x ⟨hx, hxc⟩
        refine ⟨y, Set.mem_iUnion.mpr ⟨c', hy⟩, ?_⟩
        have hscale : t * (1 / 2 : ℝ) ^ (k + 1) = (t * (1 / 2 : ℝ) ^ k) / 2 := by
          rw [pow_succ]
          ring
        simpa only [hscale] using hxy
  apply Metric.totallyBounded_iff.2
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ ht₀)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hsmall : t * (1 / 2 : ℝ) ^ k < δ := by
    have hlt := (lt_div_iff₀ ht₀).mp hk
    simpa only [mul_comm] using hlt
  obtain ⟨T, _, hTfin, hTcover⟩ := hcovers k
  refine ⟨T, hTfin, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hTcover x hx
  exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, hxy.trans hsmall⟩⟩

end ReifenbergCheegerColding
