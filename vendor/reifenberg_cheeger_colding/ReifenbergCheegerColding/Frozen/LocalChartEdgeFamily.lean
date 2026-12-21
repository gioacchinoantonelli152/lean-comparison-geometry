--
module

public import ReifenbergCheegerColding.Frozen.GHChartPair
public import ReifenbergCheegerColding.Local.ChartEdgeFamily
public import ReifenbergCheegerColding.Frozen.GHEDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

universe u

namespace ReifenbergCheegerColding

/-- Corrected local Gigli--Violo Lemma 5.11 producer (source Prop. 5.4,
Lemma 5.6, Def. 5.7, Remark 5.9, Lemma 5.10 and the hypotheses of Theorem 7.5,
PDF pp. 17--21 of the Gigli--Violo paper).

Constants `N, C, ε₁` depend only on `n` and are chosen before `Z, z₀, ε, s, h`.
Under the local flatness hypothesis of Theorem 1.2 (exactly, in the
original metric `d`), for every positive scale `h` with `200 h < 1` and every
`s ∈ [0,1)` there is, jointly: an `h`-separated, `h`-dense finite net `T` of
`closedBall z₀ s`; a colouring `c : T → Fin N` with `200 h`-separated colour
classes; the graph `G` on `T` with `G.Adj a b ↔ a ≠ b ∧ dist a b < 30 h`; common
charts `β, α` at radius `200 h` around every net point; reciprocal initial
isometries `A` on the edges of `G`, tied to the charts; and the hypotheses
`hproper, hnbr, hB, hC` of Theorem 7.5 at `t := h`, `β := C * ε`. -/
theorem exists_local_chart_edge_family (n : ℕ) :
    ∃ (N : ℕ) (C ε₁ : ℝ), 3 ≤ N ∧ 0 < C ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 800000 ∧
    ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ), 0 < ε → ε ≤ ε₁ →
      (∀ z ∈ Metric.ball z₀ 1, ∀ r : ℝ, 0 < r → r < 1 →
        ghEDist (Metric.ball z r)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤ ENNReal.ofReal (ε * r)) →
      ∀ (s h : ℝ) (hh : 0 < h), 0 ≤ s → s < 1 → 200 * h < 1 →
      ∃ (T : Set Z) (G : SimpleGraph T) (c : T → Fin N)
        (β : (j : T) → Metric.ball (j : Z) (200 * h) →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
        (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
          Metric.ball (j : Z) (200 * h))
        (A : {A : (a b : T) → G.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : T) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm}),
        T ⊆ Metric.closedBall z₀ s ∧ T.Finite ∧
        T.Pairwise (fun x y => h ≤ dist x y) ∧
        (∀ x ∈ Metric.closedBall z₀ s, ∃ y ∈ T, dist x y < h) ∧
        (∀ a b : T, G.Adj a b ↔ a ≠ b ∧ dist (a : Z) (b : Z) < 30 * h) ∧
        (∀ x y : T, x ≠ y → c x = c y → 200 * h ≤ dist (x : Z) (y : Z)) ∧
        (∀ a b : T, G.Adj a b → c a ≠ c b) ∧
        (∀ a : T, Set.InjOn c (G.neighborSet a)) ∧
        (∀ j : T, IsGHChartPair n (j : Z) ε (200 * h) (mul_pos (by norm_num) hh)
          (β j) (α j)) ∧
        (∀ (a b : T) (hab : G.Adj a b)
          (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h)),
          ∃ y : Metric.ball (a : Z) (200 * h),
            (y : Z) = (α b (Set.inclusion
              (Metric.ball_subset_ball (by linarith only [hh])) x) : Z) ∧
            dist (A.val a b hab (x : EuclideanSpace ℝ (Fin n)))
              (β a y : EuclideanSpace ℝ (Fin n)) ≤ C * ε * h) ∧
        (∀ (j₁ j₂ j₃ : T) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
          ((A.val j₃ j₂ h₃₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
            ((A.val j₂ j₁ h₂₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
              Metric.ball 0 (8 * h)) ∩ Metric.ball 0 (9 * h)).Nonempty → G.Adj j₃ j₁) ∧
        (∀ (j₁ j₂ j₃ : T) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂) (h₃₁ : G.Adj j₃ j₁)
          (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (10 * h) →
          ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ C * ε * h) :=
--
by exact ReifenbergCheegerColding.local_chart_edge_family_proof n
--
--
end ReifenbergCheegerColding
--
