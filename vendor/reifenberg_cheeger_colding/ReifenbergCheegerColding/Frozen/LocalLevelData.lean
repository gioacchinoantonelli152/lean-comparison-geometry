module

public import ReifenbergCheegerColding.Frozen.GHChartPair
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

namespace ReifenbergCheegerColding

/-- **Level data (hypothesis predicate).** The joint output of the sealed local chart-edge
producer A1 (`exists_local_chart_edge_family`) and the sealed smooth cocycle modification
(Theorem 7.5, `exists_smooth_global_cocycle_modification`) at scale `t := h`, packaged as a
predicate on supplied data; it asserts nothing about any construction.

`κ` is a single nonnegative constant dominating both the A1 tie constant `C` and the 7.5
closeness constant `C_g * C` (the consumer takes `κ := max C (C_g * C)`; the clauses are
monotone in `κ`). The predicate keeps: the net in `closedBall z₀ s` (finite, `h`-dense there),
the graph `a ≠ b ∧ dist < 30 h`, the proper colouring, the ten chart clauses at radius `200 h`,
the reciprocal initial isometries `A` with their tie on `B_{45h}`, the reciprocal smooth
family `F` with its `C⁰/C¹/C²` closeness to `A`, and the 7.5 path law on `B_{8h}`.
It omits (as unused by the glued set and by A4) the `h`-separation of the net, the
`200 h` colour separation, neighbour-injectivity and the hypotheses `hB, hC` of 7.5. -/
def IsLocalLevelData (n : ℕ) {Z : Type*} [MetricSpace Z] (z₀ : Z) (κ ε s h : ℝ) (hh : 0 < h)
    {N : ℕ} (T : Set Z) (G : SimpleGraph T) (c : T → Fin N)
    (β : (j : T) → Metric.ball (j : Z) (200 * h) →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
    (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
      Metric.ball (j : Z) (200 * h))
    (A : {A : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (F : {F : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm}) : Prop :=
  T ⊆ Metric.closedBall z₀ s ∧ T.Finite ∧
  (∀ x ∈ Metric.closedBall z₀ s, ∃ y ∈ T, dist x y < h) ∧
  (∀ a b : T, G.Adj a b ↔ a ≠ b ∧ dist (a : Z) (b : Z) < 30 * h) ∧
  (∀ a b : T, G.Adj a b → c a ≠ c b) ∧
  (∀ j : T, IsGHChartPair n (j : Z) ε (200 * h) (mul_pos (by norm_num) hh)
    (β j) (α j)) ∧
  (∀ (a b : T) (hab : G.Adj a b)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h)),
    ∃ y : Metric.ball (a : Z) (200 * h),
      (y : Z) = (α b (Set.inclusion
        (Metric.ball_subset_ball (by linarith only [hh])) x) : Z) ∧
      dist (A.val a b hab (x : EuclideanSpace ℝ (Fin n)))
        (β a y : EuclideanSpace ℝ (Fin n)) ≤ κ * ε * h) ∧
  (∀ (a b : T) (hab : G.Adj a b),
    ContDiff ℝ ∞ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
  (∀ (a b : T) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
    ‖F.val a b hab x - A.val a b hab x‖ ≤ κ * ε * h ∧
    ‖fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
      fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖
        ≤ κ * ε ∧
    ‖fderiv ℝ (fderiv ℝ
        (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
      fderiv ℝ (fderiv ℝ
        (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖
        ≤ κ * ε / h) ∧
  (∀ (j₁ j₂ j₃ : T) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
    ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 (8 * h) →
      F.val j₂ j₁ h₂₁ x ∈ Metric.ball 0 (8 * h) →
      F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x) ∈ Metric.ball 0 (8 * h) →
      ∃ h₃₁ : G.Adj j₃ j₁,
        F.val j₃ j₁ h₃₁ x = F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x))

end ReifenbergCheegerColding
