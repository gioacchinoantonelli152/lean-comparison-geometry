module

public import ReifenbergCheegerColding.Frozen.GHChartPair
public import ReifenbergCheegerColding.Frozen.GlueChartGauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

namespace ReifenbergCheegerColding

/-- **Old-level atlas (hypothesis predicate).**
The facts about the OLD level (scale `H`, accuracy `ε`) that the interscale step consumes,
stated with the chart-domain scale `hd` (charts `p j : B_{8 hd}(0) → W`), the chart-pair
radius `Ra` with pair accuracy `εp` (absolute accuracy `εp * Ra`), and a localisation range
`Rl`, all independent of `H`.  It is satisfied (i) by a level (`IsLocalLevelData` and
`IsGluedLevel` at scale `h`) with `H = hd = h`, `Ra = 200 h`, `Rl = 6`, `εp = ε`
(bridge lemma `isOldLevelAtlas_of_isGluedLevel`), and (ii) by a single-chart level 0:
`T = {z₀}`, `G = ⊥` (so `A`, `F` and the tie/closeness clauses are vacuous), `W` the Euclidean
ball `B_{8 hd}(0)` with `Ra = 8 hd`, `p = id`, `f = α`, `ρ = dist`.

Clauses: (1) `IsGHChartPair` at every chart centre; (2) the (5.21) tie of the initial
isometries `A` on `B_{45 H}` (with the same `u'` device as `IsGluedLevel` (5), no
`Set.inclusion`); (3) smoothness of `F`; (4) `C⁰/C¹/C²` closeness of `F` to `A`;
(5) `p j` injective; (6) the chart equivalence relation; (7) chart independence of `f`
(Lemma 5.16); (8) chart localisation (Lemma 5.17) for `r < Rl`; (9) chart-change gauge
factor `1 + κ ε`; (10) `ρ` equals the gauge when `g ≤ 2H`; (11) `|ρ - dist (f ·) (f ·)| ≤
C₂ ε H`; (12) Lemma 5.21 over `closedBall z₀ s`.  It asserts nothing about any construction;
all clauses are consequences of `IsLocalLevelData ∧ IsGluedLevel` (resp. of a single flat
chart pair) with constants enlarged to `C₂`. -/
def IsOldLevelAtlas (n : ℕ) {Z : Type*} [MetricSpace Z] (z₀ : Z)
    (κ C₂ ε εp s H hd Ra Rl : ℝ) (hRa : 0 < Ra)
    (T : Set Z) (G : SimpleGraph T)
    (β : (j : T) → Metric.ball (j : Z) Ra →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra)
    (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra →
      Metric.ball (j : Z) Ra)
    (A : {A : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (F : {F : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    {W : Type*}
    (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W)
    (f : W → Z) (ρ : W → W → ℝ) : Prop :=
  (∀ j : T, IsGHChartPair n (j : Z) εp Ra hRa (β j) (α j)) ∧
  (∀ (a b : T) (hab : G.Adj a b)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * H))
    (x' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra),
    (x' : EuclideanSpace ℝ (Fin n)) = (x : EuclideanSpace ℝ (Fin n)) →
    ∃ y : Metric.ball (a : Z) Ra,
      (y : Z) = (α b x' : Z) ∧
      dist (A.val a b hab (x : EuclideanSpace ℝ (Fin n)))
        (β a y : EuclideanSpace ℝ (Fin n)) ≤ κ * ε * H) ∧
  (∀ (a b : T) (hab : G.Adj a b),
    ContDiff ℝ ∞ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
  (∀ (a b : T) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
    ‖F.val a b hab x - A.val a b hab x‖ ≤ κ * ε * H ∧
    ‖fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
      fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖
        ≤ κ * ε ∧
    ‖fderiv ℝ (fderiv ℝ
        (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
      fderiv ℝ (fderiv ℝ
        (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖
        ≤ κ * ε / H) ∧
  (∀ j : T, Function.Injective (p j)) ∧
  (∀ (j k : T) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)),
    p j u = p k v ↔ (j = k ∧ u = v) ∨
      ∃ hkj : G.Adj k j,
        F.val k j hkj (u : EuclideanSpace ℝ (Fin n)) = (v : EuclideanSpace ℝ (Fin n))) ∧
  (∀ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd))
    (u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra),
    (u' : EuclideanSpace ℝ (Fin n)) = (u : EuclideanSpace ℝ (Fin n)) →
      dist (f (p j u)) (α j u' : Z) ≤ C₂ * ε * H) ∧
  (∀ (j : T) (w : W) (r : ℝ), r < Rl → dist (f w) (j : Z) < r * H →
    ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd),
      p j u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (r + C₂ * ε) * H) ∧
  (∀ (j k : T) (u₁ u₂ v₁ v₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)),
    p j u₁ = p k v₁ → p j u₂ = p k v₂ →
      ‖(v₁ : EuclideanSpace ℝ (Fin n)) - (v₂ : EuclideanSpace ℝ (Fin n))‖ ≤
        (1 + κ * ε) * ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖) ∧
  (∀ w₁ w₂ : W,
    glueChartGauge n T hd p w₁ w₂ ≤ ENNReal.ofReal (2 * H) →
      ρ w₁ w₂ = (glueChartGauge n T hd p w₁ w₂).toReal) ∧
  (∀ w₁ w₂ : W, |ρ w₁ w₂ - dist (f w₁) (f w₂)| ≤ C₂ * ε * H) ∧
  (∀ w₁ w₂ : W, f w₁ ∈ Metric.closedBall z₀ s →
    (ρ w₁ w₂ ≤ H ∨ glueChartGauge n T hd p w₁ w₂ ≤ ENNReal.ofReal H) →
      glueChartGauge n T hd p w₁ w₂ = ENNReal.ofReal (ρ w₁ w₂))

end ReifenbergCheegerColding
