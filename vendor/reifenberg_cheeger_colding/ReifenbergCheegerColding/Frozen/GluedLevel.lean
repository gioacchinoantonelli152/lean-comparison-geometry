module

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

/-- **Glued level (conclusion predicate).** The carrier-free glued set `W` of
Gigli--Violo §5.2.6 with its charts `p j : B_{8h}(0) → W`, the position map `f : W → Z`
(§5.3) and the pseudo-distance `ρ` (§5.4), for level data at scale `h` and error `ε`,
in the corrected carrier-free form: `W` carries no topology, manifold structure or
Riemannian metric.

Clauses: (1) `p j` injective; (2) the charts cover `W`; (3) `p j u = p k v` iff
`(j = k ∧ u = v)` or the edge `(k, j)` carries `u` to `v` (so `W` is the quotient of the
disjoint union of the balls `B_{8h}` by the path-law relation); (4) same-colour distinct
charts have disjoint images; (5) chart independence of `f` (Lemma 5.16) within `C₂ ε h`; (6) `f`
sends `p j (B_{8h})` into `B_{9h}(j)`; (7) Lemma 5.17 chart localization; (8) first inclusion
of Lemma 5.19 over the net region `closedBall z₀ s`; (9) local isometry (Lemma 5.18,
chart-norm form); (10) two chart representations of the same pair differ by a factor
`1 + κ ε`; (11) the definition (5.35) of `ρ` from the gauge `g`; (12) §5.6 c);
(13) Lemma 5.21 over the net region. All constants `C₂, κ` are inputs of the predicate. -/
def IsGluedLevel (n : ℕ) {Z : Type*} [MetricSpace Z] (z₀ : Z) (κ C₂ ε s h : ℝ)
    {N : ℕ} (T : Set Z) (G : SimpleGraph T) (c : T → Fin N)
    (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
      Metric.ball (j : Z) (200 * h))
    (F : {F : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    {W : Type*}
    (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W)
    (f : W → Z) (ρ : W → W → ℝ) : Prop :=
  (∀ j : T, Function.Injective (p j)) ∧
  (∀ w : W, ∃ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)), p j u = w) ∧
  (∀ (j k : T) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
    p j u = p k v ↔ (j = k ∧ u = v) ∨
      ∃ hkj : G.Adj k j,
        F.val k j hkj (u : EuclideanSpace ℝ (Fin n)) = (v : EuclideanSpace ℝ (Fin n))) ∧
  (∀ (j k : T), j ≠ k → c j = c k →
    ∀ (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)), p j u ≠ p k v) ∧
  (∀ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h))
    (u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)),
    (u' : EuclideanSpace ℝ (Fin n)) = (u : EuclideanSpace ℝ (Fin n)) →
      dist (f (p j u)) (α j u' : Z) ≤ C₂ * ε * h) ∧
  (∀ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
    dist (f (p j u)) (j : Z) < 9 * h) ∧
  (∀ (j : T) (w : W) (r : ℝ), r < 6 → dist (f w) (j : Z) < r * h →
    ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h),
      p j u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (r + C₂ * ε) * h) ∧
  (∀ w : W, f w ∈ Metric.closedBall z₀ s →
    ∃ (j : T) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
      p j u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (1 + C₂ * ε) * h) ∧
  (∀ (j : T) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
    |dist (f (p j u)) (f (p j v)) -
      ‖(u : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖| ≤ C₂ * ε * h) ∧
  (∀ (j k : T) (u₁ u₂ v₁ v₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h)),
    p j u₁ = p k v₁ → p j u₂ = p k v₂ →
      ‖(v₁ : EuclideanSpace ℝ (Fin n)) - (v₂ : EuclideanSpace ℝ (Fin n))‖ ≤
        (1 + κ * ε) * ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖) ∧
  (∀ w₁ w₂ : W,
    (glueChartGauge n T h p w₁ w₂ ≤ ENNReal.ofReal (2 * h) →
      ρ w₁ w₂ = (glueChartGauge n T h p w₁ w₂).toReal) ∧
    (ENNReal.ofReal (2 * h) < glueChartGauge n T h p w₁ w₂ →
      ρ w₁ w₂ = dist (f w₁) (f w₂))) ∧
  (∀ w₁ w₂ : W, |ρ w₁ w₂ - dist (f w₁) (f w₂)| ≤ C₂ * ε * h) ∧
  (∀ w₁ w₂ : W, f w₁ ∈ Metric.closedBall z₀ s →
    (ρ w₁ w₂ ≤ h ∨ glueChartGauge n T h p w₁ w₂ ≤ ENNReal.ofReal h) →
      glueChartGauge n T h p w₁ w₂ = ENNReal.ofReal (ρ w₁ w₂))

end ReifenbergCheegerColding
