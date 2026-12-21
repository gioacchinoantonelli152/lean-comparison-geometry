module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

namespace ReifenbergCheegerColding

/-- **Chart gauge** of a glued set (Gigli--Violo (5.35) with the Riemannian distance `d_i`
replaced by the in-chart distance): the infimum, over the charts `p j` containing both
points, of the Euclidean distance of the two chart coordinates, valued in `ℝ≥0∞` with
value `⊤` when no chart contains both points. It is a gauge, not a metric. -/
noncomputable def glueChartGauge (n : ℕ) {Z : Type*} (T : Set Z) {W : Type*} (h : ℝ)
    (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W)
    (w₁ w₂ : W) : ℝ≥0∞ :=
  ⨅ (j : T) (u₁ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h))
    (u₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h))
    (_ : p j u₁ = w₁) (_ : p j u₂ = w₂),
    ENNReal.ofReal ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖

end ReifenbergCheegerColding
