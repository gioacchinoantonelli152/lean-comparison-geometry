module

public import ReifenbergCheegerColding.Frozen.GHEDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

namespace ReifenbergCheegerColding

/-- The ten common-chart clauses of source (5.18)--(5.20) at one centre `z` and
radius `R`, with the exact numerals of
`exists_compatible_ball_charts_with_radial_bounds`
(`Local/ChartLocalization.lean`): `β` and `α` are `4εR`/`12εR` distortion maps
with `4εR`/`8εR` density, quasi-inverse to `4εR`/`8εR`, with the centre clauses
and both radial clauses. The body is a literal conjunction; it is a predicate on
supplied charts and asserts nothing about any approximating construction. -/
def IsGHChartPair (n : ℕ) {Z : Type*} [MetricSpace Z] (z : Z) (ε R : ℝ) (hR : 0 < R)
    (β : Metric.ball z R → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
    (α : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R → Metric.ball z R) : Prop :=
  (∀ x x', |dist (β x) (β x') - dist x x'| ≤ 4 * ε * R) ∧
  (∀ y, ∃ x, dist (β x) y ≤ 4 * ε * R) ∧
  (∀ y y', |dist (α y) (α y') - dist y y'| ≤ 12 * ε * R) ∧
  (∀ x, ∃ y, dist (α y) x ≤ 8 * ε * R) ∧
  (∀ y, dist (β (α y)) y ≤ 4 * ε * R) ∧
  (∀ x, dist (α (β x)) x ≤ 8 * ε * R) ∧
  ‖(β ⟨z, Metric.mem_ball_self hR⟩ : EuclideanSpace ℝ (Fin n))‖ ≤ 8 * ε * R ∧
  dist (α ⟨0, Metric.mem_ball_self hR⟩ : Z) z ≤ 16 * ε * R ∧
  (∀ y, dist (α y : Z) z ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖ + 28 * ε * R) ∧
  (∀ x, ‖(β x : EuclideanSpace ℝ (Fin n))‖ ≤ dist (x : Z) z + 12 * ε * R)

end ReifenbergCheegerColding
