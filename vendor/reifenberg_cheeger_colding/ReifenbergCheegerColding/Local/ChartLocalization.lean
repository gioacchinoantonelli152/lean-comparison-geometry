/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Local.BallCharts
import Mathlib.Tactic.Linarith

/-! Radial localization for fixed full-ball charts, followed by a joint
existence result from the actual GH bound. The original eight chart
properties and both radial estimates hold for the same maps. -/

public section
open Metric
open scoped ENNReal

namespace ReifenbergCheegerColding

/-- The distortion and center bounds of an outward chart control its distance
from the metric-space center on its entire open-ball domain. -/
theorem dist_center_le_norm_add_of_ball_chart_bounds
    {E Z : Type*} [NormedAddCommGroup E] [MetricSpace Z]
    (z : Z) {ε R : ℝ} (hR : 0 < R)
    (α : Metric.ball (0 : E) R → Metric.ball z R)
    (hdist : ∀ x x', |dist (α x) (α x') - dist x x'| ≤ 12 * ε * R)
    (hcenter : dist (α ⟨0, Metric.mem_ball_self hR⟩ : Z) z ≤ 16 * ε * R) :
    ∀ x, dist (α x : Z) z ≤ ‖(x : E)‖ + 28 * ε * R := by
  intro x
  let o : Metric.ball (0 : E) R := ⟨0, Metric.mem_ball_self hR⟩
  have hd := (abs_le.mp (hdist x o)).2
  change dist (α x : Z) (α o : Z) - dist (x : E) 0 ≤ 12 * ε * R at hd
  rw [dist_zero_right] at hd
  have hc : dist (α o : Z) z ≤ 16 * ε * R := hcenter
  have ht := dist_triangle (α x : Z) (α o : Z) z
  linarith only [hd, hc, ht]

/-- The distortion and center bounds of an inward chart control its norm
on its entire metric-ball domain. -/
theorem norm_le_dist_center_add_of_ball_chart_bounds
    {E Z : Type*} [NormedAddCommGroup E] [MetricSpace Z]
    (z : Z) {ε R : ℝ} (hR : 0 < R)
    (β : Metric.ball z R → Metric.ball (0 : E) R)
    (hdist : ∀ y y', |dist (β y) (β y') - dist y y'| ≤ 4 * ε * R)
    (hcenter : ‖(β ⟨z, Metric.mem_ball_self hR⟩ : E)‖ ≤ 8 * ε * R) :
    ∀ y, ‖(β y : E)‖ ≤ dist (y : Z) z + 12 * ε * R := by
  intro y
  let z' : Metric.ball z R := ⟨z, Metric.mem_ball_self hR⟩
  have hd := (abs_le.mp (hdist y z')).2
  change dist (β y : E) (β z' : E) - dist (y : Z) z ≤ 4 * ε * R at hd
  have hc : ‖(β z' : E)‖ ≤ 8 * ε * R := hcenter
  have ht := dist_triangle (β y : E) (β z' : E) 0
  rw [dist_zero_right, dist_zero_right] at ht
  linarith only [hd, hc, ht]

/-- Actual GH closeness provides a single pair of full-ball charts satisfying
all eight compatible-chart bounds and both radial localization estimates. -/
theorem exists_compatible_ball_charts_with_radial_bounds
    (n : ℕ) {Z : Type*} [MetricSpace Z] (z : Z) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R)
    (hgh : ghEDist (Metric.ball z R)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤ ENNReal.ofReal (ε * R)) :
    ∃ β : Metric.ball z R → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
    ∃ α : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R → Metric.ball z R,
      (∀ x x', |dist (β x) (β x') - dist x x'| ≤ 4 * ε * R) ∧
      (∀ y, ∃ x, dist (β x) y ≤ 4 * ε * R) ∧
      (∀ y y', |dist (α y) (α y') - dist y y'| ≤ 12 * ε * R) ∧
      (∀ x, ∃ y, dist (α y) x ≤ 8 * ε * R) ∧
      (∀ y, dist (β (α y)) y ≤ 4 * ε * R) ∧
      (∀ x, dist (α (β x)) x ≤ 8 * ε * R) ∧
      ‖(β ⟨z, Metric.mem_ball_self hR⟩ : EuclideanSpace ℝ (Fin n))‖ ≤ 8 * ε * R ∧
      dist (α ⟨0, Metric.mem_ball_self hR⟩ : Z) z ≤ 16 * ε * R ∧
      (∀ y, dist (α y : Z) z ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖ + 28 * ε * R) ∧
      (∀ x, ‖(β x : EuclideanSpace ℝ (Fin n))‖ ≤ dist (x : Z) z + 12 * ε * R) := by
  obtain ⟨β, α, hβdist, hβdense, hαdist, hαdense, hβα, hαβ, hβcenter, hαcenter⟩ :=
    exists_compatible_ball_charts n z hε hR hgh
  exact ⟨β, α, hβdist, hβdense, hαdist, hαdense, hβα, hαβ, hβcenter, hαcenter,
    dist_center_le_norm_add_of_ball_chart_bounds z hR α hαdist hαcenter,
    norm_le_dist_center_add_of_ball_chart_bounds z hR β hβdist hβcenter⟩

end ReifenbergCheegerColding
