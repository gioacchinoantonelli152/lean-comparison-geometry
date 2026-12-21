/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Metric.GHSingleton
public import ReifenbergCheegerColding.Metric.BallCenter
public import ReifenbergCheegerColding.Metric.ApproximateInverse
import Mathlib.Tactic.Linarith

/-! Compatible full-ball charts obtained from the actual GH bound.
The positive-budget slack avoids the non-strict-to-strict endpoint error
recorded as R-GH-SLACK-1. These maps need not preserve centers or be continuous. -/

public section
open Set Metric
open scoped ENNReal

namespace ReifenbergCheegerColding

/-- A single compatible pair of rough charts with distortion, density,
composition, and center estimates. This supplies the full-ball infrastructure
for source (5.18) and (5.19), with explicit non-strict constants. -/
theorem exists_compatible_ball_charts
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
      dist (α ⟨0, Metric.mem_ball_self hR⟩ : Z) z ≤ 16 * ε * R := by
  obtain ⟨β, hβdistStrict, hβdenseStrict⟩ :=
    exists_approximation_of_positive_budget hε hR hgh
  have hβdist : ∀ x x', |dist (β x) (β x') - dist x x'| ≤ 4 * ε * R :=
    fun x x' => (hβdistStrict x x').le
  have hβdense : ∀ y, ∃ x, dist (β x) y ≤ 4 * ε * R := by
    intro y
    obtain ⟨x, hx⟩ := hβdenseStrict y
    exact ⟨x, hx.le⟩
  obtain ⟨α, hβα, hαβ, hαdist⟩ :=
    exists_approximate_inverse β (4 * ε * R) hβdist hβdense
  have hδ : 0 ≤ 4 * ε * R :=
    (mul_pos (mul_pos (by norm_num) hε) hR).le
  have hcenter := norm_center_le_of_ball_approximation z hR hδ β hβdist hβdense
  refine ⟨β, α, hβdist, hβdense, ?_, ?_, hβα, ?_, ?_, ?_⟩
  · intro y y'
    linarith only [hαdist y y']
  · intro x
    refine ⟨β x, ?_⟩
    linarith only [hαβ x]
  · intro x
    linarith only [hαβ x]
  · linarith only [hcenter]
  · let z' : Metric.ball z R := ⟨z, Metric.mem_ball_self hR⟩
    let o' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
      ⟨0, Metric.mem_ball_self hR⟩
    have hzero : dist o' (β z') ≤ 2 * (4 * ε * R) := by
      change dist (0 : EuclideanSpace ℝ (Fin n)) (β z' : EuclideanSpace ℝ (Fin n)) ≤ _
      rw [dist_zero_left]
      exact hcenter
    have ht := dist_triangle (β (α o')) o' (β z')
    have hd := (abs_le.mp (hβdist (α o') z')).1
    change dist (α o') z' ≤ 16 * ε * R
    linarith only [ht, hd, hβα o', hzero]

end ReifenbergCheegerColding
