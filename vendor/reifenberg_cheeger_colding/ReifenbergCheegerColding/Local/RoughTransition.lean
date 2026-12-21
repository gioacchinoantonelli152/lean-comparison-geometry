/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Set.Inclusion
import Mathlib.Tactic.Linarith

/-! A rough transition between two fixed full-ball charts. Its construction
uses proved cross-containment and retains the identical underlying metric
point. No chart is extended outside its domain. -/

public section
open Metric

namespace ReifenbergCheegerColding

/-- Fixed charts satisfying the explicit distortion and radial estimates
produce a rough transition on the entire radius-80h ball, with its exact graph,
distortion, radial bound, and the smaller-ball localization estimates. -/
theorem exists_rough_transition_of_chart_bounds
    {E Z : Type*} [NormedAddCommGroup E] [MetricSpace Z]
    (z₁ z₂ : Z) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hεsmall : ε ≤ 1 / 800000) (hcenters : dist z₁ z₂ < 30 * h)
    (α : Metric.ball (0 : E) (200 * h) → Metric.ball z₁ (200 * h))
    (β : Metric.ball z₂ (200 * h) → Metric.ball (0 : E) (200 * h))
    (hαdist : ∀ x x', |dist (α x) (α x') - dist x x'| ≤ 2400 * ε * h)
    (hβdist : ∀ y y', |dist (β y) (β y') - dist y y'| ≤ 800 * ε * h)
    (hαrad : ∀ x, dist (α x : Z) z₁ ≤ ‖(x : E)‖ + 5600 * ε * h)
    (hβrad : ∀ y, ‖(β y : E)‖ ≤ dist (y : Z) z₂ + 2400 * ε * h) :
    let ι : Metric.ball (0 : E) (80 * h) → Metric.ball (0 : E) (200 * h) :=
      Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
    ∃ F : Metric.ball (0 : E) (80 * h) → E,
      (∀ x, dist (α (ι x) : Z) z₂ < 200 * h) ∧
      (∀ x (y : Metric.ball z₂ (200 * h)),
        (y : Z) = (α (ι x) : Z) → F x = (β y : E)) ∧
      (∀ x x', |dist (F x) (F x') - dist x x'| ≤ 3200 * ε * h) ∧
      (∀ x, ‖F x‖ ≤ ‖(x : E)‖ + 30 * h + 8000 * ε * h) ∧
      (∀ x : Metric.ball (0 : E) (80 * h), ‖(x : E)‖ < 45 * h → ‖F x‖ < 80 * h) ∧
      (∀ x : Metric.ball (0 : E) (80 * h), ‖(x : E)‖ < 12 * h → ‖F x‖ < 45 * h) := by
  let ι : Metric.ball (0 : E) (80 * h) → Metric.ball (0 : E) (200 * h) :=
    Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
  have hepos : 0 ≤ ε * h := mul_nonneg hε.le hh.le
  have hbudget : 8000 * ε * h ≤ h / 100 := by
    have hb := mul_le_mul_of_nonneg_right hεsmall hh.le
    linarith only [hb]
  have hcross : ∀ x : Metric.ball (0 : E) (80 * h),
      dist (α (ι x) : Z) z₂ < 200 * h := by
    intro x
    have hx : ‖(x : E)‖ < 80 * h := by
      simpa only [Metric.mem_ball, dist_zero_right] using x.property
    have ha : dist (α (ι x) : Z) z₁ ≤ ‖(x : E)‖ + 5600 * ε * h := hαrad (ι x)
    have ht := dist_triangle (α (ι x) : Z) z₁ z₂
    linarith only [hx, ha, ht, hcenters, hbudget, hepos, hh]
  let A : Metric.ball (0 : E) (80 * h) → Metric.ball z₂ (200 * h) :=
    fun x => ⟨(α (ι x) : Z), hcross x⟩
  let F : Metric.ball (0 : E) (80 * h) → E := fun x => (β (A x) : E)
  have hrad : ∀ x, ‖F x‖ ≤ ‖(x : E)‖ + 30 * h + 8000 * ε * h := by
    intro x
    have ha : dist (α (ι x) : Z) z₁ ≤ ‖(x : E)‖ + 5600 * ε * h := hαrad (ι x)
    have hb : ‖F x‖ ≤ dist (α (ι x) : Z) z₂ + 2400 * ε * h := hβrad (A x)
    have ht := dist_triangle (α (ι x) : Z) z₁ z₂
    linarith only [ha, hb, ht, hcenters]
  refine ⟨F, hcross, ?_, ?_, hrad, ?_, ?_⟩
  · intro x y hy
    have hA : A x = y := Subtype.ext hy.symm
    change (β (A x) : E) = (β y : E)
    rw [hA]
  · intro x x'
    have ha := abs_le.mp (hαdist (ι x) (ι x'))
    have hb := abs_le.mp (hβdist (A x) (A x'))
    change -(2400 * ε * h) ≤
        dist (α (ι x) : Z) (α (ι x') : Z) - dist x x' ∧
      dist (α (ι x) : Z) (α (ι x') : Z) - dist x x' ≤ 2400 * ε * h at ha
    change -(800 * ε * h) ≤
        dist (F x) (F x') - dist (α (ι x) : Z) (α (ι x') : Z) ∧
      dist (F x) (F x') - dist (α (ι x) : Z) (α (ι x') : Z) ≤ 800 * ε * h at hb
    apply abs_le.mpr
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]
  · intro x hx
    have hr := hrad x
    linarith only [hr, hx, hbudget, hh]
  · intro x hx
    have hr := hrad x
    linarith only [hr, hx, hbudget, hh]

end ReifenbergCheegerColding
