/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Set.Inclusion
import Mathlib.Tactic.Linarith

/-! The labeled approximate cocycle estimate for three transitions using the
same charts. Only the rough chart point is placed in the local approximation
domain; global isometry moves the first approximation error. -/

public section
open Metric

namespace ReifenbergCheegerColding

/-- Three global isometries approximating transitions between fixed common
charts have the stated labeled composition defect on the radius-12h ball. -/
theorem chart_transition_triple_dist_le
    {E Z : Type*} [NormedAddCommGroup E] [MetricSpace Z]
    (z₁ z₂ z₃ : Z) {h ε C : ℝ} (hh : 0 < h) (_hε : 0 < ε)
    (hsmall : ε ≤ 1 / 800000) (hcenters : dist z₁ z₂ < 30 * h)
    (α₁ : Metric.ball (0 : E) (200 * h) → Metric.ball z₁ (200 * h))
    (α₂ : Metric.ball (0 : E) (200 * h) → Metric.ball z₂ (200 * h))
    (β₂ : Metric.ball z₂ (200 * h) → Metric.ball (0 : E) (200 * h))
    (β₃ : Metric.ball z₃ (200 * h) → Metric.ball (0 : E) (200 * h))
    (I₂₁ I₃₂ I₃₁ : E ≃ᵢ E)
    (hα₁rad : ∀ x, dist (α₁ x : Z) z₁ ≤ ‖(x : E)‖ + 5600 * ε * h)
    (hβ₂rad : ∀ y, ‖(β₂ y : E)‖ ≤ dist (y : Z) z₂ + 2400 * ε * h)
    (hβ₃dist : ∀ y y', |dist (β₃ y) (β₃ y') - dist y y'| ≤ 800 * ε * h)
    (hα₂β₂ : ∀ y, dist (α₂ (β₂ y)) y ≤ 1600 * ε * h) :
    let ι : Metric.ball (0 : E) (45 * h) → Metric.ball (0 : E) (200 * h) :=
      Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
    (∀ x : Metric.ball (0 : E) (45 * h), ∃ y : Metric.ball z₂ (200 * h),
      (y : Z) = (α₁ (ι x) : Z) ∧ dist (I₂₁ (x : E)) (β₂ y : E) ≤ C * ε * h) →
    (∀ x : Metric.ball (0 : E) (45 * h), ∃ y : Metric.ball z₃ (200 * h),
      (y : Z) = (α₂ (ι x) : Z) ∧ dist (I₃₂ (x : E)) (β₃ y : E) ≤ C * ε * h) →
    (∀ x : Metric.ball (0 : E) (45 * h), ∃ y : Metric.ball z₃ (200 * h),
      (y : Z) = (α₁ (ι x) : Z) ∧ dist (I₃₁ (x : E)) (β₃ y : E) ≤ C * ε * h) →
    ∀ x : Metric.ball (0 : E) (12 * h),
      dist (I₃₂ (I₂₁ (x : E))) (I₃₁ (x : E)) ≤ (3 * C + 2400) * ε * h := by
  dsimp only
  intro hI₂₁ hI₃₂ hI₃₁ x
  let ι : Metric.ball (0 : E) (45 * h) → Metric.ball (0 : E) (200 * h) :=
    Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
  let x₄₅ : Metric.ball (0 : E) (45 * h) :=
    Set.inclusion (Metric.ball_subset_ball (by linarith only [hh])) x
  obtain ⟨y₂, hy₂, h₂₁⟩ := hI₂₁ x₄₅
  obtain ⟨y₃₁, hy₃₁, h₃₁⟩ := hI₃₁ x₄₅
  have hbudget : 8000 * ε * h ≤ h / 100 := by
    have hb := mul_le_mul_of_nonneg_right hsmall hh.le
    linarith only [hb]
  have hx : ‖(x : E)‖ < 12 * h := by
    simpa only [Metric.mem_ball, dist_zero_right] using x.property
  have ha : dist (y₂ : Z) z₁ ≤ ‖(x : E)‖ + 5600 * ε * h := by
    rw [hy₂]
    exact hα₁rad (ι x₄₅)
  have hb := hβ₂rad y₂
  have ht := dist_triangle (y₂ : Z) z₁ z₂
  have hvsmall : ‖(β₂ y₂ : E)‖ < 45 * h := by
    linarith only [ha, hb, ht, hcenters, hx, hbudget, hh]
  let v : Metric.ball (0 : E) (45 * h) := ⟨(β₂ y₂ : E), by
    rw [Metric.mem_ball, dist_zero_right]
    exact hvsmall⟩
  obtain ⟨y₃, hy₃, h₃₂⟩ := hI₃₂ v
  have hv : ι v = β₂ y₂ := by
    apply Subtype.ext
    rfl
  have hsame : (y₃₁ : Z) = (y₂ : Z) := hy₃₁.trans hy₂.symm
  have hdZ : dist (y₃ : Z) (y₃₁ : Z) ≤ 1600 * ε * h := by
    rw [hy₃, hsame]
    change dist (α₂ (ι v) : Z) (y₂ : Z) ≤ 1600 * ε * h
    rw [hv]
    exact hα₂β₂ y₂
  have hdβ := (abs_le.mp (hβ₃dist y₃ y₃₁)).2
  have hrough : dist (β₃ y₃ : E) (β₃ y₃₁ : E) ≤ 2400 * ε * h := by
    change dist (β₃ y₃ : E) (β₃ y₃₁ : E) - dist (y₃ : Z) (y₃₁ : Z) ≤
      800 * ε * h at hdβ
    linarith only [hdβ, hdZ]
  have hfirst : dist (I₃₂ (I₂₁ (x : E))) (I₃₂ (v : E)) ≤ C * ε * h := by
    rw [I₃₂.dist_eq]
    exact h₂₁
  have hlast : dist (β₃ y₃₁ : E) (I₃₁ (x : E)) ≤ C * ε * h := by
    rw [dist_comm]
    exact h₃₁
  have ht₁ := dist_triangle (I₃₂ (I₂₁ (x : E))) (I₃₂ (v : E)) (I₃₁ (x : E))
  have ht₂ := dist_triangle (I₃₂ (v : E)) (β₃ y₃ : E) (I₃₁ (x : E))
  have ht₃ := dist_triangle (β₃ y₃ : E) (β₃ y₃₁ : E) (I₃₁ (x : E))
  linarith only [ht₁, ht₂, ht₃, hfirst, h₃₂, hrough, hlast]

end ReifenbergCheegerColding
