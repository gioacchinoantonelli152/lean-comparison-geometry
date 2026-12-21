/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Set.Inclusion
import Mathlib.Tactic.Linarith

/-! The roundtrip defect of two rough transitions built from the same charts.
The cross-containment, graph and range hypotheses are exactly the ordinary
data produced by the rough-transition constructor; the roundtrip estimate is
proved here from the charts' distortion and approximate-inverse estimates. -/

public section
open Metric

namespace ReifenbergCheegerColding

/-- Two rough maps with the exact chart graphs have roundtrip error at most
3200εh on the radius-45h ball. All applications are on proved subtype domains. -/
theorem rough_transition_roundtrip_le_of_chart_bounds
    {E Z : Type*} [NormedAddCommGroup E] [MetricSpace Z]
    (z₁ z₂ : Z) {h ε : ℝ} (hh : 0 < h)
    (α₁ : Metric.ball (0 : E) (200 * h) → Metric.ball z₁ (200 * h))
    (β₁ : Metric.ball z₁ (200 * h) → Metric.ball (0 : E) (200 * h))
    (α₂ : Metric.ball (0 : E) (200 * h) → Metric.ball z₂ (200 * h))
    (β₂ : Metric.ball z₂ (200 * h) → Metric.ball (0 : E) (200 * h))
    (F₁₂ F₂₁ : Metric.ball (0 : E) (80 * h) → E)
    (hβ₁dist : ∀ a b, |dist (β₁ a) (β₁ b) - dist a b| ≤ 800 * ε * h)
    (hα₂β₂ : ∀ a, dist (α₂ (β₂ a)) a ≤ 1600 * ε * h)
    (hβ₁α₁ : ∀ x, dist (β₁ (α₁ x)) x ≤ 800 * ε * h) :
    let ι : Metric.ball (0 : E) (80 * h) → Metric.ball (0 : E) (200 * h) :=
      Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
    ∀ (_hcross₁₂ : ∀ y, dist (α₂ (ι y) : Z) z₁ < 200 * h)
      (_hcross₂₁ : ∀ x, dist (α₁ (ι x) : Z) z₂ < 200 * h)
      (_hgraph₁₂ : ∀ y (b : Metric.ball z₁ (200 * h)),
        (b : Z) = (α₂ (ι y) : Z) → F₁₂ y = (β₁ b : E))
      (_hgraph₂₁ : ∀ x (a : Metric.ball z₂ (200 * h)),
        (a : Z) = (α₁ (ι x) : Z) → F₂₁ x = (β₂ a : E))
      (hF₂₁range : ∀ x : Metric.ball (0 : E) (80 * h),
        ‖(x : E)‖ < 45 * h → ‖F₂₁ x‖ < 80 * h),
      ∀ x : Metric.ball (0 : E) (45 * h),
        let x₈₀ : Metric.ball (0 : E) (80 * h) :=
          Set.inclusion (Metric.ball_subset_ball (by linarith only [hh])) x
        let y₈₀ : Metric.ball (0 : E) (80 * h) := ⟨F₂₁ x₈₀, by
          rw [Metric.mem_ball, dist_zero_right]
          apply hF₂₁range x₈₀
          simpa only [Metric.mem_ball, dist_zero_right] using x.property⟩
        dist (F₁₂ y₈₀) (x : E) ≤ 3200 * ε * h := by
  dsimp only
  intro hcross₁₂ hcross₂₁ hgraph₁₂ hgraph₂₁ hF₂₁range x
  let ι : Metric.ball (0 : E) (80 * h) → Metric.ball (0 : E) (200 * h) :=
    Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
  let x₈₀ : Metric.ball (0 : E) (80 * h) :=
    Set.inclusion (Metric.ball_subset_ball (by linarith only [hh])) x
  have hx : ‖(x₈₀ : E)‖ < 45 * h := by
    simpa only [Metric.mem_ball, dist_zero_right] using x.property
  let y₈₀ : Metric.ball (0 : E) (80 * h) := ⟨F₂₁ x₈₀, by
    rw [Metric.mem_ball, dist_zero_right]
    exact hF₂₁range x₈₀ hx⟩
  let a : Metric.ball z₂ (200 * h) := ⟨(α₁ (ι x₈₀) : Z), hcross₂₁ x₈₀⟩
  have hF₂₁ : F₂₁ x₈₀ = (β₂ a : E) := hgraph₂₁ x₈₀ a rfl
  have hy : ι y₈₀ = β₂ a := by
    apply Subtype.ext
    exact hF₂₁
  let b : Metric.ball z₁ (200 * h) := ⟨(α₂ (ι y₈₀) : Z), hcross₁₂ y₈₀⟩
  have hab : dist (b : Z) (a : Z) ≤ 1600 * ε * h := by
    change dist (α₂ (ι y₈₀) : Z) (a : Z) ≤ 1600 * ε * h
    rw [hy]
    exact hα₂β₂ a
  have hd := (abs_le.mp (hβ₁dist b (α₁ (ι x₈₀)))).2
  change dist (β₁ b : E) (β₁ (α₁ (ι x₈₀)) : E) -
    dist (b : Z) (a : Z) ≤ 800 * ε * h at hd
  have hc : dist (β₁ (α₁ (ι x₈₀)) : E) (x : E) ≤ 800 * ε * h :=
    hβ₁α₁ (ι x₈₀)
  have ht := dist_triangle (β₁ b : E) (β₁ (α₁ (ι x₈₀)) : E) (x : E)
  change dist (F₁₂ y₈₀) (x : E) ≤ 3200 * ε * h
  rw [hgraph₁₂ y₈₀ b rfl]
  linarith only [hab, hd, hc, ht]

end ReifenbergCheegerColding
