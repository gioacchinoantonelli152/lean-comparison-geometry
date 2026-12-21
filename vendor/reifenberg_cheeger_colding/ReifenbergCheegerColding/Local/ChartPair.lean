/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Local.RoughTransition
public import ReifenbergCheegerColding.Local.TransitionComposition
public import ReifenbergCheegerColding.Local.PairedRigidity
import Mathlib.Tactic.Linarith

/-! Reciprocal global isometries for two fixed compatible chart pairs.
Both rough transitions and their roundtrip estimate are constructed from the
explicit chart bounds. No rough-transition or roundtrip witness is assumed. -/

public section
open Metric

namespace ReifenbergCheegerColding

/-- Fixed full-ball charts with the explicit local estimates admit one global
isometry and its inverse approximating the two opposite chart compositions.
The dimension constant is chosen before all metric data and chart witnesses. -/
theorem exists_isometry_pair_of_compatible_chart_bounds :
    ∀ (n : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ {Z : Type*} [MetricSpace Z] (z₁ z₂ : Z) (h ε : ℝ) (hh : 0 < h),
        0 < ε → ε ≤ 1 / 800000 → dist z₁ z₂ < 30 * h →
        ∀ (α₁ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
              Metric.ball z₁ (200 * h))
          (β₁ : Metric.ball z₁ (200 * h) →
              Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
          (α₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
              Metric.ball z₂ (200 * h))
          (β₂ : Metric.ball z₂ (200 * h) →
              Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)),
          (∀ x x', |dist (α₁ x) (α₁ x') - dist x x'| ≤ 2400 * ε * h) →
          (∀ x x', |dist (α₂ x) (α₂ x') - dist x x'| ≤ 2400 * ε * h) →
          (∀ y y', |dist (β₁ y) (β₁ y') - dist y y'| ≤ 800 * ε * h) →
          (∀ y y', |dist (β₂ y) (β₂ y') - dist y y'| ≤ 800 * ε * h) →
          (∀ x, dist (α₁ x : Z) z₁ ≤
            ‖(x : EuclideanSpace ℝ (Fin n))‖ + 5600 * ε * h) →
          (∀ x, dist (α₂ x : Z) z₂ ≤
            ‖(x : EuclideanSpace ℝ (Fin n))‖ + 5600 * ε * h) →
          (∀ y, ‖(β₁ y : EuclideanSpace ℝ (Fin n))‖ ≤
            dist (y : Z) z₁ + 2400 * ε * h) →
          (∀ y, ‖(β₂ y : EuclideanSpace ℝ (Fin n))‖ ≤
            dist (y : Z) z₂ + 2400 * ε * h) →
          (∀ y, dist (α₂ (β₂ y)) y ≤ 1600 * ε * h) →
          (∀ x, dist (β₁ (α₁ x)) x ≤ 800 * ε * h) →
          let ι : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h) →
              Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) :=
            Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
          ∃ I : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
            (∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h),
              ∃ y : Metric.ball z₁ (200 * h),
                (y : Z) = (α₂ (ι x) : Z) ∧
                dist (I (x : EuclideanSpace ℝ (Fin n)))
                  (β₁ y : EuclideanSpace ℝ (Fin n)) ≤ C * ε * h) ∧
            (∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h),
              ∃ y : Metric.ball z₂ (200 * h),
                (y : Z) = (α₁ (ι x) : Z) ∧
                dist (I.symm (x : EuclideanSpace ℝ (Fin n)))
                  (β₂ y : EuclideanSpace ℝ (Fin n)) ≤ C * ε * h) := by
  intro n
  obtain ⟨C, hC, hpaired⟩ := exists_isometry_pair_of_ball_approximate_inverse n
  refine ⟨C, hC, ?_⟩
  intro Z _ z₁ z₂ h ε hh hε hsmall hcenters α₁ β₁ α₂ β₂
    hα₁dist hα₂dist hβ₁dist hβ₂dist hα₁rad hα₂rad hβ₁rad hβ₂rad hα₂β₂ hβ₁α₁
  have hcenters' : dist z₂ z₁ < 30 * h := by
    rw [dist_comm]
    exact hcenters
  obtain ⟨F₁₂, hcross₁₂, hgraph₁₂, hF₁₂dist, _, _, _⟩ :=
    exists_rough_transition_of_chart_bounds z₂ z₁ hh hε hsmall hcenters'
      α₂ β₁ hα₂dist hβ₁dist hα₂rad hβ₁rad
  obtain ⟨F₂₁, hcross₂₁, hgraph₂₁, _, _, hF₂₁range, _⟩ :=
    exists_rough_transition_of_chart_bounds z₁ z₂ hh hε hsmall hcenters
      α₁ β₂ hα₁dist hβ₂dist hα₁rad hβ₂rad
  let ι₈₀ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (80 * h) →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) :=
    Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
  let ι₄₅ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h) →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (80 * h) :=
    Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
  let G : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h) →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (80 * h) := fun x =>
    ⟨F₂₁ (ι₄₅ x), by
      rw [Metric.mem_ball, dist_zero_right]
      apply hF₂₁range (ι₄₅ x)
      simpa only [Metric.mem_ball, dist_zero_right] using x.property⟩
  have hcomp : ∀ x, dist (F₁₂ (G x)) (x : EuclideanSpace ℝ (Fin n)) ≤ 3200 * ε * h := by
    intro x
    exact rough_transition_roundtrip_le_of_chart_bounds z₁ z₂ hh
      α₁ β₁ α₂ β₂ F₁₂ F₂₁ hβ₁dist hα₂β₂ hβ₁α₁
      hcross₁₂ hcross₂₁ hgraph₁₂ hgraph₂₁ hF₂₁range x
  obtain ⟨I, hI, hIinv⟩ := hpaired h ε hh hε hsmall F₁₂ G hF₁₂dist hcomp
  refine ⟨I, ?_, ?_⟩
  · intro x
    let y : Metric.ball z₁ (200 * h) :=
      ⟨(α₂ (ι₈₀ (ι₄₅ x)) : Z), hcross₁₂ (ι₄₅ x)⟩
    refine ⟨y, rfl, ?_⟩
    have hg : F₁₂ (ι₄₅ x) = (β₁ y : EuclideanSpace ℝ (Fin n)) :=
      hgraph₁₂ (ι₄₅ x) y rfl
    rw [← hg]
    exact hI (ι₄₅ x)
  · intro x
    let y : Metric.ball z₂ (200 * h) :=
      ⟨(α₁ (ι₈₀ (ι₄₅ x)) : Z), hcross₂₁ (ι₄₅ x)⟩
    refine ⟨y, rfl, ?_⟩
    have hg : F₂₁ (ι₄₅ x) = (β₂ y : EuclideanSpace ℝ (Fin n)) :=
      hgraph₂₁ (ι₄₅ x) y rfl
    rw [← hg]
    exact hIinv x

end ReifenbergCheegerColding
