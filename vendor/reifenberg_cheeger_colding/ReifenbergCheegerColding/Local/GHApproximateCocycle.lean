/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Local.GHChartFamily
public import ReifenbergCheegerColding.Local.ChartTriple
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common GH charts yield reciprocal isometries with a labeled approximate
cocycle estimate. Every triple uses the very same maps chosen for the family. -/

public section
open Metric
open scoped ENNReal

namespace ReifenbergCheegerColding

/-- Actual uniform GH bounds produce common charts and reciprocal transitions
whose labeled triple defect is controlled on the radius-12h ball. -/
theorem exists_common_charts_approximate_cocycle_of_gh_bounds :
    ∀ (n : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ {J : Type*} {Z : Type*} [MetricSpace Z]
        (center : J → Z) (h ε : ℝ) (hh : 0 < h),
        0 < ε → ε ≤ 1 / 800000 →
        (∀ j, ghEDist (Metric.ball (center j) (200 * h))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)) ≤
            ENNReal.ofReal (ε * (200 * h))) →
        let hR : 0 < 200 * h := by linarith only [hh]
        ∃ β : (j : J) → Metric.ball (center j) (200 * h) →
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h),
        ∃ α : (j : J) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
            Metric.ball (center j) (200 * h),
          (∀ j,
            (∀ x x', |dist (β j x) (β j x') - dist x x'| ≤ 4 * ε * (200 * h)) ∧
            (∀ y, ∃ x, dist (β j x) y ≤ 4 * ε * (200 * h)) ∧
            (∀ y y', |dist (α j y) (α j y') - dist y y'| ≤ 12 * ε * (200 * h)) ∧
            (∀ x, ∃ y, dist (α j y) x ≤ 8 * ε * (200 * h)) ∧
            (∀ y, dist (β j (α j y)) y ≤ 4 * ε * (200 * h)) ∧
            (∀ x, dist (α j (β j x)) x ≤ 8 * ε * (200 * h)) ∧
            ‖(β j ⟨center j, Metric.mem_ball_self hR⟩ : EuclideanSpace ℝ (Fin n))‖ ≤
              8 * ε * (200 * h) ∧
            dist (α j ⟨0, Metric.mem_ball_self hR⟩ : Z) (center j) ≤ 16 * ε * (200 * h) ∧
            (∀ y, dist (α j y : Z) (center j) ≤
              ‖(y : EuclideanSpace ℝ (Fin n))‖ + 28 * ε * (200 * h)) ∧
            (∀ x, ‖(β j x : EuclideanSpace ℝ (Fin n))‖ ≤
              dist (x : Z) (center j) + 12 * ε * (200 * h))) ∧
          let ι : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h) →
              Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) :=
            Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
          ∃ I : (i j : J) → dist (center i) (center j) < 30 * h →
              EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
            (∀ i j hij (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h)),
              ∃ y : Metric.ball (center i) (200 * h),
                (y : Z) = (α j (ι x) : Z) ∧
                dist (I i j hij (x : EuclideanSpace ℝ (Fin n)))
                  (β i y : EuclideanSpace ℝ (Fin n)) ≤ C * ε * h) ∧
            (∀ i j hij, I j i (by rw [dist_comm]; exact hij) = (I i j hij).symm) ∧
            (∀ i hii, I i i hii = IsometryEquiv.refl (EuclideanSpace ℝ (Fin n))) ∧
            (∀ i j k hji hkj hki
              (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (12 * h)),
              dist (I k j hkj (I j i hji (x : EuclideanSpace ℝ (Fin n))))
                (I k i hki (x : EuclideanSpace ℝ (Fin n))) ≤
                  (3 * C + 2400) * ε * h) := by

  intro n
  obtain ⟨C, hC, hfamily⟩ := exists_common_charts_reciprocal_family_of_gh_bounds n
  refine ⟨C, hC, ?_⟩
  intro J Z _ center h ε hh hε hsmall hgh
  obtain ⟨β, α, hcharts, I, hI, hrecip, hdiag⟩ :=
    hfamily center h ε hh hε hsmall hgh
  refine ⟨β, α, hcharts, I, hI, hrecip, hdiag, ?_⟩
  intro i j k hji hkj hki x
  obtain ⟨_, _, _, _, _, _, _, _, hαirad, _⟩ := hcharts i
  obtain ⟨_, _, _, _, _, hαβj, _, _, _, hβjrad⟩ := hcharts j
  obtain ⟨hβkdist, _⟩ := hcharts k
  have h4 : 4 * ε * (200 * h) = 800 * ε * h := by ring
  have h8 : 8 * ε * (200 * h) = 1600 * ε * h := by ring
  have h12 : 12 * ε * (200 * h) = 2400 * ε * h := by ring
  have h28 : 28 * ε * (200 * h) = 5600 * ε * h := by ring
  have hij : dist (center i) (center j) < 30 * h := by
    rw [dist_comm]
    exact hji
  exact chart_transition_triple_dist_le (center i) (center j) (center k)
    hh hε hsmall hij (α i) (α j) (β j) (β k)
    (I j i hji) (I k j hkj) (I k i hki)
    (by simpa only [h28] using hαirad)
    (by simpa only [h12] using hβjrad)
    (by simpa only [h4] using hβkdist)
    (by simpa only [h8] using hαβj)
    (hI j i hji) (hI k j hkj) (hI k i hki) x

end ReifenbergCheegerColding
