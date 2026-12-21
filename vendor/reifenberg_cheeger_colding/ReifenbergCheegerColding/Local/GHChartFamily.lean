/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Local.ChartLocalization
public import ReifenbergCheegerColding.Local.ChartFamily
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual uniform GH bounds produce one common compatible chart pair per
index and a reciprocal edge-indexed isometry family for those same charts.
No separate chart choices are made for individual edges. -/

public section
open Metric
open scoped ENNReal

namespace ReifenbergCheegerColding

/-- Uniform GH-flat balls supply common charts with all eight compatible-chart
properties and both radial estimates, together with reciprocal transition
isometries on every close-center edge and identity on each diagonal edge. -/
theorem exists_common_charts_reciprocal_family_of_gh_bounds :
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
            (∀ i hii, I i i hii = IsometryEquiv.refl (EuclideanSpace ℝ (Fin n))) := by
  classical
  intro n
  obtain ⟨C, hC, hfamily⟩ := exists_reciprocal_isometry_family_of_chart_bounds n
  refine ⟨C, hC, ?_⟩
  intro J Z _ center h ε hh hε hsmall hgh
  have hR : 0 < 200 * h := by linarith only [hh]
  choose β α hβdist hβdense hαdist hαdense hβα hαβ hβcenter hαcenter hαrad hβrad using
    (fun j => exists_compatible_ball_charts_with_radial_bounds n (center j) hε hR (hgh j))
  refine ⟨β, α, ?_, ?_⟩
  · intro j
    exact ⟨hβdist j, hβdense j, hαdist j, hαdense j, hβα j, hαβ j,
      hβcenter j, hαcenter j, hαrad j, hβrad j⟩
  · have h4 : 4 * ε * (200 * h) = 800 * ε * h := by ring
    have h8 : 8 * ε * (200 * h) = 1600 * ε * h := by ring
    have h12 : 12 * ε * (200 * h) = 2400 * ε * h := by ring
    have h28 : 28 * ε * (200 * h) = 5600 * ε * h := by ring
    apply hfamily center h ε hh hε hsmall α β
    · simpa only [h12] using hαdist
    · simpa only [h4] using hβdist
    · simpa only [h28] using hαrad
    · simpa only [h12] using hβrad
    · simpa only [h8] using hαβ
    · simpa only [h4] using hβα

end ReifenbergCheegerColding
