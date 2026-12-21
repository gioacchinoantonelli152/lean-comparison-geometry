/-
Copyright (c) 2026 Gioacchino Antonelli.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReifenbergCheegerColding.Local.ChartPair
public import ReifenbergCheegerColding.Local.ReciprocalChoice
import Mathlib.Tactic.Linarith

/-! A reciprocal edge-indexed family from one fixed compatible chart pair per
index. Pairwise isometries and diagonal bounds are produced from these same
charts before applying the ordinary reciprocal-choice theorem. -/

public section
open Metric

namespace ReifenbergCheegerColding

/-- Fixed common charts produce an edge-indexed reciprocal isometry family,
with diagonal identities and the same-chart approximation on every edge. -/
theorem exists_reciprocal_isometry_family_of_chart_bounds :
    ∀ (n : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ {J : Type*} {Z : Type*} [MetricSpace Z]
        (center : J → Z) (h ε : ℝ) (hh : 0 < h),
        0 < ε → ε ≤ 1 / 800000 →
        ∀ (α : (j : J) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
              Metric.ball (center j) (200 * h))
          (β : (j : J) → Metric.ball (center j) (200 * h) →
              Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)),
          (∀ j x x', |dist (α j x) (α j x') - dist x x'| ≤ 2400 * ε * h) →
          (∀ j y y', |dist (β j y) (β j y') - dist y y'| ≤ 800 * ε * h) →
          (∀ j x, dist (α j x : Z) (center j) ≤
            ‖(x : EuclideanSpace ℝ (Fin n))‖ + 5600 * ε * h) →
          (∀ j y, ‖(β j y : EuclideanSpace ℝ (Fin n))‖ ≤
            dist (y : Z) (center j) + 2400 * ε * h) →
          (∀ j y, dist (α j (β j y)) y ≤ 1600 * ε * h) →
          (∀ j x, dist (β j (α j x)) x ≤ 800 * ε * h) →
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
  intro n
  obtain ⟨C₀, hC₀, hpair₀⟩ := exists_isometry_pair_of_compatible_chart_bounds n
  refine ⟨max C₀ 800, lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro J Z _ center h ε hh hε hsmall α β hαdist hβdist hαrad hβrad hαβ hβα
  let ι : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h) →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) :=
    Set.inclusion (Metric.ball_subset_ball (by linarith only [hh]))
  let R : J → J → Prop := fun i j => dist (center i) (center j) < 30 * h
  let P : J → J →
      (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) → Prop :=
    fun i j e => ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (45 * h),
      ∃ y : Metric.ball (center i) (200 * h),
        (y : Z) = (α j (ι x) : Z) ∧
        dist (e (x : EuclideanSpace ℝ (Fin n)))
          (β i y : EuclideanSpace ℝ (Fin n)) ≤ max C₀ 800 * ε * h
  have hsymm : ∀ i j, R i j → R j i := by
    intro i j hij
    change dist (center j) (center i) < 30 * h
    rw [dist_comm]
    exact hij
  have hbound₀ : C₀ * ε * h ≤ max C₀ 800 * ε * h :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le) hh.le
  have hbound₈₀₀ : 800 * ε * h ≤ max C₀ 800 * ε * h :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le) hh.le
  have hdiag : ∀ i, R i i → P i i (IsometryEquiv.refl (EuclideanSpace ℝ (Fin n))) := by
    intro i _ x
    refine ⟨α i (ι x), rfl, ?_⟩
    change dist (x : EuclideanSpace ℝ (Fin n))
      (β i (α i (ι x)) : EuclideanSpace ℝ (Fin n)) ≤ max C₀ 800 * ε * h
    rw [dist_comm]
    exact (hβα i (ι x)).trans hbound₈₀₀
  have hpair : ∀ i j, R i j → i ≠ j →
      ∃ e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        P i j e ∧ P j i e.symm := by
    intro i j hij _
    obtain ⟨e, he, heinv⟩ := hpair₀ (center i) (center j) h ε hh hε hsmall hij
      (α i) (β i) (α j) (β j) (hαdist i) (hαdist j) (hβdist i) (hβdist j)
      (hαrad i) (hαrad j) (hβrad i) (hβrad j) (hαβ j) (hβα i)
    refine ⟨e, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy, hdist⟩ := he x
      exact ⟨y, hy, hdist.trans hbound₀⟩
    · intro x
      obtain ⟨y, hy, hdist⟩ := heinv x
      exact ⟨y, hy, hdist.trans hbound₀⟩
  obtain ⟨I, hI, hreciprocal, hdiagonal⟩ :=
    exists_reciprocal_isometry_family R hsymm P hdiag hpair
  exact ⟨I, hI, hreciprocal, hdiagonal⟩

end ReifenbergCheegerColding
