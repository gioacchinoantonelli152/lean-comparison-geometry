module

public import ReifenbergCheegerColding.Metric.GHApproximation
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

public section
open Set Metric
open scoped ENNReal

namespace ReifenbergCheegerColding

/-- Distance to a subsingleton metric space controls every pairwise distance. -/
theorem half_dist_le_ghEDist_of_subsingleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Subsingleton Y] (x x' : X) :
    ENNReal.ofReal (dist x x' / 2) ≤ ghEDist X Y := by
  refine le_of_forall_gt fun d hd => ?_
  obtain ⟨r, _, hgr, hrd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hgr)
  obtain ⟨f, hf, _⟩ := exists_approximation_of_ghEDist_lt hr hgr
  have hx := hf x x'
  rw [Subsingleton.elim (f x) (f x'), dist_self, zero_sub, abs_neg,
    abs_of_nonneg dist_nonneg] at hx
  have hhalf : dist x x' / 2 < r := by linarith only [hx]
  exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hhalf).trans hrd

/-- A non-strict real GH bound against a subsingleton gives a diameter bound. -/
theorem dist_le_two_mul_of_ghEDist_le_of_subsingleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Subsingleton Y]
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ghEDist X Y ≤ ENNReal.ofReal δ) (x x' : X) :
    dist x x' ≤ 2 * δ := by
  have hh := (ENNReal.ofReal_le_ofReal_iff hδ).mp
    ((half_dist_le_ghEDist_of_subsingleton (Y := Y) x x').trans h)
  linarith only [hh]

/-- Uniform positive error budgets supply explicit slack even at exactly flat scales. -/
theorem exists_approximation_of_positive_budget
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (h : ghEDist X Y ≤ ENNReal.ofReal (ε * r)) :
    ∃ f : X → Y,
      (∀ x x', |dist (f x) (f x') - dist x x'| < 4 * ε * r) ∧
      (∀ y, ∃ x, dist (f x) y < 4 * ε * r) := by
  have he : 0 < ε * r := mul_pos hε hr
  obtain ⟨f, hf, hg⟩ := exists_approximation_of_ghEDist_le
    (show 0 < 2 * (ε * r) by linarith only [he])
    (show ε * r < 2 * (ε * r) by linarith only [he]) h
  have hscale : 2 * (2 * (ε * r)) = 4 * ε * r := by ring
  exact ⟨f, fun x x' => by simpa only [hscale] using hf x x',
    fun y => by simpa only [hscale] using hg y⟩

/-- The zero-dimensional flatness condition forces the protected half-ball
at its center to be a singleton. This uses no completeness or compactness. -/
theorem ball_half_eq_singleton_of_zero_dimensional_flatness
    {Z : Type*} [MetricSpace Z] (z₀ : Z)
    (h : ∀ r : ℝ, 0 < r → r < 1 →
      ghEDist (Metric.ball z₀ r)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r) ≤ ENNReal.ofReal (r / 8)) :
    Metric.ball z₀ (1 / 2) = {z₀} := by
  apply subset_antisymm
  · intro y hy
    apply mem_singleton_iff.mpr
    by_contra hne
    let s := dist y z₀
    have hs : 0 < s := dist_pos.mpr hne
    have hslt : s < 1 / 2 := hy
    have hr : 0 < 2 * s := by linarith only [hs]
    have hr1 : 2 * s < 1 := by linarith only [hslt]
    let a : Metric.ball z₀ (2 * s) := ⟨z₀, mem_ball_self hr⟩
    let b : Metric.ball z₀ (2 * s) := ⟨y, by
      change s < 2 * s
      linarith only [hs]⟩
    have hbound := dist_le_two_mul_of_ghEDist_le_of_subsingleton
      (Y := Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) (2 * s))
      (show 0 ≤ (2 * s) / 8 by linarith only [hs]) (h (2 * s) hr hr1) b a
    change s ≤ 2 * ((2 * s) / 8) at hbound
    linarith only [hbound, hs]
  · rintro y rfl
    exact mem_ball_self (by norm_num)

/-- Concrete refutation of the non-strict-to-strict endpoint in source
Theorem 4.14(1), at δ=1. Density is not needed for the obstruction. -/
theorem not_strict_approximation_at_gh_endpoint :
    ghEDist ({-1, 1} : Set ℝ) ({0} : Set ℝ) ≤ 1 ∧
      ¬ ∃ f : ({-1, 1} : Set ℝ) → ({0} : Set ℝ),
        ∀ x y, |dist (f x) (f y) - dist x y| < 2 := by
  constructor
  · have hh : Metric.hausdorffEDist
        (range (Subtype.val : ({-1, 1} : Set ℝ) → ℝ))
        (range (Subtype.val : ({0} : Set ℝ) → ℝ)) ≤ 1 := by
      rw [Subtype.range_val, Subtype.range_val]
      apply Metric.hausdorffEDist_le_of_mem_edist
      · intro x hx
        refine ⟨0, mem_singleton 0, ?_⟩
        rcases mem_insert_iff.mp hx with rfl | hx
        · norm_num [edist_dist, Real.dist_eq]
        · have hx1 : x = 1 := mem_singleton_iff.mp hx
          rw [hx1]
          norm_num [edist_dist, Real.dist_eq]
      · intro x hx
        have hx0 : x = 0 := mem_singleton_iff.mp hx
        subst x
        refine ⟨1, by simp only [mem_insert_iff, mem_singleton_iff, or_true], ?_⟩
        norm_num [edist_dist, Real.dist_eq]
    rw [ghEDist_source_formula]
    refine (sInf_le ?_).trans hh
    exact ⟨ℝ, inferInstance, Subtype.val, Subtype.val,
      isometry_subtype_coe, isometry_subtype_coe,
      hausdorffEDist_eq_iInf_strict_dist _ _⟩
  · rintro ⟨f, hf⟩
    let x : ({-1, 1} : Set ℝ) := ⟨-1, by simp only [mem_insert_iff, true_or]⟩
    let y : ({-1, 1} : Set ℝ) := ⟨1, by simp only [mem_insert_iff, mem_singleton_iff, or_true]⟩
    have hxy : dist x y = 2 := by
      change dist (-1 : ℝ) 1 = 2
      norm_num [Real.dist_eq]
    have hh := hf x y
    rw [Subsingleton.elim (f x) (f y), dist_self, hxy] at hh
    norm_num at hh

end ReifenbergCheegerColding
