module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

public section

open Set Metric

namespace ReifenbergCheegerColding

/-- Lower an exponent on a bounded nonnegative real interval. -/
theorem rpow_le_bound_mul_rpow {t D a β : ℝ}
    (ht : 0 ≤ t) (htD : t ≤ D) (hβ : 0 ≤ β) (hβa : β ≤ a) :
    t ^ a ≤ D ^ (a - β) * t ^ β := by
  calc
    t ^ a = t ^ (a - β) * t ^ β := by
      rw [← Real.rpow_add_of_nonneg ht (sub_nonneg.mpr hβa) hβ,
        sub_add_cancel]
    _ ≤ D ^ (a - β) * t ^ β :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ht htD (sub_nonneg.mpr hβa))
        (Real.rpow_nonneg ht _)

/-- Two positive Hölder exponents on a bounded domain can be replaced by one
common exponent strictly between zero and one. The forward estimate supplies
the bounded image needed to lower the inverse exponent. -/
theorem exists_common_holder_exponent
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [BoundedSpace X]
    {f : X → Y} {a b H K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hf : ∀ x y, dist (f x) (f y) ≤ H * dist x y ^ a)
    (hg : ∀ x y, dist x y ≤ K * dist (f x) (f y) ^ b) :
    ∃ β H' K' : ℝ, 0 < β ∧ β < 1 ∧ 0 < H' ∧ 0 < K' ∧
      (∀ x y, dist (f x) (f y) ≤ H' * dist x y ^ β) ∧
      (∀ x y, dist x y ≤ K' * dist (f x) (f y) ^ β) := by
  let β : ℝ := min (1 / 2) (min a b)
  have hβ : 0 < β := lt_min (by norm_num) (lt_min ha hb)
  have hβa : β ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hβb : β ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have hβ1 : β < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let D : ℝ := Metric.diam (univ : Set X) + 1
  have hD : 0 < D := by
    dsimp [D]
    linarith only [Metric.diam_nonneg (s := (univ : Set X))]
  have hbound : ∀ x y : X, dist x y ≤ D := by
    intro x y
    have hdiam := Metric.dist_le_diam_of_mem
      (Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X))
      (mem_univ x) (mem_univ y)
    exact hdiam.trans (le_add_of_nonneg_right zero_le_one)
  let E : ℝ := H * D ^ a + 1
  have hE : 0 < E :=
    add_pos_of_nonneg_of_pos (mul_nonneg hH (Real.rpow_nonneg hD.le _)) zero_lt_one
  have hbound' : ∀ x y : X, dist (f x) (f y) ≤ E := by
    intro x y
    calc
      dist (f x) (f y) ≤ H * dist x y ^ a := hf x y
      _ ≤ H * D ^ a := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hbound x y) ha.le) hH
      _ ≤ E := le_add_of_nonneg_right zero_le_one
  let H' := H * D ^ (a - β) + 1
  let K' := K * E ^ (b - β) + 1
  refine ⟨β, H', K', hβ, hβ1, ?_, ?_, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg hH (Real.rpow_nonneg hD.le _)) zero_lt_one
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg hK (Real.rpow_nonneg hE.le _)) zero_lt_one
  · intro x y
    calc
      dist (f x) (f y) ≤ H * dist x y ^ a := hf x y
      _ ≤ H * (D ^ (a - β) * dist x y ^ β) :=
        mul_le_mul_of_nonneg_left
          (rpow_le_bound_mul_rpow dist_nonneg (hbound x y) hβ.le hβa) hH
      _ = (H * D ^ (a - β)) * dist x y ^ β := (mul_assoc _ _ _).symm
      _ ≤ H' * dist x y ^ β := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg dist_nonneg _)
  · intro x y
    calc
      dist x y ≤ K * dist (f x) (f y) ^ b := hg x y
      _ ≤ K * (E ^ (b - β) * dist (f x) (f y) ^ β) :=
        mul_le_mul_of_nonneg_left
          (rpow_le_bound_mul_rpow dist_nonneg (hbound' x y) hβ.le hβb) hK
      _ = (K * E ^ (b - β)) * dist (f x) (f y) ^ β := (mul_assoc _ _ _).symm
      _ ≤ K' * dist (f x) (f y) ^ β := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg dist_nonneg _)

/-- Exact equivalence of the two-exponent and common-exponent metric
formulations on a bounded domain. -/
theorem exists_holder_exponents_iff_exists_common
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [BoundedSpace X]
    (f : X → Y) :
    (∃ a b H K : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ H ∧ 0 ≤ K ∧
      (∀ x y, dist (f x) (f y) ≤ H * dist x y ^ a) ∧
      (∀ x y, dist x y ≤ K * dist (f x) (f y) ^ b)) ↔
    (∃ β H K : ℝ, 0 < β ∧ β < 1 ∧ 0 < H ∧ 0 < K ∧
      (∀ x y, dist (f x) (f y) ≤ H * dist x y ^ β) ∧
      (∀ x y, dist x y ≤ K * dist (f x) (f y) ^ β)) := by
  constructor
  · rintro ⟨a, b, H, K, ha, hb, hH, hK, hf, hg⟩
    exact exists_common_holder_exponent ha hb hH hK hf hg
  · rintro ⟨β, H, K, hβ, _hβ1, hH, hK, hf, hg⟩
    exact ⟨β, β, H, K, hβ, hβ, hH.le, hK.le, hf, hg⟩

end ReifenbergCheegerColding
