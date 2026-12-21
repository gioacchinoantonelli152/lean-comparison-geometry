module

public import ReifenbergCheegerColding.Metric.GHSingleton

public section
open Set Metric
open scoped ENNReal
universe u
namespace ReifenbergCheegerColding

/-- The exact zero-dimensional case of the local metric Reifenberg theorem. -/
theorem gigliViolo_theorem_1_2_zero :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (Z : Type u) [MetricSpace Z] [CompleteSpace Z] (z₀ : Z),
        (∀ (z : Z), z ∈ Metric.ball z₀ 1 → ∀ (r : ℝ),
          0 < r → r < 1 →
          (ghEDist (Metric.ball z r)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r)) ≤ ENNReal.ofReal (ε * r)) →
        ∃ (F : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 → Z)
          (β H K : ℝ),
          0 < β ∧ β < 1 ∧ 0 < H ∧ 0 < K ∧ Function.Injective F ∧
          (∀ x y, dist (F x) (F y) ≤ H * dist x y ^ β) ∧
          (∀ x y, dist x y ≤ K * dist (F x) (F y) ^ β) ∧
          Metric.ball z₀ (1 / 2) ⊆ range F :=
by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro Z _ _ z₀ h
  have hball := ball_half_eq_singleton_of_zero_dimensional_flatness z₀
    (fun r hr hr1 => by
      simpa only [div_mul_eq_mul_div, one_mul] using
        h z₀ (mem_ball_self (by norm_num)) r hr hr1)
  refine ⟨fun _ => z₀, 1 / 2, 1, 1, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x y _
    exact Subsingleton.elim x y
  · intro x y
    rw [Subsingleton.elim x y, dist_self, dist_self]
    positivity
  · intro x y
    rw [Subsingleton.elim x y, dist_self, dist_self]
    positivity
  · intro z hz
    rw [hball, mem_singleton_iff] at hz
    subst z
    exact ⟨⟨0, mem_ball_self (by norm_num)⟩, rfl⟩

end ReifenbergCheegerColding
