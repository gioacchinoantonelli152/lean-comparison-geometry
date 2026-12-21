--
module

public import ReifenbergCheegerColding.Local.Reifenberg

@[expose] public section

open Set Metric
open scoped ENNReal

universe u v w

namespace ReifenbergCheegerColding

theorem gigliViolo_theorem_1_2 (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (Z : Type u) [MetricSpace Z] [CompleteSpace Z] (z₀ : Z),
        (∀ (z : Z), z ∈ Metric.ball z₀ 1 → ∀ (r : ℝ),
          0 < r → r < 1 →
          (ghEDist (Metric.ball z r)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) ≤ ENNReal.ofReal (ε * r)) →
        ∃ (F : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 → Z)
          (β H K : ℝ),
          0 < β ∧ β < 1 ∧ 0 < H ∧ 0 < K ∧ Function.Injective F ∧
          (∀ x y, dist (F x) (F y) ≤ H * dist x y ^ β) ∧
          (∀ x y, dist x y ≤ K * dist (F x) (F y) ^ β) ∧
          Metric.ball z₀ (1 / 2) ⊆ range F :=
--
by exact ReifenbergCheegerColding.gigliViolo_theorem_1_2_proof n
--
--
end ReifenbergCheegerColding
--
