module

public import ReifenbergCheegerColding.Frozen.GHSourceFormula
public import ReifenbergCheegerColding.Local.LocalConstruction
public import ReifenbergCheegerColding.Local.PackageConclusion
public import ReifenbergCheegerColding.Local.ZeroDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Provider for Gigli–Violo Theorem 1.2 (`gigli_violo_theorem12_v1`): `n = 0` by
`gigliViolo_theorem_1_2_zero`; `n ≥ 1` by the package (`exists_package_of_flatness`) and the
consumer `gigliViolo_conclusion_of_A6Package`. -/

@[expose] public section

open Set Metric
open scoped ENNReal

universe u v w

namespace ReifenbergCheegerColding

/-- Root provider: exactly the statement of `gigliViolo_theorem_1_2`. -/
theorem gigliViolo_theorem_1_2_proof (n : ℕ) :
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
          Metric.ball z₀ (1 / 2) ⊆ range F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact gigliViolo_theorem_1_2_zero.{u}
  · obtain ⟨ε, hε, hmain⟩ := exists_package_of_flatness.{u} n (Nat.succ_le_of_lt hn)
    refine ⟨ε, hε, ?_⟩
    intro Z _ _ z₀ hflat
    obtain ⟨r, hr, C, c₁, c₂, ε', b, a, c₀, d, η, ρ₀, f, ρ, e, hpack⟩ := hmain Z z₀ hflat
    exact gigliViolo_conclusion_of_A6Package n z₀ r C c₁ c₂ ε' b a c₀ d η ρ₀ hr f ρ e hpack

end ReifenbergCheegerColding
