module

public import ReifenbergCheegerColding.Local.RefinedCover
import Mathlib.Tactic.Linarith

public section
open Set Metric
open scoped ENNReal
universe u
namespace ReifenbergCheegerColding

/-- The packing estimate used in Proposition 5.4, restricted to the exact
root-local region. The radius `200 * h` is required to be strictly below one.
Ten internal refinements bound every `h / 2`-separated subset in that ball;
no global flatness, completeness, or ambient properness is required. -/
theorem exists_uniform_local_packing_bound (n : ℕ) :
    ∃ N : ℕ, ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ),
      0 < ε → ε ≤ 1 / 16 →
      (∀ z ∈ Metric.ball z₀ 1, ∀ r : ℝ, 0 < r → r < 1 →
        ghEDist (Metric.ball z r)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
            ≤ ENNReal.ofReal (ε * r)) →
      ∀ S : Set Z, S ⊆ Metric.ball z₀ 1 →
      ∀ z ∈ Metric.ball z₀ 1, ∀ h : ℝ, 0 < h → 200 * h < 1 →
      S ⊆ Metric.ball z (200 * h) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → h / 2 ≤ dist x y) →
        S.Finite ∧ S.ncard ≤ N := by
  classical
  obtain ⟨M, hM⟩ := exists_uniform_iterated_cover_of_local_flatness.{u} n
  refine ⟨M ^ 10, ?_⟩
  intro Z _ z₀ ε hε hεsmall hflat S hS z hz h hh hscale hSr hsep
  have hr : 0 < 200 * h := mul_pos (by norm_num) hh
  obtain ⟨T, hTS, hTfin, hTcard, hTcover⟩ :=
    hM Z z₀ ε hε hεsmall hflat S hS z hz (200 * h) hr hscale hSr 9
  have hsmall : (200 * h) * (1 / 2 : ℝ) ^ 10 < h / 2 := by
    norm_num
    linarith only [hh]
  have hST : S ⊆ T := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hTcover x hx
    have heq : x = y := by
      by_contra hne
      exact (not_lt_of_ge (hsep x hx y (hTS hy) hne)) (hxy.trans hsmall)
    exact heq.symm ▸ hy
  exact ⟨hTfin.subset hST, (Set.ncard_le_ncard hST hTfin).trans hTcard⟩

end ReifenbergCheegerColding
