module

public import ReifenbergCheegerColding.Local.Cover
public import ReifenbergCheegerColding.Local.Packing
public import ReifenbergCheegerColding.Metric.SeparatedNet
public import ReifenbergCheegerColding.Local.FiniteColoring
import Mathlib.Tactic.Linarith

public section
open Set Metric
open scoped ENNReal
universe u
namespace ReifenbergCheegerColding

/-- Protected balls admit finite separated nets with dimension-uniformly many
colors, each color class separated at the larger scale 200h. -/
theorem exists_uniform_colored_net_of_local_flatness (n : ℕ) :
    ∃ N : ℕ, ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ),
      0 < ε → ε ≤ 1 / 16 →
      (∀ z ∈ Metric.ball z₀ 1, ∀ r : ℝ, 0 < r → r < 1 →
        ghEDist (Metric.ball z r)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
            ≤ ENNReal.ofReal (ε * r)) →
      ∀ R h θ : ℝ, 0 ≤ R → R < 1 → 0 < h → 200 * h < 1 → 1 / 2 ≤ θ → θ ≤ 1 →
        ∃ T : Set Z, T ⊆ Metric.closedBall z₀ R ∧ T.Finite ∧
          T.Pairwise (fun x y => θ * h ≤ dist x y) ∧
          (∀ x ∈ Metric.closedBall z₀ R, ∃ y ∈ T, dist x y < θ * h) ∧
          ∃ c : T → Fin N, ∀ x y : T, x ≠ y → c x = c y →
            200 * h ≤ dist (x : Z) (y : Z) := by
  classical
  obtain ⟨M, hM⟩ := exists_uniform_local_packing_bound.{u} n
  refine ⟨M + 1, ?_⟩
  intro Z _ z₀ ε hε hεsmall hflat R h θ hR₀ hR₁ hh hscale hθ _hθ₁
  have hθpos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ
  have htb := totallyBounded_closedBall_of_local_flatness n z₀ hε hεsmall hR₀ hR₁ hflat
  obtain ⟨T, hTR, hTfin, hsep, hcover⟩ :=
    exists_finite_separated_net (Metric.closedBall z₀ R) htb (θ * h) (mul_pos hθpos hh)
  have hTregion : T ⊆ Metric.ball z₀ 1 := fun x hx =>
    (Metric.mem_closedBall.mp (hTR hx)).trans_lt hR₁
  have hhalf : h / 2 ≤ θ * h := by
    have hm := mul_le_mul_of_nonneg_right hθ hh.le
    linarith only [hm]
  have hcard : ∀ x ∈ T, {y | y ∈ T ∧ y ≠ x ∧ dist x y < 200 * h}.ncard ≤ M := by
    intro x hx
    let S : Set Z := {y | y ∈ T ∧ y ≠ x ∧ dist x y < 200 * h}
    have hSsub : S ⊆ T := fun _ hy => hy.1
    have hSball : S ⊆ Metric.ball x (200 * h) := by
      intro y hy
      exact Metric.mem_ball.mpr (by simpa only [dist_comm] using hy.2.2)
    exact (hM Z z₀ ε hε hεsmall hflat S (hSsub.trans hTregion)
      x (hTregion hx) h hh hscale hSball
      (fun a ha b hb hab => hhalf.trans (hsep (hSsub ha) (hSsub hb) hab))).2
  obtain ⟨c, hc⟩ := exists_finite_coloring_of_local_card_bound T hTfin
    (fun x y => dist x y < 200 * h) (fun {x y} hxy => by simpa only [dist_comm] using hxy) M hcard
  refine ⟨T, hTR, hTfin, hsep, hcover, fun x => c x, ?_⟩
  intro x y hxy hsame
  by_contra! hnear
  have hne : (x : Z) ≠ (y : Z) := fun heq => hxy (Subtype.ext heq)
  exact hc x x.property y y.property hne hnear hsame

end ReifenbergCheegerColding
