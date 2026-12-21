module

public import ReifenbergCheegerColding.Metric.ImageBallSeparation
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Set Metric
namespace ReifenbergCheegerColding

/-- The two image-ball intersections in local cocycle repair are bounded/open
and quantitatively separated. This geometric support lemma does not assume
that the smaller intersection is nonempty. -/
theorem image_ball_inter_local_domains
    {E : Type*} [MetricSpace E] (F : E ≃ₜ E) (S : E ≃ᵢ E)
    (o : E) (P r t ε : ℝ) (hP : 2 ≤ P) (hr : 2 ≤ r)
    (ht : 0 < t) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / (16 * P))
    (hclose : ∀ z, dist (F z) (S z) ≤ 2 * ε * t) :
    Bornology.IsBounded
      (F '' ball o ((1 - 1 / (2 * P)) * r * t) ∩
        ball o ((1 - 1 / (2 * P)) * r * t)) ∧
    IsOpen (F '' ball o (r * t) ∩ ball o (r * t)) ∧
    (∀ x ∈ closure
      (F '' ball o ((1 - 1 / (2 * P)) * r * t) ∩
        ball o ((1 - 1 / (2 * P)) * r * t)),
      ∀ y ∉ (F '' ball o (r * t) ∩ ball o (r * t)),
        (1 / (2 * P)) * t ≤ dist x y) := by
  refine ⟨isBounded_ball.subset inter_subset_right,
    (F.isOpenMap _ isOpen_ball).inter isOpen_ball, ?_⟩
  have hPpos : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have h2P : 0 < 2 * P := mul_pos (by norm_num) hPpos
  have h16P : 0 < 16 * P := mul_pos (by norm_num) hPpos
  have heP : ε * (16 * P) ≤ 1 := (le_div_iff₀ h16P).mp hsmall
  have hεP : 8 * P * ε ≤ 1 := by nlinarith only [heP, hε, hPpos]
  have hcoef : 1 / (2 * P) ≤ r / (2 * P) - 4 * ε := by
    apply (le_sub_iff_add_le).mpr
    apply (le_div_iff₀ h2P).mpr
    have heq : (1 / (2 * P) + 4 * ε) * (2 * P) = 1 + 8 * P * ε := by
      rw [add_mul, div_mul_cancel₀ _ h2P.ne']
      ring
    rw [heq]
    linarith only [hεP, hr]
  have hgap : (1 / (2 * P)) * t ≤
      r * t - (1 - 1 / (2 * P)) * r * t - 2 * (2 * ε * t) := by
    calc
      _ ≤ (r / (2 * P) - 4 * ε) * t := mul_le_mul_of_nonneg_right hcoef ht.le
      _ = _ := by ring
  intro x hx y hy
  exact hgap.trans (image_ball_inter_separation_of_dist_le F S o
    ((1 - 1 / (2 * P)) * r * t) (r * t) (2 * ε * t)
    (mul_nonneg (mul_nonneg (by norm_num) hε) ht.le) hclose x hx y hy)

end ReifenbergCheegerColding
