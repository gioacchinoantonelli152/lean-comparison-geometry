module

public import RicciGeometry.Cone.TangentConeExistsCover

/-!
# Packing bound with explicit dependence on the separation

`IsBGMeasure.card_mul_pow_le` — for an `IsBGMeasure`, a `2 θ r`-separated finite subset of
`B̄_{R r}(x)` (`0 < r ≤ 1`, `0 < θ ≤ 1`) has `card · θⁿ ≤ K`, with `K` independent of `r` and `θ`.
(`exists_cover_count` hides the dependence of the covering number on `θ`.)
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

namespace RicciGeometry

open IntermediateCurvature

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Packing with explicit `θ`-dependence.** -/
theorem IsBGMeasure.card_mul_pow_le {n : ℕ} (hn : 1 ≤ n) {ν : Measure X} {x₀ : X}
    (hν : IsBGMeasure n ν x₀) (x : X) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ F : Finset X,
      ↑F ⊆ closedBall x (R * r) → (∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * θ * r < dist a b) →
      (F.card : ℝ) * θ ^ n ≤ K := by
  obtain ⟨c, hc, hlow⟩ := hν.lower_ball (dist x₀ x + R)
  set L : ℝ := -lvbK n * (R + 1) ^ 2 with hL
  have hω : 0 < unitBallVolume n := unitBallVolume_pos (Nat.cast_nonneg n)
  set C0 : ℝ := Real.cosh √L ^ (n - 1) * unitBallVolume n with hC0
  have hC0pos : 0 < C0 := mul_pos (pow_pos (Real.cosh_pos _) _) hω
  refine ⟨C0 * (R + 1) ^ n / c, fun r hr hr1 θ hθ hθ1 F hF hsep ↦ ?_⟩
  have hρ : 0 < (R + 1) * r := by positivity
  have hvol : volModel n (lvbK n) ((R + 1) * r) ≤ C0 * ((R + 1) * r) ^ n := by
    have h1 := volModel_le_mul_volModel_zero (n := n) (κ := lvbK n) (r := (R + 1) * r) (L := L)
      (lvbK_nonpos hn) hρ.le (by
        rw [hL]
        have h0 : 0 ≤ -lvbK n := neg_nonneg.2 (lvbK_nonpos hn)
        have : ((R + 1) * r) ^ 2 ≤ (R + 1) ^ 2 := by
          gcongr
          nlinarith
        exact mul_le_mul_of_nonneg_left this h0)
    rw [volModel_zero_curv_eq hn] at h1
    calc _ ≤ _ := h1
      _ = _ := by rw [hC0]; ring
  have hup : ν (ball x (R * r + r)) ≤ ENNReal.ofReal (C0 * ((R + 1) * r) ^ n) := by
    refine (hν.ball_le x _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : R * r + r = (R + 1) * r := by ring
    rw [this]
    exact hvol
  have hlow' : ∀ a ∈ closedBall x (R * r), ∀ t : ℝ, 0 < t → t ≤ r →
      ENNReal.ofReal (c * t ^ n) ≤ ν (ball a t) := by
    intro a ha t ht htr
    refine hlow a ?_ t ht (htr.trans hr1)
    have h1 := mem_closedBall.1 ha
    have h2 : R * r ≤ R := by nlinarith
    linarith [dist_triangle x₀ x a, dist_comm a x]
  have key := card_le_of_separated_scaled ν x (n := n) (R := R * r) (c := c)
    (U := C0 * ((R + 1) * r) ^ n) (s := θ * r) (ρ := r) (by positivity) hup hlow' F hF
    (by positivity) (by nlinarith)
    (fun a ha b hb hab ↦ by linarith [hsep a ha b hb hab])
  have hrn : 0 < r ^ n := pow_pos hr n
  rw [le_div_iff₀ hc]
  have e1 : (F.card : ℝ) * (c * (θ * r) ^ n) = (F.card : ℝ) * θ ^ n * c * r ^ n := by
    rw [mul_pow]; ring
  have e2 : C0 * ((R + 1) * r) ^ n = C0 * (R + 1) ^ n * r ^ n := by rw [mul_pow]; ring
  rw [e1, e2] at key
  exact le_of_mul_le_mul_right key hrn

end RicciGeometry
