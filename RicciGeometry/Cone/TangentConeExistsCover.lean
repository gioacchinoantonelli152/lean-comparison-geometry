module

public import RicciGeometry.Comparison.LimitMeasureBGBounds
public import RicciGeometry.Comparison.LimitMeasureBGModel
public import RicciGeometry.Comparison.LimitVolumeBoundsCover

/-!
# Scale-free covering numbers for a space with a Bishop–Gromov measure

* `card_le_of_separated_scaled` — the packing bound of `card_le_of_separated` with a free radius
  `ρ` in place of `1`;
* `exists_cover_count` — if `ν` is an `IsBGMeasure`, the ball `B̄_{R r}(x')` is covered by at
  most `N R θ` closed balls of radius `θ r`, with `N` independent of `r ∈ (0, 1]`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

namespace RicciGeometry

open IntermediateCurvature

section Abstract

variable {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- **Packing with a free radius `ρ`** (scaled form of `card_le_of_separated`). -/
theorem card_le_of_separated_scaled (m : Measure A) (base : A) {n : ℕ} {R c U s ρ : ℝ}
    (hU : 0 ≤ U) (hup : m (ball base (R + ρ)) ≤ ENNReal.ofReal U)
    (hlow : ∀ a ∈ closedBall base R, ∀ t : ℝ, 0 < t → t ≤ ρ →
      ENNReal.ofReal (c * t ^ n) ≤ m (ball a t))
    (F : Finset A) (hF : ↑F ⊆ closedBall base R) (hs : 0 < s) (hsρ : s ≤ ρ)
    (hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * s < dist a b) :
    (F.card : ℝ) * (c * s ^ n) ≤ U := by
  have hdisj : (↑F : Set A).PairwiseDisjoint fun a ↦ ball a s := fun a ha b hb hab ↦
    ball_disjoint_ball (by linarith [hsep a ha b hb hab])
  have hsum : F.card • ENNReal.ofReal (c * s ^ n) ≤ ∑ a ∈ F, m (ball a s) :=
    Finset.card_nsmul_le_sum _ _ _ fun a ha ↦ hlow a (hF ha) s hs hsρ
  rw [← measure_biUnion_finset hdisj fun a _ ↦ measurableSet_ball] at hsum
  have hsub : (⋃ a ∈ F, ball a s) ⊆ ball base (R + ρ) := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
    have h1 := mem_closedBall.1 (hF ha)
    rw [mem_ball] at hya ⊢
    have := dist_triangle y a base
    linarith
  have h := hsum.trans ((measure_mono hsub).trans hup)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hU] at h
  exact h

end Abstract

section Count

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Covering numbers independent of the scale.** For an `IsBGMeasure`, `n ≥ 1`, any centre
`x'` and `R, θ > 0` there is `N` such that for every `r ∈ (0, 1]` the ball `B̄_{R r}(x')` is
covered by at most `N` closed balls of radius `θ r`. -/
theorem exists_cover_count {n : ℕ} (hn : 1 ≤ n) {ν : Measure X} {x : X} (hν : IsBGMeasure n ν x)
    (x' : X) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ S : Finset X, closedBall x' (R * r) ⊆ ⋃ y ∈ S, closedBall y (θ * r) ∧ S.card ≤ N := by
  classical
  set θ' : ℝ := min θ 1 with hθ'
  have hθ'0 : 0 < θ' := lt_min hθ one_pos
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  obtain ⟨c, hc, hlow⟩ := hν.lower_ball (dist x x' + R)
  set L : ℝ := -lvbK n * (R + 1) ^ 2 with hL
  have hω : 0 < unitBallVolume n := unitBallVolume_pos (Nat.cast_nonneg n)
  set C0 : ℝ := Real.cosh √L ^ (n - 1) * unitBallVolume n with hC0
  have hC0pos : 0 < C0 := mul_pos (pow_pos (Real.cosh_pos _) _) hω
  set K : ℝ := C0 * (R + 1) ^ n / (c * (θ' / 2) ^ n) with hK
  refine ⟨⌈K⌉₊, fun r hr hr1 ↦ ?_⟩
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
  have hup : ν (ball x' (R * r + r)) ≤ ENNReal.ofReal (C0 * ((R + 1) * r) ^ n) := by
    refine (hν.ball_le x' _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : R * r + r = (R + 1) * r := by ring
    rw [this]
    exact hvol
  have hlow' : ∀ a ∈ closedBall x' (R * r), ∀ t : ℝ, 0 < t → t ≤ r →
      ENNReal.ofReal (c * t ^ n) ≤ ν (ball a t) := by
    intro a ha t ht htr
    refine hlow a ?_ t ht (htr.trans hr1)
    have h1 := mem_closedBall.1 ha
    have h2 : R * r ≤ R := by nlinarith
    linarith [dist_triangle x x' a, dist_comm a x']
  have hmain : ∀ F : Finset X, ↑F ⊆ closedBall x' (R * r) →
      (∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → θ' * r < dist y y') → (F.card : ℝ) ≤ K := by
    intro F hF hsep
    have key := card_le_of_separated_scaled ν x' (n := n) (R := R * r) (c := c)
      (U := C0 * ((R + 1) * r) ^ n) (s := θ' * r / 2) (ρ := r) (by positivity) hup hlow' F hF
      (by positivity) (by nlinarith [hθ'0, min_le_right θ 1])
      (fun a ha b hb hab ↦ by linarith [hsep a ha b hb hab])
    have hrn : 0 < r ^ n := pow_pos hr n
    have hcpos : 0 < c * (θ' / 2) ^ n := by positivity
    rw [hK, le_div_iff₀ hcpos]
    have e1 : (F.card : ℝ) * (c * (θ' * r / 2) ^ n) =
        (F.card : ℝ) * (c * (θ' / 2) ^ n) * r ^ n := by
      rw [show θ' * r / 2 = θ' / 2 * r by ring, mul_pow]; ring
    have e2 : C0 * ((R + 1) * r) ^ n = C0 * (R + 1) ^ n * r ^ n := by rw [mul_pow]; ring
    rw [e1, e2] at key
    exact le_of_mul_le_mul_right key hrn
  obtain ⟨S, -, hcov, hcard⟩ := exists_finset_separated_cover (closedBall x' (R * r))
    (ε := θ' * r) (by positivity) K hmain
  refine ⟨S, fun y hy ↦ ?_, by exact_mod_cast hcard.trans (Nat.le_ceil K)⟩
  obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 (hcov hy)
  exact mem_iUnion₂.2 ⟨w, hw, closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right hθ'θ hr.le) hyw⟩

end Count

end RicciGeometry
