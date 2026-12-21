module

public import RicciGeometry.Measure.Isodiametric
public import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Efficient finite ball covers of compact sets in `ℝⁿ`

For a compact `U ⊆ ℝⁿ` and `ε > 0` there is a finite family of open balls with centres in `U`,
radii in `(0, 2]`, covering `U`, whose total "volume" `Σ ω_n rⁿ` is at most `Lⁿ(U) + ε`
(Besicovitch covering by closed balls, a slight enlargement and compactness).
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal Topology

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `(1 + a)ⁿ` is as close to `1` as wanted for small `a > 0`. -/
theorem exists_pos_one_add_pow_lt (n : ℕ) {c : ℝ} (hc : 1 < c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (1 + a) ^ n < c := by
  have hcont : Continuous fun a : ℝ ↦ (1 + a) ^ n := by fun_prop
  have h0 : (fun a : ℝ ↦ (1 + a) ^ n) 0 < c := by simpa using hc
  have hev := hcont.continuousAt.eventually (gt_mem_nhds h0)
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (s / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, hsb ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) one_pos)]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- A finite cover of a compact set `U ⊆ ℝⁿ` by open balls centred in `U`, with radii in `(0, 2]`
and `ω_n Σ rⁿ ≤ Lⁿ(U) + ε`. -/
theorem exists_finite_ball_cover (n : ℕ) (hn : 0 < n) {U : Set (𝔼 n)} (hU : IsCompact U) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ((𝔼 n) × ℝ), (∀ p ∈ T, p.1 ∈ U ∧ 0 < p.2 ∧ p.2 ≤ 2) ∧
      U ⊆ ⋃ p ∈ T, ball p.1 p.2 ∧
      ENNReal.ofReal (∑ p ∈ T, unitBallVolume n * p.2 ^ n) ≤ volume U + ENNReal.ofReal ε := by
  have hfin : volume U < ⊤ := hU.measure_lt_top
  set V : ℝ := (volume U).toReal with hV
  have hVnn : 0 ≤ V := ENNReal.toReal_nonneg
  have hUV : volume U = ENNReal.ofReal V := (ENNReal.ofReal_toReal hfin.ne).symm
  obtain ⟨a, ha0, ha1, ha⟩ := exists_pos_one_add_pow_lt n
    (show 1 < (V + ε) / (V + ε / 2) by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨t, r, htc, htU, hrt, hcov, hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le (volume : Measure (𝔼 n))
      (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε) (fun _ ↦ Ioc (0 : ℝ) 1) U
      (fun x _ δ hδ ↦ by
        have h1 := lt_min hδ one_pos
        have h2 := min_le_left δ 1
        have h3 := min_le_right δ 1
        exact ⟨min δ 1 / 2, ⟨by positivity, by linarith⟩, by positivity, by linarith⟩)
  have hopen : ∀ x ∈ t, IsOpen (ball x ((1 + a) * r x)) := fun x _ ↦ isOpen_ball
  have hcov' : U ⊆ ⋃ x ∈ t, ball x ((1 + a) * r x) := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    refine mem_iUnion₂.2 ⟨x, hxt, ?_⟩
    have hr := hrt x hxt
    rw [mem_ball]
    have : dist y x ≤ r x := hyx
    nlinarith [hr.1]
  obtain ⟨b, hbt, hbfin, hbcov⟩ := hU.elim_finite_subcover_image hopen hcov'
  refine ⟨hbfin.toFinset.image fun x ↦ (x, (1 + a) * r x), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    have hxb := hbfin.mem_toFinset.1 hx
    have hr := hrt x (hbt hxb)
    refine ⟨htU (hbt hxb), by nlinarith [hr.1], by nlinarith [hr.2]⟩
  · intro y hy
    obtain ⟨x, hxb, hyx⟩ := mem_iUnion₂.1 (hbcov hy)
    refine mem_iUnion₂.2 ⟨(x, (1 + a) * r x), ?_, hyx⟩
    exact Finset.mem_image.2 ⟨x, hbfin.mem_toFinset.2 hxb, rfl⟩
  · classical
    rw [Finset.sum_image (by intro x _ y _ h; exact (Prod.mk.inj h).1)]
    set b' := hbfin.toFinset with hb'
    have hω : 0 ≤ unitBallVolume n := (unitBallVolume_pos (Nat.cast_nonneg n)).le
    have h1 : ∑ x ∈ b', unitBallVolume n * ((1 + a) * r x) ^ n =
        (1 + a) ^ n * ∑ x ∈ b', unitBallVolume n * r x ^ n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow]; ring
    have hbt' : ∀ x ∈ b', x ∈ t := fun x hx ↦ hbt (hbfin.mem_toFinset.1 hx)
    have hrpos : ∀ x ∈ b', 0 < r x := fun x hx ↦ (hrt x (hbt' x hx)).1
    have h2 : ENNReal.ofReal (∑ x ∈ b', unitBallVolume n * r x ^ n) ≤
        ENNReal.ofReal (V + ε / 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun x hx ↦ by have := hrpos x hx; positivity)]
      calc ∑ x ∈ b', ENNReal.ofReal (unitBallVolume n * r x ^ n)
          = ∑ x ∈ b', volume (closedBall x (r x)) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [volume_closedBall_eq_unitBallVolume hn, ENNReal.ofReal_mul hω,
              ENNReal.ofReal_pow (hrpos x hx).le, mul_comm]
        _ = ∑ x ∈ b'.subtype (· ∈ t), volume (closedBall (x : 𝔼 n) (r x)) :=
            (Finset.sum_subtype_of_mem (fun x ↦ volume (closedBall x (r x))) hbt').symm
        _ ≤ ∑' x : t, volume (closedBall (x : 𝔼 n) (r x)) := sum_le_tsum _
        _ ≤ volume U + ENNReal.ofReal (ε / 2) := hsum
        _ = ENNReal.ofReal (V + ε / 2) := by
            rw [hUV, ← ENNReal.ofReal_add hVnn (by positivity)]
    have h3 : ∑ x ∈ b', unitBallVolume n * r x ^ n ≤ V + ε / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    have hS : 0 ≤ ∑ x ∈ b', unitBallVolume n * r x ^ n :=
      Finset.sum_nonneg fun x hx ↦ by have := hrpos x hx; positivity
    rw [h1, hUV, ← ENNReal.ofReal_add hVnn hε.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc : (1 + a) ^ n * (V + ε / 2) ≤ V + ε := by
      have := (lt_div_iff₀ (show (0 : ℝ) < V + ε / 2 by positivity)).1 ha
      linarith
    calc (1 + a) ^ n * ∑ x ∈ b', unitBallVolume n * r x ^ n
        ≤ (1 + a) ^ n * (V + ε / 2) := by gcongr
      _ ≤ V + ε := hc

end RicciGeometry
