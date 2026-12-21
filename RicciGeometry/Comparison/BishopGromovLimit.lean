module

public import RicciGeometry.Measure.SmallBalls
public import RicciGeometry.Comparison.BishopGromovFull

/-!
# Bishop–Gromov: the limit `Vol(B_r(p)) / v(n,k,r) → 1` as `r → 0` (lecture notes, Thm 8.5(iii))

Lecture notes, Theorem 8.5(iii), p. 46: `r ↦ Vol(B_r(p)) / v(n,k,r)` is non-increasing on
`(0, T_k)` and tends to `1` as `r → 0`. The monotonicity is
`antitoneOn_measure_eball_div_volModel_of_ricciGE` (`BishopGromovFull`); this file adds the limit.

* `tendsto_measure_eball_div_volModel`: `μ(B_r(p)) / volModel n k r → 1` as `r → 0⁺`, for every
  Riemannian volume `μ`, `n ≥ 1` and `k ∈ ℝ`; no curvature bound, completeness or connectedness is
  needed (it is Proposition 6.4(1) combined with `volModel n k r / (ω_n rⁿ) → 1`);
* `antitoneOn_and_tendsto_measure_eball_div_volModel_of_ricciGE`: Theorem 8.5(iii) with both
  claims, under the hypotheses of the monotonicity statement;
* supporting: `sphereArea_eq_mul_unitBallVolume` (`sphereArea n = n ω_n`), `exists_sn_bounds`,
  `exists_volModel_bounds`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `sphereArea n = n ω_n` (`n ≥ 1`). -/
theorem sphereArea_eq_mul_unitBallVolume {n : ℕ} (hn : 0 < n) :
    sphereArea n = n * unitBallVolume n := by
  rw [sphereArea, volume_ball_eq_unitBallVolume hn 0 zero_le_one, one_pow, mul_one,
    ENNReal.toReal_ofReal (unitBallVolume_pos (Nat.cast_nonneg n)).le]

/-- Near `0`, `(1 - δ) t ≤ sn_k(t) ≤ (1 + δ) t` for `t ≥ 0`. -/
theorem exists_sn_bounds (k : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ > 0, ∀ t ∈ Icc 0 t₀, (1 - δ) * t ≤ sn k t ∧ sn k t ≤ (1 + δ) * t := by
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), sn k t / t ∈ Ioo (1 - δ) (1 + δ) :=
    ((tendsto_sn_div_self k).mono_left (nhdsWithin_mono _ fun t ht ↦ ne_of_gt ht)).eventually
      (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨t₁, ht₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h'
  refine ⟨t₁ / 2, by have : (0 : ℝ) < t₁ := ht₁; positivity, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | htpos
  · simp
  have hmem := hsub ⟨htpos, by linarith [ht.2, show (0 : ℝ) < t₁ from ht₁]⟩
  simp only [mem_ofPred_eq, mem_Ioo] at hmem
  rw [lt_div_iff₀ htpos, div_lt_iff₀ htpos] at hmem
  constructor <;> nlinarith [hmem.1, hmem.2]

/-- Near `0`, `(1 - δ)^{n-1} ω_n rⁿ ≤ v(n,k,r) ≤ (1 + δ)^{n-1} ω_n rⁿ`. -/
theorem exists_volModel_bounds {n : ℕ} (hn : 0 < n) (k : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ t₀ > 0, ∀ r ∈ Icc 0 t₀,
      (1 - δ) ^ (n - 1) * (unitBallVolume n * r ^ n) ≤ volModel n k r ∧
      volModel n k r ≤ (1 + δ) ^ (n - 1) * (unitBallVolume n * r ^ n) := by
  obtain ⟨t₀, ht₀, hb⟩ := exists_sn_bounds k hδ
  refine ⟨t₀, ht₀, fun r hr ↦ ?_⟩
  have hpow : ∫ t in (0 : ℝ)..r, t ^ (n - 1) = r ^ n / n := by
    simpa [sn_zero_curv] using integral_sn_zero_curv hn r
  have hint : ∀ a : ℝ, ∫ t in (0 : ℝ)..r, (a * t) ^ (n - 1) = a ^ (n - 1) * (r ^ n / n) := by
    intro a
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, hpow]
  have hsub : ∀ t ∈ Icc 0 r, t ∈ Icc 0 t₀ := fun t ht ↦ ⟨ht.1, ht.2.trans hr.2⟩
  have hlow : ∫ t in (0 : ℝ)..r, ((1 - δ) * t) ^ (n - 1) ≤ ∫ t in (0 : ℝ)..r, sn k t ^ (n - 1) :=
    intervalIntegral.integral_mono_on hr.1
      (((continuous_const.mul continuous_id).pow _).intervalIntegrable 0 r)
      (((continuous_sn k).pow _).intervalIntegrable 0 r) fun t ht ↦
        pow_le_pow_left₀ (mul_nonneg (by linarith) ht.1) (hb t (hsub t ht)).1 _
  have hup : ∫ t in (0 : ℝ)..r, sn k t ^ (n - 1) ≤ ∫ t in (0 : ℝ)..r, ((1 + δ) * t) ^ (n - 1) :=
    intervalIntegral.integral_mono_on hr.1
      (((continuous_sn k).pow _).intervalIntegrable 0 r)
      (((continuous_const.mul continuous_id).pow _).intervalIntegrable 0 r) fun t ht ↦
        pow_le_pow_left₀ ((mul_nonneg (by linarith) ht.1).trans (hb t (hsub t ht)).1)
          (hb t (hsub t ht)).2 _
  rw [hint] at hlow hup
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hA : 0 ≤ sphereArea n := by
    rw [sphereArea_eq_mul_unitBallVolume hn]
    exact mul_nonneg (Nat.cast_nonneg n) (unitBallVolume_pos (Nat.cast_nonneg n)).le
  constructor
  · calc (1 - δ) ^ (n - 1) * (unitBallVolume n * r ^ n)
        = sphereArea n * ((1 - δ) ^ (n - 1) * (r ^ n / n)) := by
          rw [sphereArea_eq_mul_unitBallVolume hn]; field_simp
      _ ≤ volModel n k r := mul_le_mul_of_nonneg_left hlow hA
  · calc volModel n k r ≤ sphereArea n * ((1 + δ) ^ (n - 1) * (r ^ n / n)) :=
          mul_le_mul_of_nonneg_left hup hA
      _ = (1 + δ) ^ (n - 1) * (unitBallVolume n * r ^ n) := by
          rw [sphereArea_eq_mul_unitBallVolume hn]; field_simp

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Theorem 8.5(iii), the limit** (p. 46): for a Riemannian volume `μ`, `n ≥ 1`,
`k ∈ ℝ` and `p ∈ M`, `μ(B_r(p)) / v(n,k,r) → 1` as `r → 0⁺` (open balls, `v = volModel`). No
curvature bound, completeness or connectedness is needed. -/
theorem tendsto_measure_eball_div_volModel (hn : 1 ≤ n) (k : ℝ) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) :
    Tendsto (fun r ↦ μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel n k r))
      (𝓝[>] 0) (𝓝 1) := by
  have hn0 : 0 < n := hn
  have hω : ∀ r : ℝ, 0 < r → 0 < unitBallVolume n * r ^ n := fun r hr ↦
    mul_pos (unitBallVolume_pos (Nat.cast_nonneg n)) (pow_pos hr n)
  refine tendsto_div_ofReal_of_bounds ?_ fun ε hε ↦ ?_
  · obtain ⟨t₀, ht₀, hb⟩ := exists_volModel_bounds hn0 k (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT ht₀] with r hr
    exact lt_of_lt_of_le (by have := hω r hr.1; positivity) (hb r ⟨hr.1.le, hr.2.le⟩).1
  have hF : ContinuousAt (fun s : ℝ ↦ (1 + s) / (1 - s) ^ (n - 1)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hG : ContinuousAt (fun s : ℝ ↦ (1 - s) / (1 + s) ^ (n - 1)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  obtain ⟨s, ⟨hs0, hs1⟩, hFs, hGs⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1)
    ((eventually_le_one_add_of_continuousAt hF (by norm_num) hε).and
      (eventually_one_sub_le_of_continuousAt hG (by norm_num) hε))).exists
  obtain ⟨t₀, ht₀, hb⟩ := exists_volModel_bounds hn0 k hs0 hs1
  filter_upwards [eventually_measure_eball_bounds hn0 hμ p hs0, Ioo_mem_nhdsGT ht₀]
    with r hr hrt
  obtain ⟨hV1, hV2⟩ := hb r ⟨hrt.1.le, hrt.2.le⟩
  set ω' := unitBallVolume n * r ^ n with hω'
  set V := volModel n k r with hV
  have hω'0 : 0 < ω' := hω r hrt.1
  have h1s : 0 < 1 - s := by linarith
  have hV0 : 0 ≤ V := le_trans (by positivity) hV1
  have hGnn : 0 ≤ (1 - s) / (1 + s) ^ (n - 1) := by positivity
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hr.1
    calc (1 - ε) * V ≤ (1 - s) / (1 + s) ^ (n - 1) * V := mul_le_mul_of_nonneg_right hGs hV0
      _ ≤ (1 - s) / (1 + s) ^ (n - 1) * ((1 + s) ^ (n - 1) * ω') :=
          mul_le_mul_of_nonneg_left hV2 hGnn
      _ = (1 - s) * ω' := by field_simp
  · refine hr.2.trans (ENNReal.ofReal_le_ofReal ?_)
    calc (1 + s) * ω' = (1 + s) / (1 - s) ^ (n - 1) * ((1 - s) ^ (n - 1) * ω') := by
          field_simp
      _ ≤ (1 + s) / (1 - s) ^ (n - 1) * V :=
          mul_le_mul_of_nonneg_left hV1 (by positivity)
      _ ≤ (1 + ε) * V := mul_le_mul_of_nonneg_right hFs hV0

/-- **Bishop–Gromov, Theorem 8.5(iii)** (p. 46), both claims: `n ≥ 1`, `k ∈ ℝ`, `M` complete (not
necessarily connected) with `Ric ≥ (n-1)k`, `μ` its Riemannian volume, `p ∈ M`. Then
`r ↦ μ(B_r(p)) / v(n,k,r)` is non-increasing on `(0, T_k)` and tends to `1` as `r → 0⁺`. -/
theorem antitoneOn_and_tendsto_measure_eball_div_volModel_of_ricciGE [CompleteSpace M]
    (hn : 1 ≤ n) {k : ℝ} (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) :
    AntitoneOn (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (volModel n k r)) {r | 0 < r ∧ (k ≤ 0 ∨ r < π / √k)} ∧
      Tendsto (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
        ENNReal.ofReal (volModel n k r)) (𝓝[>] 0) (𝓝 1) :=
  ⟨antitoneOn_measure_eball_div_volModel_of_ricciGE hn hRic hμ p,
    tendsto_measure_eball_div_volModel hn k hμ p⟩

end RicciGeometry
