module

public import RicciGeometry.Comparison.BishopGromovLimit

/-!
# The flat model volume and continuity of `κ ↦ V(n, κ, r)` at `κ = 0`

Lecture notes, p. 100 ("Recall: `V(n, k, r)` denotes the volume of the geodesic ball of radius `r`
in the model with constant sectional curvature `k` and dimension `n`"). Convention:
`V(n, k, r) = IntermediateCurvature.volModel n k r` for `n ≥ 1`; and
`V(n, 0, r) := ω_n rⁿ` with `ω_n = unitBallVolume n`.

* `volModel_zero_curv_eq` — `V(n, 0, r) = ω_n rⁿ` for `n ≥ 1` (this agrees with `volModel`);
* `volModel_bounds_near_zero` — two-sided bounds
  `(1 − |κ| r²/6)^{n−1} V(n, 0, r) ≤ V(n, κ, r) ≤ cosh(√(|κ| r²))^{n−1} V(n, 0, r)` for
  `0 ≤ r`, `|κ| r² ≤ 1` (every `n`);
* `continuousAt_volModel_curv` — `κ ↦ V(n, κ, r)` is continuous at `κ = 0` (every `n`, `r ≥ 0`);
* `exists_volModel_lt_add` — for every `ε > 0` there is `η > 0` with
  `V(n, κ, r) < V(n, 0, r) + ε` whenever `|κ| < η`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real

namespace RicciGeometry

open IntermediateCurvature

/-- The convention `V(n, 0, r) = ω_n rⁿ` agrees with `volModel`: `V(n, 0, r) = ω_n rⁿ` for `n ≥ 1`. -/
theorem volModel_zero_curv_eq {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    volModel n 0 r = unitBallVolume n * r ^ n := by
  have hn0 : 0 < n := hn
  rw [volModel_zero_curv hn0, sphereArea_eq_mul_unitBallVolume hn0]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  field_simp

/-- Positive curvature: `t (1 − κ r²/6) ≤ sn_κ(t) ≤ t` for `0 ≤ t ≤ r`, `0 < κ`, `κ r² ≤ 1`. -/
theorem sn_bounds_of_pos {κ r t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (htr : t ≤ r) :
    t * (1 - κ * r ^ 2 / 6) ≤ sn κ t ∧ sn κ t ≤ t := by
  have hs : 0 < √κ := Real.sqrt_pos.2 hκ
  rw [sn_of_pos hκ]
  simp only
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  have hx : 0 < √κ * t := mul_pos hs htpos
  constructor
  · rw [le_div_iff₀ hs]
    have h1 := Real.sin_gt_sub_cube hx
    have hsq : √κ ^ 2 = κ := Real.sq_sqrt hκ.le
    have hcube : (√κ * t) ^ 3 = κ * t ^ 2 * (√κ * t) := by
      rw [show (√κ * t) ^ 3 = √κ ^ 2 * t ^ 2 * (√κ * t) by ring, hsq]
    have ht2 : κ * t ^ 2 ≤ κ * r ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htr 2) hκ.le
    have : t * (1 - κ * r ^ 2 / 6) * √κ ≤ √κ * t - (√κ * t) ^ 3 / 6 := by
      rw [hcube]
      nlinarith [mul_le_mul_of_nonneg_left ht2 (mul_pos hs htpos).le]
    linarith
  · rw [div_le_iff₀ hs]
    have := Real.sin_le hx.le
    linarith [mul_comm t √κ]

/-- **Two-sided bounds near `κ = 0`**: for `0 ≤ r` and `|κ| r² ≤ 1`,
`(1 − |κ| r²/6)^{n−1} V(n, 0, r) ≤ V(n, κ, r) ≤ cosh(√(|κ| r²))^{n−1} V(n, 0, r)`. -/
theorem volModel_bounds_near_zero (n : ℕ) {κ r : ℝ} (hr : 0 ≤ r) (hκr : |κ| * r ^ 2 ≤ 1) :
    (1 - |κ| * r ^ 2 / 6) ^ (n - 1) * volModel n 0 r ≤ volModel n κ r ∧
      volModel n κ r ≤ Real.cosh √(|κ| * r ^ 2) ^ (n - 1) * volModel n 0 r := by
  have hA : 0 ≤ sphereArea n := by unfold sphereArea; positivity
  have hI0 : 0 ≤ ∫ t in (0 : ℝ)..r, sn 0 t ^ (n - 1) :=
    intervalIntegral.integral_nonneg hr fun t ht ↦ by rw [sn_zero_curv]; exact pow_nonneg ht.1 _
  have hV0 : 0 ≤ volModel n 0 r := mul_nonneg hA hI0
  have hc : 0 ≤ 1 - |κ| * r ^ 2 / 6 := by linarith
  have hc1 : 1 - |κ| * r ^ 2 / 6 ≤ 1 := by
    have := mul_nonneg (abs_nonneg κ) (sq_nonneg r); linarith
  have hcosh : 1 ≤ Real.cosh √(|κ| * r ^ 2) := Real.one_le_cosh _
  rcases le_or_gt κ 0 with hκ | hκ
  · -- nonpositive curvature: `V(n, 0, r) ≤ V(n, κ, r) ≤ cosh … V(n, 0, r)`
    have hlow : volModel n 0 r ≤ volModel n κ r := by
      unfold volModel
      refine mul_le_mul_of_nonneg_left ?_ hA
      refine intervalIntegral.integral_mono_on hr
        (((continuous_sn 0).pow (n - 1)).intervalIntegrable 0 r)
        (((continuous_sn κ).pow (n - 1)).intervalIntegrable 0 r) fun t ht ↦ ?_
      rw [sn_zero_curv]
      exact pow_le_pow_left₀ ht.1 (self_le_sn hκ ht.1) _
    refine ⟨le_trans (mul_le_of_le_one_left hV0 (pow_le_one₀ hc hc1)) hlow, ?_⟩
    refine volModel_le_mul_volModel_zero hκ hr ?_
    rw [abs_of_nonpos hκ]
  · -- positive curvature: `(1 − κ r²/6)^{n−1} V(n, 0, r) ≤ V(n, κ, r) ≤ V(n, 0, r)`
    rw [abs_of_pos hκ] at hc hc1 hcosh ⊢
    have hb := fun t (ht : t ∈ Icc 0 r) ↦ sn_bounds_of_pos (r := r) hκ ht.1 ht.2
    constructor
    · unfold volModel
      have hint : ∫ t in (0 : ℝ)..r, (t * (1 - κ * r ^ 2 / 6)) ^ (n - 1) =
          (1 - κ * r ^ 2 / 6) ^ (n - 1) * ∫ t in (0 : ℝ)..r, sn 0 t ^ (n - 1) := by
        simp only [sn_zero_curv]
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext t; exact (mul_pow t _ _).trans (mul_comm _ _)
      have hmono : ∫ t in (0 : ℝ)..r, (t * (1 - κ * r ^ 2 / 6)) ^ (n - 1) ≤
          ∫ t in (0 : ℝ)..r, sn κ t ^ (n - 1) :=
        intervalIntegral.integral_mono_on hr
          ((by fun_prop : Continuous fun t : ℝ ↦ (t * (1 - κ * r ^ 2 / 6)) ^ (n - 1)).intervalIntegrable
            0 r)
          (((continuous_sn κ).pow (n - 1)).intervalIntegrable 0 r) fun t ht ↦
            pow_le_pow_left₀ (mul_nonneg ht.1 hc) (hb t ht).1 _
      rw [hint] at hmono
      calc (1 - κ * r ^ 2 / 6) ^ (n - 1) *
            (sphereArea n * ∫ t in (0 : ℝ)..r, sn 0 t ^ (n - 1))
          = sphereArea n * ((1 - κ * r ^ 2 / 6) ^ (n - 1) *
              ∫ t in (0 : ℝ)..r, sn 0 t ^ (n - 1)) := by ring
        _ ≤ sphereArea n * ∫ t in (0 : ℝ)..r, sn κ t ^ (n - 1) :=
            mul_le_mul_of_nonneg_left hmono hA
    · have hup : volModel n κ r ≤ volModel n 0 r := by
        unfold volModel
        refine mul_le_mul_of_nonneg_left ?_ hA
        refine intervalIntegral.integral_mono_on hr
          (((continuous_sn κ).pow (n - 1)).intervalIntegrable 0 r)
          (((continuous_sn 0).pow (n - 1)).intervalIntegrable 0 r) fun t ht ↦ ?_
        rw [sn_zero_curv]
        exact pow_le_pow_left₀ ((mul_nonneg ht.1 hc).trans (hb t ht).1) (hb t ht).2 _
      exact hup.trans (le_mul_of_one_le_left hV0 (one_le_pow₀ hcosh))

/-- **Continuity of the model volume in the curvature at `κ = 0`** (every `n`, `r ≥ 0`). -/
theorem continuousAt_volModel_curv (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousAt (fun κ ↦ volModel n κ r) 0 := by
  have hev : ∀ᶠ κ in 𝓝 (0 : ℝ), |κ| * r ^ 2 ≤ 1 := by
    have hc : Continuous fun κ : ℝ ↦ |κ| * r ^ 2 := by fun_prop
    have := hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| * r ^ 2 < 1))
    exact this.mono fun _ h ↦ h.le
  have hlo : Tendsto (fun κ : ℝ ↦ (1 - |κ| * r ^ 2 / 6) ^ (n - 1) * volModel n 0 r) (𝓝 0)
      (𝓝 (volModel n 0 r)) := by
    have : Continuous fun κ : ℝ ↦ (1 - |κ| * r ^ 2 / 6) ^ (n - 1) * volModel n 0 r := by
      fun_prop
    simpa using this.tendsto 0
  have hhi : Tendsto (fun κ : ℝ ↦ Real.cosh √(|κ| * r ^ 2) ^ (n - 1) * volModel n 0 r) (𝓝 0)
      (𝓝 (volModel n 0 r)) := by
    have : Continuous fun κ : ℝ ↦ Real.cosh √(|κ| * r ^ 2) ^ (n - 1) * volModel n 0 r := by
      fun_prop
    simpa using this.tendsto 0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hev.mono fun κ h ↦ (volModel_bounds_near_zero n hr h).1)
    (hev.mono fun κ h ↦ (volModel_bounds_near_zero n hr h).2)

/-- For every `ε > 0` there is `η > 0` such that `V(n, κ, r) < V(n, 0, r) + ε` for `|κ| < η`. -/
theorem exists_volModel_lt_add (n : ℕ) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ η > 0, ∀ κ : ℝ, |κ| < η → volModel n κ r < volModel n 0 r + ε := by
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 (continuousAt_volModel_curv n hr) ε hε
  refine ⟨η, hη, fun κ hκ ↦ ?_⟩
  have := h (x := κ) (by rwa [Real.dist_eq, sub_zero])
  simp only [Real.dist_eq] at this
  rw [abs_lt] at this
  linarith

end RicciGeometry
