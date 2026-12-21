module

public import RicciGeometry.Comparison.LimitConstantDensityModel
public import RicciGeometry.Comparison.LimitGoodPoints

/-!
# Constant density at good points: the lower side

For `ν` with the Bishop–Gromov package, `x` any point, `r_j ↓ 0` and `dist x (z_j) ≤ D r_j` eventually:
for every `b < limitDensity ν x`, eventually `b < ν (B_{a r_j}(z_j)) / V(a r_j)`.
This uses only ratio monotonicity and the blow-up `ν(B_s(x))/V(s) → limitDensity ν x`;
no goodness of `x` is needed.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

universe v

namespace RicciGeometry

open IntermediateCurvature

variable {X : Type v} [MetricSpace X] [MeasurableSpace X] {n : ℕ} {ν : Measure X} {x₀ : X}

theorem limitDensity_ne_top (h : IsBGMeasure n ν x₀) (y : X) : limitDensity n ν y ≠ ⊤ :=
  ((limitDensity_le_one h y).trans_lt ENNReal.one_lt_top).ne

/-- `limitDensity ν x · ((L - D)/L)ⁿ → limitDensity ν x` as `L → ∞`. -/
theorem tendsto_density_mul_atTop (h : IsBGMeasure n ν x₀) (y : X) (D : ℝ) :
    Tendsto (fun L : ℝ ↦ limitDensity n ν y * ENNReal.ofReal ((1 - D / L) ^ n)) atTop
      (𝓝 (limitDensity n ν y)) := by
  have h1 : Tendsto (fun L : ℝ ↦ 1 - D / L) atTop (𝓝 1) := by
    have h0 : Tendsto (fun L : ℝ ↦ D / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have h2 := ENNReal.tendsto_ofReal ((h1.pow n))
  have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (limitDensity_ne_top h y))
  simpa using h3

theorem IsBGMeasure.eventually_lt_ratio (h : IsBGMeasure n ν x₀) (hn : 1 ≤ n) {x : X}
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) {D : ℝ} {z : ℕ → X}
    (hz : ∀ᶠ j in atTop, dist x (z j) ≤ D * r j) {a : ℝ} (ha : 0 < a) {b : ℝ≥0∞}
    (hb : b < limitDensity n ν x) :
    ∀ᶠ j in atTop, b < ν (ball (z j) (a * r j)) / ENNReal.ofReal (volModel n (lvbK n) (a * r j)) := by
  have hr0 := eventually_mem_of_tendsto_nhdsWithin hr
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℝ, max a D + 1 ≤ L ∧
      b < limitDensity n ν x * ENNReal.ofReal ((1 - D / L) ^ n) := by
    have := ((tendsto_density_mul_atTop h x D).eventually (lt_mem_nhds hb)).and
      (eventually_ge_atTop (max a D + 1))
    obtain ⟨L, h1, h2⟩ := this.exists
    exact ⟨L, h2, h1⟩
  have hLa : a < L := by have := le_max_left a D; linarith
  have hLD : D < L := by have := le_max_right a D; linarith
  have hL0 : 0 < L := ha.trans hLa
  have ht : 0 < L - D := by linarith
  have hm := ENNReal.Tendsto.mul
    ((tendsto_ratio_limitDensity h hn x).comp ((tendsto_const_mul_nhdsGT ht).comp hr))
    (Or.inr ENNReal.ofReal_ne_top)
    ((tendsto_ofReal_lvbVol_div hn ht hL0).comp hr) (Or.inr (limitDensity_ne_top h x))
  have heq : ENNReal.ofReal (((L - D) / L) ^ n) = ENNReal.ofReal ((1 - D / L) ^ n) := by
    congr 2; field_simp
  rw [heq] at hm
  filter_upwards [hm.eventually (lt_mem_nhds hL2), hr0, hz] with j hj hrj hzj
  have hrj : 0 < r j := hrj
  refine lt_of_lt_of_le hj ?_
  have hv : ENNReal.ofReal (volModel n (lvbK n) ((L - D) * r j)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lvbVol_pos hn (by positivity))).ne'
  have hw : ENNReal.ofReal (volModel n (lvbK n) (L * r j)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lvbVol_pos hn (by positivity))).ne'
  simp only [Function.comp]
  have e1 : ν (ball x ((L - D) * r j)) / ENNReal.ofReal (volModel n (lvbK n) ((L - D) * r j)) *
      (ENNReal.ofReal (volModel n (lvbK n) ((L - D) * r j)) /
        ENNReal.ofReal (volModel n (lvbK n) (L * r j))) =
      ν (ball x ((L - D) * r j)) / ENNReal.ofReal (volModel n (lvbK n) (L * r j)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc
      (ENNReal.ofReal (volModel n (lvbK n) ((L - D) * r j)))⁻¹, ENNReal.inv_mul_cancel hv
      ENNReal.ofReal_ne_top, one_mul]
  rw [e1]
  have hsub : ball x ((L - D) * r j) ⊆ ball (z j) (L * r j) := by
    intro w hw'
    rw [mem_ball] at hw' ⊢
    have := hzj
    calc dist w (z j) ≤ dist w x + dist x (z j) := dist_triangle _ _ _
      _ < (L - D) * r j + D * r j := by linarith
      _ = L * r j := by ring
  calc _ ≤ ν (ball (z j) (L * r j)) / ENNReal.ofReal (volModel n (lvbK n) (L * r j)) := by
        gcongr
    _ ≤ _ := ratio_antitone h hn (z j) (by positivity) (by nlinarith)

end RicciGeometry
