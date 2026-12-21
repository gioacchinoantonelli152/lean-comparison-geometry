module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import IntermediateCurvature.Geometry.ModelSpace

/-!
# Gromov's ratio lemma

* `antitoneOn_integral_div_integral` (**ratio lemma**): if `g > 0` on `(0, R)` (no sign condition
  on `f` is needed), both
  integrable on `[0, R]`, and `f / g` is nonincreasing on `(0, R)`, then
  `r ↦ ∫₀^r f / ∫₀^r g` is nonincreasing on `(0, R]`.
* `antitoneOn_indicator_div`: truncating a density at a cut time `c` (`f = 1_{t < c} J`) keeps
  `f / g` nonincreasing.
* `antitoneOn_lintegral_div`: integrating over a parameter space (the unit sphere of `T_pM`)
  numerators whose ratios with a common denominator are nonincreasing keeps the ratio
  nonincreasing.
* `antitoneOn_polar_ratio` (**integrated-over-sphere form**): for densities `J θ` on rays with cut
  times `c θ`,
  `r ↦ (∫⁻ θ, ∫₀^r 1_{t < c θ} J θ t dt dν) / ∫₀^r g` is nonincreasing on `(0, R]`; and
  `antitoneOn_polar_ratio_volModel`: the same with `g = sn_κ^{n-1}` and denominator the model
  volume `V_κ(r) = volModel n κ r`. This is the form used for relative volume comparison
  once polar coordinates give `μ (B_r(p)) = ∫⁻ θ, ∫₀^r 1_{t < c θ} J θ t dt dν`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IntermediateCurvature

/-- **Gromov's ratio lemma (BG2).** If `g > 0` on `(0, R)`, `f, g` are integrable on
`[0, R]` and `f / g` is nonincreasing on `(0, R)`, then `r ↦ ∫₀^r f / ∫₀^r g` is nonincreasing on
`(0, R]`. -/
theorem antitoneOn_integral_div_integral {f g : ℝ → ℝ} {R : ℝ}
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 R)
    (hg0 : ∀ t ∈ Ioo 0 R, 0 < g t) (hfg : AntitoneOn (fun t ↦ f t / g t) (Ioo 0 R)) :
    AntitoneOn (fun r ↦ (∫ t in (0 : ℝ)..r, f t) / ∫ t in (0 : ℝ)..r, g t) (Ioc 0 R) := by
  intro r hr s hs hrs
  rcases hrs.lt_or_eq with hrs | rfl
  swap
  · exact le_rfl
  have hrR : r ∈ Ioo 0 R := ⟨hr.1, hrs.trans_le hs.2⟩
  have hsub : ∀ {φ : ℝ → ℝ} {a b : ℝ}, IntervalIntegrable φ volume 0 R → 0 ≤ a → a ≤ b →
      b ≤ R → IntervalIntegrable φ volume a b := by
    intro φ a b hφ ha hab hb
    refine hφ.mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
    exact Icc_subset_Icc ha hb
  have hf0r := hsub hf le_rfl hr.1.le hrR.2.le
  have hfrs := hsub hf hr.1.le hrs.le hs.2
  have hg0r := hsub hg le_rfl hr.1.le hrR.2.le
  have hgrs := hsub hg hr.1.le hrs.le hs.2
  set ρ := f r / g r
  have hGr : 0 < ∫ t in (0 : ℝ)..r, g t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hg0r
      (fun t ht ↦ hg0 t ⟨ht.1, ht.2.trans hrR.2⟩) hr.1
  have hIg : 0 < ∫ t in r..s, g t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hgrs
      (fun t ht ↦ hg0 t ⟨hr.1.trans ht.1, ht.2.trans_le hs.2⟩) hrs
  have h1 : ρ * ∫ t in (0 : ℝ)..r, g t ≤ ∫ t in (0 : ℝ)..r, f t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hr.1.le (hg0r.const_mul ρ) hf0r ?_
    intro t ht
    have ht' : t ∈ Ioo 0 R := ⟨ht.1, ht.2.trans hrR.2⟩
    have := hfg ht' hrR ht.2.le
    rwa [le_div_iff₀ (hg0 t ht')] at this
  have h2 : ∫ t in r..s, f t ≤ ρ * ∫ t in r..s, g t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hrs.le hfrs (hgrs.const_mul ρ) ?_
    intro t ht
    have ht' : t ∈ Ioo 0 R := ⟨hr.1.trans ht.1, ht.2.trans_le hs.2⟩
    have := hfg hrR ht' ht.1.le
    rwa [div_le_iff₀ (hg0 t ht')] at this
  simp only
  rw [← intervalIntegral.integral_add_adjacent_intervals hf0r hfrs,
    ← intervalIntegral.integral_add_adjacent_intervals hg0r hgrs,
    div_le_div_iff₀ (by linarith) hGr]
  nlinarith [mul_le_mul_of_nonneg_right h2 hGr.le, mul_le_mul_of_nonneg_right h1 hIg.le]

/-- Truncation at a cut time keeps the ratio nonincreasing: if `J ≥ 0` and `J / g` is
nonincreasing on `(0, min c R)`, and `g > 0` on `(0, R)`, then `1_{t < c} J / g` is
nonincreasing on `(0, R)`. -/
theorem antitoneOn_indicator_div {J g : ℝ → ℝ} {c R : ℝ}
    (hJ0 : ∀ t ∈ Ioo 0 (min c R), 0 ≤ J t) (hg0 : ∀ t ∈ Ioo 0 R, 0 < g t)
    (hJg : AntitoneOn (fun t ↦ J t / g t) (Ioo 0 (min c R))) :
    AntitoneOn (fun t ↦ (Iio c).indicator J t / g t) (Ioo 0 R) := by
  intro a ha b hb hab
  simp only
  by_cases hbc : b < c
  · have hac : a < c := hab.trans_lt hbc
    rw [indicator_of_mem (show b ∈ Iio c from hbc), indicator_of_mem (show a ∈ Iio c from hac)]
    exact hJg ⟨ha.1, lt_min hac ha.2⟩ ⟨hb.1, lt_min hbc hb.2⟩ hab
  · rw [indicator_of_notMem (show b ∉ Iio c from hbc), zero_div]
    refine div_nonneg ?_ (hg0 a ha).le
    by_cases hac : a < c
    · rw [indicator_of_mem (show a ∈ Iio c from hac)]
      exact hJ0 a ⟨ha.1, lt_min hac ha.2⟩
    · rw [indicator_of_notMem (show a ∉ Iio c from hac)]

/-- Integrability of a truncated density. -/
lemma intervalIntegrable_indicator_Iio {J : ℝ → ℝ} {c R : ℝ} (hR : 0 ≤ R)
    (hJ : IntegrableOn J (Ioc 0 (min c R))) :
    IntervalIntegrable ((Iio c).indicator J) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR, IntegrableOn,
    integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio]
  refine hJ.mono_set fun t ht ↦ ⟨ht.2.1, le_min ht.1.le ht.2.2⟩

/-- Integrating over a parameter space preserves monotone ratios with a common denominator:
if `G > 0` on `S` and each `r ↦ F θ r / G r` is nonincreasing on `S`, then so is
`r ↦ (∫⁻ θ, F θ r ∂ν) / G r`. -/
theorem antitoneOn_lintegral_div {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    {F : Θ → ℝ → ℝ} {G : ℝ → ℝ} {S : Set ℝ} (hG : ∀ r ∈ S, 0 < G r)
    (hF : ∀ θ, AntitoneOn (fun r ↦ F θ r / G r) S) :
    AntitoneOn (fun r ↦ (∫⁻ θ, ENNReal.ofReal (F θ r) ∂ν) / ENNReal.ofReal (G r)) S := by
  have key : ∀ r ∈ S, (∫⁻ θ, ENNReal.ofReal (F θ r) ∂ν) / ENNReal.ofReal (G r) =
      ∫⁻ θ, ENNReal.ofReal (F θ r / G r) ∂ν := by
    intro r hr
    rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2
      (ENNReal.ofReal_pos.2 (hG r hr)).ne')]
    refine lintegral_congr fun θ ↦ ?_
    rw [ENNReal.ofReal_div_of_pos (hG r hr), div_eq_mul_inv]
  intro r hr s hs hrs
  simp only
  rw [key r hr, key s hs]
  exact lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (hF θ hr hs hrs)

/-- **Integrated-over-sphere ratio lemma.** For densities `J θ ≥ 0` along rays `θ ∈ Θ` with cut
times `c θ` and a common comparison density `g > 0` such that each `J θ / g` is nonincreasing on
`(0, min (c θ) R)`, the ratio
`r ↦ (∫⁻ θ, ∫₀^r 1_{t < c θ} J θ t dt dν) / ∫₀^r g` is nonincreasing on `(0, R]`. -/
theorem antitoneOn_polar_ratio {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    {J : Θ → ℝ → ℝ} {c : Θ → ℝ} {g : ℝ → ℝ} {R : ℝ}
    (hJ : ∀ θ, IntegrableOn (J θ) (Ioc 0 (min (c θ) R)))
    (hg : IntervalIntegrable g volume 0 R)
    (hJ0 : ∀ θ, ∀ t ∈ Ioo 0 (min (c θ) R), 0 ≤ J θ t) (hg0 : ∀ t ∈ Ioo 0 R, 0 < g t)
    (hJg : ∀ θ, AntitoneOn (fun t ↦ J θ t / g t) (Ioo 0 (min (c θ) R))) :
    AntitoneOn (fun r ↦ (∫⁻ θ, ENNReal.ofReal (∫ t in (0 : ℝ)..r, (Iio (c θ)).indicator (J θ) t)
      ∂ν) / ENNReal.ofReal (∫ t in (0 : ℝ)..r, g t)) (Ioc 0 R) := by
  rcases lt_or_ge R 0 with hR | hR
  · intro r hr; exact absurd (hr.1.trans_le hr.2) hR.not_gt
  refine antitoneOn_lintegral_div ν (fun r hr ↦ ?_) fun θ ↦ ?_
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_
      (fun t ht ↦ hg0 t ⟨ht.1, ht.2.trans_le hr.2⟩) hr.1
    refine hg.mono_set ?_
    rw [uIcc_of_le hr.1.le, uIcc_of_le hR]
    exact Icc_subset_Icc le_rfl hr.2
  · exact antitoneOn_integral_div_integral (intervalIntegrable_indicator_Iio hR (hJ θ)) hg
      hg0 (antitoneOn_indicator_div (hJ0 θ) hg0 (hJg θ))

/-- **Relative volume comparison, analytic part.** With the model density `g = sn_κ^{n-1}`
(positive on `(0, R)`), the ratio of the polar integral to the model volume `V_κ(r)` is
nonincreasing on `(0, R]`. -/
theorem antitoneOn_polar_ratio_volModel {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    {n : ℕ} (hn : 0 < n) {κ R : ℝ} {J : Θ → ℝ → ℝ} {c : Θ → ℝ}
    (hsn : ∀ t ∈ Ioo 0 R, 0 < sn κ t)
    (hJ : ∀ θ, IntegrableOn (J θ) (Ioc 0 (min (c θ) R)))
    (hJ0 : ∀ θ, ∀ t ∈ Ioo 0 (min (c θ) R), 0 ≤ J θ t)
    (hJg : ∀ θ, AntitoneOn (fun t ↦ J θ t / sn κ t ^ (n - 1)) (Ioo 0 (min (c θ) R))) :
    AntitoneOn (fun r ↦ (∫⁻ θ, ENNReal.ofReal (∫ t in (0 : ℝ)..r, (Iio (c θ)).indicator (J θ) t)
      ∂ν) / ENNReal.ofReal (volModel n κ r)) (Ioc 0 R) := by
  have h := antitoneOn_polar_ratio ν hJ
    (((continuous_sn κ).pow (n - 1)).intervalIntegrable 0 R) hJ0
    (fun t ht ↦ pow_pos (hsn t ht) _) hJg
  have hA := sphereArea_pos hn
  have hrw : ∀ r, ∀ x : ℝ≥0∞, x / ENNReal.ofReal (volModel n κ r) =
      x / ENNReal.ofReal (∫ t in (0 : ℝ)..r, sn κ t ^ (n - 1)) / ENNReal.ofReal (sphereArea n) := by
    intro r x
    rw [volModel, ENNReal.ofReal_mul hA.le, mul_comm (ENNReal.ofReal (sphereArea n)),
      div_eq_mul_inv, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
      div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  intro r hr s hs hrs
  simp only [hrw]
  exact ENNReal.div_le_div_right (h hr hs hrs) _

end IntermediateCurvature
