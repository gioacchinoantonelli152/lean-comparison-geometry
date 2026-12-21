module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Exhaustion of a ball for the Sobolev–Poincaré inequality

Abstract measure-theoretic core of the forms of Theorem 14.5 on a ball: if the
`L^q` oscillation inequality holds on an increasing exhaustion `B i ↑ Bu` with bounds `s i → S`, it
holds on `Bu` (averages of `u` converge by dominated convergence, the left side by Fatou, which also
gives integrability of the left side).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace RicciGeometry

section Exhaust

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : ℕ → Set X} {Bu : Set X}

/-- Set averages converge along an increasing exhaustion of a set of finite positive measure. -/
theorem tendsto_setAverage_exhaust (hmono : Monotone B) (hmeas : ∀ i, MeasurableSet (B i))
    (hU : ⋃ i, B i = Bu) (hfin : μ Bu ≠ ⊤) (hpos : μ Bu ≠ 0) {f : X → ℝ}
    (hf : IntegrableOn f Bu μ) :
    Tendsto (fun i ↦ ⨍ x in B i, f x ∂μ) atTop (𝓝 (⨍ x in Bu, f x ∂μ)) := by
  have h1 : Tendsto (fun i ↦ μ.real (B i)) atTop (𝓝 (μ.real Bu)) := by
    have := (ENNReal.tendsto_toReal (hU ▸ hfin)).comp (tendsto_measure_iUnion_atTop (μ := μ) hmono)
    rwa [hU] at this
  have h2 := tendsto_setIntegral_of_monotone hmeas hmono (hU ▸ hf)
  rw [hU] at h2
  have hV : μ.real Bu ≠ 0 := (ENNReal.toReal_pos hpos hfin).ne'
  simp only [setAverage_eq, smul_eq_mul]
  exact (h1.inv₀ hV).mul h2

/-- **Exhaustion**: the `L^q` oscillation inequality on an increasing exhaustion
passes to the union, together with integrability of the left side. -/
theorem exhaust_oscillation (hmono : Monotone B) (hmeas : ∀ i, MeasurableSet (B i))
    (hU : ⋃ i, B i = Bu) (hfin : μ Bu ≠ ⊤) (hpos : μ Bu ≠ 0) {u : X → ℝ}
    (hu : IntegrableOn u Bu μ) {q : ℝ} (hq : 1 ≤ q) {s : ℕ → ℝ} {S : ℝ}
    (hs : Tendsto s atTop (𝓝 S))
    (hint : ∀ i, IntegrableOn (fun x ↦ |u x - ⨍ y in B i, u y ∂μ| ^ q) (B i) μ)
    (hineq : ∀ i, (⨍ x in B i, |u x - ⨍ y in B i, u y ∂μ| ^ q ∂μ) ^ (1 / q) ≤ s i) :
    IntegrableOn (fun x ↦ |u x - ⨍ y in Bu, u y ∂μ| ^ q) Bu μ ∧
      (⨍ x in Bu, |u x - ⨍ y in Bu, u y ∂μ| ^ q ∂μ) ^ (1 / q) ≤ S := by
  have hq0 : 0 < q := by linarith
  have hm := tendsto_setAverage_exhaust hmono hmeas hU hfin hpos hu
  have hfinB : ∀ i, μ (B i) ≠ ⊤ := fun i ↦
    ((measure_mono (hU ▸ subset_iUnion B i)).trans_lt hfin.lt_top).ne
  set m : ℕ → ℝ := fun i ↦ ⨍ y in B i, u y ∂μ with hmd
  set m' : ℝ := ⨍ y in Bu, u y ∂μ with hmd'
  have hV : Tendsto (fun i ↦ μ.real (B i)) atTop (𝓝 (μ.real Bu)) := by
    have := (ENNReal.tendsto_toReal (hU ▸ hfin)).comp (tendsto_measure_iUnion_atTop (μ := μ) hmono)
    rwa [hU] at this
  have hs0 : ∀ i, 0 ≤ s i := fun i ↦
    le_trans (Real.rpow_nonneg (average_nonneg fun x ↦ by positivity) _) (hineq i)
  have hS0 : 0 ≤ S := ge_of_tendsto' hs hs0
  have hVpos : 0 < μ.real Bu := ENNReal.toReal_pos hpos hfin
  -- the bound on the `i`-th integral
  have hbound : ∀ i, ∫ x in B i, |u x - m i| ^ q ∂μ ≤ μ.real (B i) * s i ^ q := by
    intro i
    rw [← measure_smul_setAverage _ (hfinB i), smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have h0 : 0 ≤ ⨍ x in B i, |u x - m i| ^ q ∂μ :=
      average_nonneg fun x ↦ by positivity
    calc ⨍ x in B i, |u x - m i| ^ q ∂μ
        = ((⨍ x in B i, |u x - m i| ^ q ∂μ) ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul h0, one_div, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
      _ ≤ s i ^ q := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) (hineq i) hq0.le
  set F : ℕ → X → ℝ≥0∞ := fun i ↦
    (B i).indicator (fun x ↦ ENNReal.ofReal (|u x - m i| ^ q)) with hF
  set F' : X → ℝ≥0∞ := Bu.indicator (fun x ↦ ENNReal.ofReal (|u x - m'| ^ q)) with hF'
  have hFm : ∀ i, AEMeasurable (F i) μ := fun i ↦
    (aemeasurable_indicator_iff (hmeas i)).2 (hint i).aemeasurable.ennreal_ofReal
  have hlim : ∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (F' x)) := by
    intro x
    by_cases hx : x ∈ Bu
    · rw [← hU, mem_iUnion] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      have hx' : x ∈ Bu := hU ▸ mem_iUnion.2 ⟨i₀, hi₀⟩
      have hev : ∀ᶠ i in atTop, F i x = ENNReal.ofReal (|u x - m i| ^ q) := by
        filter_upwards [eventually_ge_atTop i₀] with i hi
        simp only [hF, indicator_of_mem (hmono hi hi₀)]
      rw [hF', indicator_of_mem hx']
      refine Tendsto.congr' (hev.mono fun i h ↦ h.symm) ?_
      refine ENNReal.tendsto_ofReal ?_
      exact ((continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hm)).rpow_const
        (Or.inr hq0.le)
    · have h0 : ∀ i, F i x = 0 := fun i ↦
        indicator_of_notMem (fun h ↦ hx (hU ▸ mem_iUnion.2 ⟨i, h⟩)) _
      rw [hF', indicator_of_notMem hx]
      simp only [h0]
      exact tendsto_const_nhds
  have hFatou : ∫⁻ x, F' x ∂μ ≤ liminf (fun i ↦ ∫⁻ x, F i x ∂μ) atTop := by
    have := lintegral_liminf_le' (μ := μ) (u := atTop) hFm
    have e : (fun x ↦ liminf (fun i ↦ F i x) atTop) = F' := funext fun x ↦ (hlim x).liminf_eq
    rwa [e] at this
  have hlint : ∀ i, ∫⁻ x, F i x ∂μ ≤ ENNReal.ofReal (μ.real (B i) * s i ^ q) := by
    intro i
    simp only [hF]
    rw [lintegral_indicator (hmeas i), ← ofReal_integral_eq_lintegral_ofReal (hint i)
      (Eventually.of_forall fun x ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hbound i)
  have htend : Tendsto (fun i ↦ ENNReal.ofReal (μ.real (B i) * s i ^ q)) atTop
      (𝓝 (ENNReal.ofReal (μ.real Bu * S ^ q))) :=
    ENNReal.tendsto_ofReal (hV.mul ((hs.rpow_const (Or.inr hq0.le))))
  have hle : ∫⁻ x, F' x ∂μ ≤ ENNReal.ofReal (μ.real Bu * S ^ q) :=
    hFatou.trans ((liminf_le_liminf (Eventually.of_forall hlint)).trans htend.liminf_eq.le)
  have hlintB : ∫⁻ x in Bu, ENNReal.ofReal (|u x - m'| ^ q) ∂μ ≤
      ENNReal.ofReal (μ.real Bu * S ^ q) := by
    have hBum : MeasurableSet Bu := hU ▸ MeasurableSet.iUnion hmeas
    rwa [hF', lintegral_indicator hBum] at hle
  have hmeasF : AEMeasurable (fun x ↦ |u x - m'| ^ q) (μ.restrict Bu) :=
    (continuous_abs.measurable.comp_aemeasurable (hu.aemeasurable.sub_const m')).pow_const q
  have hI : Integrable (fun x ↦ |u x - m'| ^ q) (μ.restrict Bu) := by
    have := integrable_toReal_of_lintegral_ne_top hmeasF.ennreal_ofReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlintB)
    refine this.congr (Eventually.of_forall fun x ↦ ?_)
    simp only
    rw [ENNReal.toReal_ofReal (by positivity)]
  refine ⟨hI, ?_⟩
  have hint_le : ∫ x in Bu, |u x - m'| ^ q ∂μ ≤ μ.real Bu * S ^ q := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun x ↦ by positivity)]
    exact hlintB
  have havg : ⨍ x in Bu, |u x - m'| ^ q ∂μ ≤ S ^ q := by
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hVpos]
    exact hint_le
  have h0 : 0 ≤ ⨍ x in Bu, |u x - m'| ^ q ∂μ := average_nonneg fun x ↦ by positivity
  calc (⨍ x in Bu, |u x - m'| ^ q ∂μ) ^ (1 / q) ≤ (S ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow h0 havg (by positivity)
    _ = S := by rw [← Real.rpow_mul hS0, mul_one_div_cancel hq0.ne', Real.rpow_one]

end Exhaust

end RicciGeometry
