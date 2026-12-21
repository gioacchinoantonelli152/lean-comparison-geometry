module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The abstract inequality (*) of Exercise 15.9

Pure measure theory. If `w = 0` on a subset `S ⊆ B` with `|B| ≤ K |S|`, then for every constant `c`
`(⨍_B |w|^q)^{1/q} ≤ (1 + K^{1/q}) (⨍_B |w - c|^q)^{1/q}`
(proof of Theorem 15.8, p. 89: `⨍_B |w - c|^q ≥ (|S|/|B|) |c|^q` and Minkowski).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace RicciGeometry

/-- Minkowski for the `q`-th root of `∫ |w|^q`: `‖w‖_q ≤ ‖w - c‖_q + |c| ν(X)^{1/q}`. -/
theorem rpow_integral_le_add {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {q : ℝ} (hq : 1 ≤ q) {w : X → ℝ} (c : ℝ) (hm : AEStronglyMeasurable w ν)
    (hi : Integrable (fun x ↦ |w x - c| ^ q) ν) :
    (∫ x, |w x| ^ q ∂ν) ^ (1 / q) ≤
      (∫ x, |w x - c| ^ q ∂ν) ^ (1 / q) + |c| * ν.real univ ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hpt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hqq : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hmem : MemLp (fun x ↦ w x - c) (ENNReal.ofReal q) ν := by
    refine (integrable_norm_rpow_iff (hm.sub aestronglyMeasurable_const) hp0 hpt).1 ?_
    simpa [hqq, Real.norm_eq_abs] using hi
  have hadd := lpNorm_add_le (g := fun _ : X ↦ c) hmem hp1
  have e : ((fun x ↦ w x - c) + fun _ : X ↦ c) = w := by ext x; simp
  have hm' : AEStronglyMeasurable (fun x ↦ w x - c) ν := hm.sub aestronglyMeasurable_const
  rw [e, lpNorm_eq_integral_norm_rpow_toReal hp0 hpt hm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hpt hm', lpNorm_const' hp0 hpt] at hadd
  simpa [hqq, Real.norm_eq_abs, one_div] using hadd

/-- **D1.** `S ⊆ B` measurable, `w = 0` on `S`, `|B| ≤ K |S|`, `|B| ∈ (0, ∞)`. Then for every
constant `c`, `(⨍_B |w|^q)^{1/q} ≤ (1 + K^{1/q}) (⨍_B |w - c|^q)^{1/q}`. -/
theorem avg_rpow_le_of_vanishing {X : Type*} [MeasurableSpace X] {μ : Measure X} {B S : Set X}
    (hB : MeasurableSet B) (hB0 : μ B ≠ 0) (hBT : μ B ≠ ⊤) (hS : MeasurableSet S) (hSB : S ⊆ B)
    {K : ℝ} (hK : 0 ≤ K) (hKS : μ.real B ≤ K * μ.real S) {q : ℝ} (hq : 1 ≤ q) {w : X → ℝ}
    (hw0 : ∀ x ∈ S, w x = 0) (c : ℝ) (hm : AEStronglyMeasurable w (μ.restrict B))
    (hi : IntegrableOn (fun x ↦ |w x - c| ^ q) B μ) :
    (⨍ x in B, |w x| ^ q ∂μ) ^ (1 / q) ≤
      (1 + K ^ (1 / q)) * (⨍ x in B, |w x - c| ^ q ∂μ) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hq' : 0 ≤ 1 / q := by positivity
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa [Measure.restrict_apply_univ] using hBT.lt_top⟩
  have hV : 0 < μ.real B := ENNReal.toReal_pos hB0 hBT
  set V := μ.real B with hVd
  have hMink := rpow_integral_le_add hq (ν := μ.restrict B) c hm hi
  rw [measureReal_def, Measure.restrict_apply_univ] at hMink
  rw [← measureReal_def] at hMink
  set J := ∫ x in B, |w x - c| ^ q ∂μ with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg hB fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hSfin : μ S ≠ ⊤ := ne_top_of_le_ne_top hBT (measure_mono hSB)
  -- lower bound of `J` on `S`
  have hJS : |c| ^ q * μ.real S ≤ J := by
    have h1 : ∫ x in S, |w x - c| ^ q ∂μ = |c| ^ q * μ.real S := by
      rw [setIntegral_congr_fun hS (g := fun _ ↦ |c| ^ q) fun x hx ↦ by simp [hw0 x hx],
        setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h1]
    exact setIntegral_mono_set hi (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (ae_of_all _ hSB)
  have hJS' : |c| * μ.real S ^ (1 / q) ≤ J ^ (1 / q) := by
    have := Real.rpow_le_rpow (by positivity) hJS hq'
    rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel hq0.ne', Real.rpow_one] at this
  have hVK : V ^ (1 / q) ≤ K ^ (1 / q) * μ.real S ^ (1 / q) := by
    have := Real.rpow_le_rpow hV.le hKS hq'
    rwa [Real.mul_rpow hK measureReal_nonneg] at this
  have hc : |c| * V ^ (1 / q) ≤ K ^ (1 / q) * J ^ (1 / q) := by
    calc |c| * V ^ (1 / q) ≤ |c| * (K ^ (1 / q) * μ.real S ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hVK (abs_nonneg _)
      _ = K ^ (1 / q) * (|c| * μ.real S ^ (1 / q)) := by ring
      _ ≤ K ^ (1 / q) * J ^ (1 / q) :=
          mul_le_mul_of_nonneg_left hJS' (Real.rpow_nonneg hK _)
  have hVp : 0 < V ^ (1 / q) := Real.rpow_pos_of_pos hV _
  -- normalise
  have hnorm : ∀ I : ℝ, 0 ≤ I → (V⁻¹ * I) ^ (1 / q) =
      (V ^ (1 / q))⁻¹ * I ^ (1 / q) := fun I hI ↦ by
    rw [Real.mul_rpow (inv_nonneg.2 hV.le) hI, Real.inv_rpow hV.le]
  simp only [setAverage_eq, smul_eq_mul]
  rw [← hVd]
  have hI0 : 0 ≤ ∫ x in B, |w x| ^ q ∂μ :=
    setIntegral_nonneg hB fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [hnorm _ hI0, hnorm _ hJ0]
  have : (∫ x in B, |w x| ^ q ∂μ) ^ (1 / q) ≤ (1 + K ^ (1 / q)) * J ^ (1 / q) := by
    refine hMink.trans ?_
    nlinarith [hc]
  calc (V ^ (1 / q))⁻¹ * (∫ x in B, |w x| ^ q ∂μ) ^ (1 / q)
      ≤ (V ^ (1 / q))⁻¹ * ((1 + K ^ (1 / q)) * J ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 hVp.le)
    _ = (1 + K ^ (1 / q)) * ((V ^ (1 / q))⁻¹ * J ^ (1 / q)) := by ring

end RicciGeometry
