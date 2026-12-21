module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# A layer-cake inequality

For `q > 1` and a measurable `g` with `∫⁻ (ofReal g)^q < ∞`:
`(∫⁻ (ofReal g)^q)^{1/q} ≤ ∫⁻_{t>0} μ{g > t}^{1/q} dt` (Minkowski's integral inequality in the
form of the layer-cake representation).

Proof: write `G^q = G · G^{q-1}`, `G(x) = ∫_0^∞ 1_{t < g x} dt`, exchange the integrals (Tonelli) and
apply Hölder's inequality on each `{g > t}` to `G^{q-1}`; divide by `(∫⁻ G^q)^{1 - 1/q}`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace RicciGeometry

theorem lintegral_ofReal_rpow_le_lintegral_meas_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {q : ℝ} (hq : 1 < q) {g : α → ℝ} (hg : Measurable g)
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ^ q ∂μ ≠ ⊤) :
    (∫⁻ x, ENNReal.ofReal (g x) ^ q ∂μ) ^ (1 / q) ≤
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < g x} ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  set G : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x) with hGd
  set h : α → ℝ≥0∞ := fun x ↦ G x ^ (q - 1) with hhd
  set I := ∫⁻ x, G x ^ q ∂μ with hI
  have hGm : Measurable G := hg.ennreal_ofReal
  have hhm : Measurable h := hGm.pow_const _
  have e1 : ∀ x, G x ^ q = G x * h x := fun x ↦ by
    have : q = 1 + (q - 1) := by ring
    conv_lhs => rw [this]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
  have hIe : I = ∫⁻ x, G x * h x ∂μ := lintegral_congr e1
  -- the integrand on the product
  set F : α → ℝ → ℝ≥0∞ := fun x t ↦ {p : α × ℝ | p.2 < g p.1}.indicator (fun p ↦ h p.1) (x, t)
    with hFd
  have hS : MeasurableSet {p : α × ℝ | p.2 < g p.1} :=
    measurableSet_lt measurable_snd (hg.comp measurable_fst)
  have hFm : Measurable (Function.uncurry F) := (hhm.comp measurable_fst).indicator hS
  have e2 : ∀ x, (∫⁻ t in Ioi (0 : ℝ), F x t) = G x * h x := fun x ↦ by
    have : (fun t ↦ F x t) = (Iio (g x)).indicator (fun _ ↦ h x) := by
      funext t; simp [hFd, Set.indicator_apply]
    rw [this, lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioi, Real.volume_Ioo, sub_zero, mul_comm]
  have e3 : I = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F x t ∂μ := by
    rw [hIe]
    calc ∫⁻ x, G x * h x ∂μ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F x t) ∂μ :=
          lintegral_congr fun x ↦ (e2 x).symm
      _ = _ := lintegral_lintegral_swap hFm.aemeasurable
  have hq' : q.HolderConjugate q.conjExponent := Real.HolderConjugate.conjExponent hq
  set q' := q.conjExponent with hq'd
  have hq'0 : 0 < q' := by
    rw [hq'd, Real.conjExponent]; exact div_pos hq0 (by linarith)
  have hqq : (q - 1) * q' = q := by
    rw [hq'd, Real.conjExponent]; field_simp
  have hsum : 1 / q + 1 / q' = 1 := by simpa [one_div] using hq'.inv_add_inv_eq_one
  have hhq : ∫⁻ x, h x ^ q' ∂μ = I := by
    refine lintegral_congr fun x ↦ ?_
    rw [hhd]; dsimp only
    rw [← ENNReal.rpow_mul, hqq]
  have h3 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ x, F x t ∂μ ≤ μ {x | t < g x} ^ (1 / q) * I ^ (1 / q') := by
    intro t _
    have hEm : MeasurableSet {x | t < g x} := measurableSet_lt measurable_const hg
    have e4 : ∫⁻ x, F x t ∂μ =
        ∫⁻ x, (({x | t < g x}.indicator (1 : α → ℝ≥0∞)) * h) x ∂μ := lintegral_congr fun x ↦ by
      by_cases hx : t < g x <;> simp [hFd, Set.indicator_apply, hx]
    rw [e4]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq'
      (measurable_one.indicator hEm).aemeasurable hhm.aemeasurable).trans ?_
    have e5 : ∫⁻ x, ({x | t < g x}.indicator (1 : α → ℝ≥0∞)) x ^ q ∂μ = μ {x | t < g x} := by
      rw [← lintegral_indicator_one hEm]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : t < g x
      · simp [Set.indicator_of_mem (show x ∈ {x | t < g x} from hx)]
      · simp [Set.indicator_of_notMem (show x ∉ {x | t < g x} from hx), ENNReal.zero_rpow_of_pos hq0]
    rw [e5, hhq]
  have hI' : I ^ (1 / q') ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have hJ : I ≤ (∫⁻ t in Ioi (0 : ℝ), μ {x | t < g x} ^ (1 / q)) * I ^ (1 / q') := by
    calc I = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F x t ∂μ := e3
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), μ {x | t < g x} ^ (1 / q) * I ^ (1 / q') :=
          setLIntegral_mono' measurableSet_Ioi h3
      _ = _ := lintegral_mul_const' _ _ hI'
  by_cases hI0 : I = 0
  · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
  have hIpos : 0 < I := pos_iff_ne_zero.2 hI0
  have hIq : I = I ^ (1 / q) * I ^ (1 / q') := by
    rw [← ENNReal.rpow_add _ _ hI0 hfin, hsum, ENNReal.rpow_one]
  have hne0 : I ^ (1 / q') ≠ 0 := (ENNReal.rpow_pos hIpos hfin).ne'
  refine (ENNReal.mul_le_mul_iff_left hne0 hI').1 ?_
  calc I ^ (1 / q) * I ^ (1 / q') = I := hIq.symm
    _ ≤ _ := hJ

end RicciGeometry
