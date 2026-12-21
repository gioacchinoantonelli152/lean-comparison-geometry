module

public import RicciGeometry.Analysis.HedbergWeakPoint
public import RicciGeometry.Analysis.HedbergWeakType

/-!
# The weak-type Hedberg estimate (abstract core)

Abstract metric-measure level. Under the hypotheses of `hedberg_pointwise` (chain: `HedbergSegments`,
`HedbergFinite`, `HedbergMass`, `HedbergPoincare` with `0 ≤ C`; mass lower bound `HedbergLower` with
exponent `n ≥ 2`; `g ≥ 0` integrable on `B = B_R(p)`; `u` continuous on `B`) and the doubling
inequality `μ(B_{2s}(x)) ≤ D μ(B_s(x))` for `0 < s ≤ 4R`:

`t^q μ{x ∈ B : |u x − u_{B_{R/8}(p)}| > t} ≤ D² ∫_B g · H^q`, `q = n/(n-1)`,
`H = hedbergBound K C Cm R (⨍_B g) n`   (`hedberg_weak_type`),

and in closed form `≤ D² c₁^q Cm^(q-1) R^q μ(B) (⨍_B g)^q`, `c₁ = 9 K C K^(1-1/n)`
(`hedberg_weak_type_closed`), the right side of Lemma 14.9 up to constants.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology NNReal

namespace RicciGeometry

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {p : X} {R : ℝ} {u g : X → ℝ} {C : ℝ} {K D : ℝ≥0}

/-- `∫ ‖1_B g‖ = ∫_B g` for `g ≥ 0` integrable on `B`. -/
theorem lintegral_enorm_indicator_eq {B : Set X} (hB : MeasurableSet B) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : IntegrableOn g B μ) :
    ∫⁻ x, ‖B.indicator g x‖ₑ ∂μ = ENNReal.ofReal (∫ y in B, g y ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator hB]
  exact setLIntegral_congr_fun hB fun y _ ↦ Real.enorm_of_nonneg (hg0 y)

/-- **The weak-type Hedberg estimate.** -/
theorem hedberg_weak_type {n : ℕ} (hn : 2 ≤ n) {Cm : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hseg : HedbergSegments p R) (hfin : HedbergFinite μ p R) (hmass : HedbergMass μ p R K)
    (hL : HedbergLower μ p R n Cm) (hP : HedbergPoincare μ p R u g C) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : IntegrableOn g (eball p (ENNReal.ofReal R)) μ)
    (hcont : ∀ x ∈ eball p (ENNReal.ofReal R), ContinuousAt u x)
    (hD : ∀ x : X, ∀ s : ℝ, 0 < s → s ≤ 4 * R →
      μ (eball x (ENNReal.ofReal (2 * s))) ≤ (D : ℝ≥0∞) * μ (eball x (ENNReal.ofReal s)))
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ hedbergExp n) *
        μ {x | x ∈ eball p (ENNReal.ofReal R) ∧
          t < |u x - ⨍ y in eball p (ENNReal.ofReal (R / 8)), u y ∂μ|} ≤
      ENNReal.ofReal (D ^ 2 * ((∫ y in eball p (ENNReal.ofReal R), g y ∂μ) *
        hedbergBound K C Cm R (⨍ y in eball p (ENNReal.ofReal R), g y ∂μ) n ^ hedbergExp n)) := by
  have hB : MeasurableSet (eball p (ENNReal.ofReal R)) := measurableSet_eball
  have hCm := hL.one_le hR hfin
  have hH : 0 ≤ hedbergBound K C Cm R (⨍ y in eball p (ENNReal.ofReal R), g y ∂μ) n := by
    have hA0 : 0 ≤ ⨍ y in eball p (ENNReal.ofReal R), g y ∂μ := average_nonneg (fun y ↦ hg0 y)
    unfold hedbergBound
    have : 0 ≤ Cm := by linarith
    positivity
  refine weak_type_of_pointwise (F := (eball p (ENNReal.ofReal R)).indicator g) hn hD hH
    (integral_nonneg hg0) (lintegral_enorm_indicator_eq hB hg0 hgi).le (fun x hx hM ↦ ?_) ht
  have := hedberg_pointwise hn hC hR hseg hfin hmass hL hP hg0 hgi hx (hcont x hx) hM
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hH (Real.rpow_nonneg ENNReal.toReal_nonneg _))).1
    this

end RicciGeometry
