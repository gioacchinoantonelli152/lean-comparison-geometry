module

public import RicciGeometry.Analysis.HedbergWeak

/-!
# Closed form of the weak-type Hedberg estimate

`hedberg_weak_type_closed`: the bound of `hedberg_weak_type` rewritten as
`t^q μ{x ∈ B : |u x − u_{B_{R/8}(p)}| > t} ≤ D² c₁^q Cm^(q-1) R^q μ(B) (⨍_B g)^q`,
`c₁ = 9 K C K^(1-1/n)`, `q = n/(n-1)` (the exponent identity `1 + (1/n) q = q`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology NNReal

namespace RicciGeometry

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {p : X} {R : ℝ} {u g : X → ℝ} {C : ℝ} {K D : ℝ≥0}

/-- **Closed form.** -/
theorem hedberg_weak_type_closed {n : ℕ} (hn : 2 ≤ n) {Cm : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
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
      ENNReal.ofReal (D ^ 2 * ((9 * K * C * (K : ℝ) ^ (1 - 1 / (n : ℝ))) ^ hedbergExp n *
        Cm ^ (hedbergExp n - 1)) * R ^ hedbergExp n *
        μ.real (eball p (ENNReal.ofReal R)) *
        (⨍ y in eball p (ENNReal.ofReal R), g y ∂μ) ^ hedbergExp n) := by
  refine (hedberg_weak_type hn hC hR hseg hfin hmass hL hP hg0 hgi hcont hD ht).trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  set q := hedbergExp n with hq
  set A := ⨍ y in eball p (ENNReal.ofReal R), g y ∂μ with hA
  have hA0 : 0 ≤ A := average_nonneg (fun y ↦ hg0 y)
  have hCm : 1 ≤ Cm := hL.one_le hR hfin
  have hCm0 : 0 ≤ Cm := by linarith
  have hqm : q * (1 - 1 / (n : ℝ)) = 1 := hedbergExp_mul hn
  have hq0 : 0 < q := hedbergExp_pos hn
  have hθq : 1 / (n : ℝ) * q = q - 1 := by linarith
  have hVt : μ (eball p (ENNReal.ofReal R)) ≠ ∞ := (hfin p (mem_eball_self
    (ENNReal.ofReal_pos.2 hR)) R hR le_rfl).2
  have hG : ∫ y in eball p (ENNReal.ofReal R), g y ∂μ =
      μ.real (eball p (ENNReal.ofReal R)) * A := (measure_smul_setAverage _ hVt).symm
  have hc1 : 0 ≤ 9 * (K : ℝ) * C * (K : ℝ) ^ (1 - 1 / (n : ℝ)) := by positivity
  have hH : hedbergBound K C Cm R A n =
      (9 * K * C * (K : ℝ) ^ (1 - 1 / (n : ℝ))) * R * (Cm * A) ^ (1 / (n : ℝ)) := by
    unfold hedbergBound; ring
  rw [hG, hH, Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
    Real.mul_rpow hc1 hR.le, ← Real.rpow_mul (by positivity), hθq,
    Real.mul_rpow hCm0 hA0]
  have hAq : A * A ^ (q - 1) = A ^ q := by
    calc A * A ^ (q - 1) = A ^ (1 : ℝ) * A ^ (q - 1) := by rw [Real.rpow_one]
      _ = A ^ (1 + (q - 1)) := (Real.rpow_add' hA0 (ne_of_gt (by linarith))).symm
      _ = A ^ q := by congr 1; ring
  calc _ = D ^ 2 * (μ.real (eball p (ENNReal.ofReal R)) *
        ((9 * K * C * (K : ℝ) ^ (1 - 1 / (n : ℝ))) ^ q * R ^ q * Cm ^ (q - 1)) *
          (A * A ^ (q - 1))) := by ring
    _ = _ := by rw [hAq]; ring

end RicciGeometry
