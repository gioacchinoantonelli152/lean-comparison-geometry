module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Uniform samples on sets and averaged bounds (QS assembly)

Each net point carries an independent sample
uniformly distributed on a small ball. `smpl μ B = (μ B)⁻¹ • μ|_B` is a probability measure when
`0 < μ B < ∞` (`isProbabilityMeasure_smpl`); `lintegral_smpl_smpl` writes a double average as a
product integral; `avg_two_le` and `avg_one_le` turn the averaged instance bounds (with a
Bishop–Gromov comparison `V ≤ C μ B`) into explicit real bounds.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace IntermediateCurvature

variable {X : Type*} [MeasurableSpace X]

/-- The normalized restriction `(μ B)⁻¹ • μ|_B`. -/
def smpl (μ : Measure X) (B : Set X) : Measure X := (μ B)⁻¹ • μ.restrict B

theorem isProbabilityMeasure_smpl {μ : Measure X} {B : Set X} (h0 : μ B ≠ 0) (htop : μ B ≠ ⊤) :
    IsProbabilityMeasure (smpl μ B) :=
  ⟨by rw [smpl, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 htop]⟩

theorem lintegral_smpl (μ : Measure X) (B : Set X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂smpl μ B = (μ B)⁻¹ * ∫⁻ x in B, f x ∂μ := by
  rw [smpl, lintegral_smul_measure, smul_eq_mul]

theorem lintegral_smpl_smpl (μ : Measure X) [SFinite μ] (B₁ B₂ : Set X) {F : X → X → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x, ∫⁻ y, F x y ∂smpl μ B₂ ∂smpl μ B₁ =
      (μ B₁)⁻¹ * ((μ B₂)⁻¹ * ∫⁻ p in B₁ ×ˢ B₂, F p.1 p.2 ∂(μ.prod μ)) := by
  simp only [lintegral_smpl]
  congr 1
  have hm : Measurable fun x ↦ ∫⁻ y in B₂, F x y ∂μ := hF.lintegral_prod_right'
  rw [lintegral_const_mul _ hm, ← Measure.prod_restrict,
    lintegral_prod (fun p : X × X ↦ F p.1 p.2) hF.aemeasurable]

/-- The two-sample averaged bound. -/
theorem avg_two_le {a b V D : ℝ≥0∞} {X Y C α : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hα : 0 ≤ α) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hVa : V ≤ ENNReal.ofReal C * a) (hVb : V ≤ ENNReal.ofReal C * b)
    (hD : D ≤ ENNReal.ofReal α * V) :
    a⁻¹ * (b⁻¹ * ((ENNReal.ofReal X * (a + b) + ENNReal.ofReal Y * a) * D)) ≤
      ENNReal.ofReal ((2 * X + Y) * C * α) := by
  have key : ∀ c : ℝ≥0∞, c ≠ 0 → c ≠ ⊤ → V ≤ ENNReal.ofReal C * c →
      c⁻¹ * D ≤ ENNReal.ofReal (C * α) := fun c hc0 hc hV ↦ by
    calc c⁻¹ * D ≤ c⁻¹ * (ENNReal.ofReal α * (ENNReal.ofReal C * c)) :=
          mul_le_mul_right (hD.trans (mul_le_mul_right hV _)) _
      _ = ENNReal.ofReal α * ENNReal.ofReal C * (c⁻¹ * c) := by ring
      _ = ENNReal.ofReal (C * α) := by
          rw [ENNReal.inv_mul_cancel hc0 hc, mul_one, ← ENNReal.ofReal_mul hα, mul_comm]
  have e : a⁻¹ * (b⁻¹ * ((ENNReal.ofReal X * (a + b) + ENNReal.ofReal Y * a) * D)) =
      ENNReal.ofReal X * (b⁻¹ * D) * (a⁻¹ * a) + ENNReal.ofReal X * (a⁻¹ * D) * (b⁻¹ * b) +
        ENNReal.ofReal Y * (b⁻¹ * D) * (a⁻¹ * a) := by ring
  rw [e, ENNReal.inv_mul_cancel ha0 ha, ENNReal.inv_mul_cancel hb0 hb, mul_one, mul_one, mul_one]
  calc ENNReal.ofReal X * (b⁻¹ * D) + ENNReal.ofReal X * (a⁻¹ * D) + ENNReal.ofReal Y * (b⁻¹ * D)
      ≤ ENNReal.ofReal X * ENNReal.ofReal (C * α) + ENNReal.ofReal X * ENNReal.ofReal (C * α) +
          ENNReal.ofReal Y * ENNReal.ofReal (C * α) := by
        gcongr
        · exact key b hb0 hb hVb
        · exact key a ha0 ha hVa
        · exact key b hb0 hb hVb
    _ = ENNReal.ofReal ((2 * X + Y) * C * α) := by
        rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul hY, ← ENNReal.ofReal_add
          (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- The one-sample averaged bound. -/
theorem avg_one_le {a V D : ℝ≥0∞} {Z C α : ℝ} (hZ : 0 ≤ Z) (hC : 0 ≤ C) (ha0 : a ≠ 0)
    (ha : a ≠ ⊤) (hVa : V ≤ ENNReal.ofReal C * a) (hD : D ≤ ENNReal.ofReal α * V) :
    a⁻¹ * (ENNReal.ofReal Z * D) ≤ ENNReal.ofReal (Z * C * α) := by
  calc a⁻¹ * (ENNReal.ofReal Z * D)
      ≤ a⁻¹ * (ENNReal.ofReal Z * (ENNReal.ofReal α * (ENNReal.ofReal C * a))) :=
        mul_le_mul_right (mul_le_mul_right (hD.trans (mul_le_mul_right hVa _)) _) _
    _ = ENNReal.ofReal Z * ENNReal.ofReal C * ENNReal.ofReal α * (a⁻¹ * a) := by ring
    _ = ENNReal.ofReal (Z * C * α) := by
        rw [ENNReal.inv_mul_cancel ha0 ha, mul_one, ← ENNReal.ofReal_mul hZ,
          ← ENNReal.ofReal_mul (mul_nonneg hZ hC)]

end IntermediateCurvature
