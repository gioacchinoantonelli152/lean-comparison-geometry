module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Lemma 8.6 (Cheeger–Gromov–Taylor)

Lecture notes, Lemma 8.6 (p. 48), with the correction ruled by the author on 2026-11-25:
`g > 0`, and `f`, `g` integrable (`g ∈ L¹_loc([0, ∞))`, like `f`).

* `integral_div_integral_le_of_antitoneOn`: the four-radius ratio inequality on an interval
  `[r₁, r₄]`, with `f`, `g` integrable on it, `g > 0` and `f / g` nonincreasing on `(r₁, r₄)`;
* `lemma86` (**Lemma 8.6**): for `f, g ∈ L¹_loc([0, ∞))`, `g > 0` on `(0, ∞)` and `f / g`
  nonincreasing on `(0, ∞)` (pointwise, for the given functions), for every
  `0 ≤ r₁ < r₂ ≤ r₃ < r₄`:
  `(∫_{r₃}^{r₄} f) / (∫_{r₃}^{r₄} g) ≤ (∫_{r₁}^{r₂} f) / (∫_{r₁}^{r₂} g)`.

The proof is the one printed in the notes.
-/

public section

noncomputable section

open Set MeasureTheory

namespace RicciGeometry

/-- **Four-radius ratio inequality on an interval.** If `f`, `g` are integrable on `[r₁, r₄]`,
`g > 0` on `(r₁, r₄)` and `f / g` is nonincreasing on `(r₁, r₄)`, then for `r₁ < r₂ ≤ r₃ < r₄`:
`(∫_{r₃}^{r₄} f) / (∫_{r₃}^{r₄} g) ≤ (∫_{r₁}^{r₂} f) / (∫_{r₁}^{r₂} g)`. -/
theorem integral_div_integral_le_of_antitoneOn {f g : ℝ → ℝ} {r₁ r₂ r₃ r₄ : ℝ}
    (h12 : r₁ < r₂) (h23 : r₂ ≤ r₃) (h34 : r₃ < r₄)
    (hf : IntervalIntegrable f volume r₁ r₄) (hg : IntervalIntegrable g volume r₁ r₄)
    (hg0 : ∀ t ∈ Ioo r₁ r₄, 0 < g t) (hfg : AntitoneOn (fun t ↦ f t / g t) (Ioo r₁ r₄)) :
    (∫ t in r₃..r₄, f t) / (∫ t in r₃..r₄, g t) ≤
      (∫ t in r₁..r₂, f t) / (∫ t in r₁..r₂, g t) := by
  have hsub : ∀ {φ : ℝ → ℝ} {a b : ℝ}, IntervalIntegrable φ volume r₁ r₄ → r₁ ≤ a → a ≤ b →
      b ≤ r₄ → IntervalIntegrable φ volume a b := by
    intro φ a b hφ ha hab hb
    refine hφ.mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
    exact Icc_subset_Icc ha hb
  have h14 : r₁ < r₄ := h12.trans_le (h23.trans h34.le)
  have hf12 := hsub hf le_rfl h12.le (h23.trans h34.le)
  have hg12 := hsub hg le_rfl h12.le (h23.trans h34.le)
  have hf34 := hsub hf (h12.le.trans h23) h34.le le_rfl
  have hg34 := hsub hg (h12.le.trans h23) h34.le le_rfl
  have hr3 : r₃ ∈ Ioo r₁ r₄ := ⟨h12.trans_le h23, h34⟩
  set ρ := f r₃ / g r₃
  have hD : 0 < ∫ t in r₁..r₂, g t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hg12
      (fun t ht ↦ hg0 t ⟨ht.1, ht.2.trans_le (h23.trans h34.le)⟩) h12
  have hB : 0 < ∫ t in r₃..r₄, g t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hg34
      (fun t ht ↦ hg0 t ⟨(h12.trans_le h23).trans ht.1, ht.2⟩) h34
  have h1 : ρ * ∫ t in r₁..r₂, g t ≤ ∫ t in r₁..r₂, f t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo h12.le (hg12.const_mul ρ) hf12 ?_
    intro t ht
    have ht' : t ∈ Ioo r₁ r₄ := ⟨ht.1, ht.2.trans_le (h23.trans h34.le)⟩
    have := hfg ht' hr3 (ht.2.le.trans h23)
    rwa [le_div_iff₀ (hg0 t ht')] at this
  have h2 : ∫ t in r₃..r₄, f t ≤ ρ * ∫ t in r₃..r₄, g t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo h34.le hf34 (hg34.const_mul ρ) ?_
    intro t ht
    have ht' : t ∈ Ioo r₁ r₄ := ⟨(h12.trans_le h23).trans ht.1, ht.2⟩
    have := hfg hr3 ht' ht.1.le
    rwa [div_le_iff₀ (hg0 t ht')] at this
  rw [div_le_div_iff₀ hB hD]
  nlinarith [mul_le_mul_of_nonneg_right h2 hD.le, mul_le_mul_of_nonneg_right h1 hB.le]

/-- **Lemma 8.6 (Cheeger–Gromov–Taylor)**, corrected as ruled on 2026-11-25. Let
`f, g ∈ L¹_loc([0, ∞))` with `g > 0` on `(0, ∞)`, and suppose that `f / g` is nonincreasing on
`(0, ∞)`. Then for every `0 ≤ r₁ < r₂ ≤ r₃ < r₄`:
`(∫_{r₃}^{r₄} f) / (∫_{r₃}^{r₄} g) ≤ (∫_{r₁}^{r₂} f) / (∫_{r₁}^{r₂} g)`. -/
theorem lemma86 {f g : ℝ → ℝ} (hf : LocallyIntegrableOn f (Ici 0))
    (hg : LocallyIntegrableOn g (Ici 0)) (hg0 : ∀ t ∈ Ioi (0 : ℝ), 0 < g t)
    (hfg : AntitoneOn (fun t ↦ f t / g t) (Ioi 0))
    {r₁ r₂ r₃ r₄ : ℝ} (h01 : 0 ≤ r₁) (h12 : r₁ < r₂) (h23 : r₂ ≤ r₃) (h34 : r₃ < r₄) :
    (∫ t in r₃..r₄, f t) / (∫ t in r₃..r₄, g t) ≤
      (∫ t in r₁..r₂, f t) / (∫ t in r₁..r₂, g t) := by
  have h14 : r₁ ≤ r₄ := (h12.trans_le (h23.trans h34.le)).le
  have hsub : Icc r₁ r₄ ⊆ Ici 0 := fun t ht ↦ h01.trans ht.1
  have hint : ∀ {φ : ℝ → ℝ}, LocallyIntegrableOn φ (Ici 0) →
      IntervalIntegrable φ volume r₁ r₄ := fun hφ ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le h14).mpr
      (hφ.integrableOn_compact_subset hsub isCompact_Icc)
  refine integral_div_integral_le_of_antitoneOn h12 h23 h34 (hint hf) (hint hg)
    (fun t ht ↦ hg0 t (h01.trans_lt ht.1))
    (hfg.mono fun t ht ↦ (h01.trans_lt ht.1 : (0 : ℝ) < t))

end RicciGeometry
