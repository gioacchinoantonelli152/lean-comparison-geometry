module

public import RicciGeometry.Comparison.Lemma86

/-!
# Lemma 8.6, equality case

Lecture notes, proof of the equality in Theorem 8.5 (ii) (p. 48): "the proof of Lemma 8.6 shows"
that equality of the two ratios forces `f / g` to be constant.

* `eq_of_integral_div_integral_eq`: with `f`, `g` integrable on `[r₁, r₄]`, `g > 0` and `f / g`
  nonincreasing on `(r₁, r₄)`, equality `(∫_{r₃}^{r₄} f)/(∫_{r₃}^{r₄} g) = (∫_{r₁}^{r₂} f)/(∫_{r₁}^{r₂} g)`
  gives `f t / g t = (∫_{r₁}^{r₂} f)/(∫_{r₁}^{r₂} g)` for every `t ∈ (r₁, r₄)`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter

namespace RicciGeometry

/-- If `F ≥ 0` on `(a, b)`, `F` is integrable on `[a, b]` and `∫_a^b F = 0`, then `F` vanishes
somewhere in every nondegenerate subinterval of `(a, b)`. -/
theorem exists_eq_zero_of_integral_eq_zero {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b) (h0 : ∀ t ∈ Ioo a b, 0 ≤ F t)
    (hint : ∫ t in a..b, F t = 0) {a' b' : ℝ} (ha' : a ≤ a') (hab' : a' < b') (hb' : b' ≤ b) :
    ∃ s ∈ Ioo a' b', F s = 0 := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc a b)] F := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [(countable_singleton b).ae_notMem (volume : Measure ℝ)] with t hb ht
    exact h0 t ⟨ht.1, lt_of_le_of_ne ht.2 hb⟩
  have hz : F =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab hnn hF).1 hint
  have hsub : Ioo a' b' ⊆ Ioc a b := fun t ht ↦ ⟨ha'.trans_lt ht.1, ht.2.le.trans hb'⟩
  have hz' : F =ᵐ[volume.restrict (Ioo a' b')] 0 := ae_mono (Measure.restrict_mono hsub le_rfl) hz
  have : (ae (volume.restrict (Ioo a' b'))).NeBot :=
    ae_restrict_neBot.2 (by simpa using hab')
  obtain ⟨s, hs1, hs2⟩ := (ae_restrict_mem measurableSet_Ioo |>.and hz').exists
  exact ⟨s, hs1, hs2⟩

/-- **Lemma 8.6, equality case** (four-radius form; "the proof of Lemma 8.6 shows", p. 48).  Under
the hypotheses of the inequality, equality of the two ratios forces `f / g` to be constant on
`(r₁, r₄)`, equal to the common ratio. -/
theorem eq_of_integral_div_integral_eq {f g : ℝ → ℝ} {r₁ r₂ r₃ r₄ : ℝ}
    (h12 : r₁ < r₂) (h23 : r₂ ≤ r₃) (h34 : r₃ < r₄)
    (hf : IntervalIntegrable f volume r₁ r₄) (hg : IntervalIntegrable g volume r₁ r₄)
    (hg0 : ∀ t ∈ Ioo r₁ r₄, 0 < g t) (hfg : AntitoneOn (fun t ↦ f t / g t) (Ioo r₁ r₄))
    (heq : (∫ t in r₃..r₄, f t) / (∫ t in r₃..r₄, g t) =
      (∫ t in r₁..r₂, f t) / (∫ t in r₁..r₂, g t)) :
    ∀ t ∈ Ioo r₁ r₄, f t / g t = (∫ t in r₁..r₂, f t) / (∫ t in r₁..r₂, g t) := by
  have hsub : ∀ {φ : ℝ → ℝ} {a b : ℝ}, IntervalIntegrable φ volume r₁ r₄ → r₁ ≤ a → a ≤ b →
      b ≤ r₄ → IntervalIntegrable φ volume a b := by
    intro φ a b hφ ha hab hb
    refine hφ.mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
    exact Icc_subset_Icc ha hb
  have h24 : r₂ ≤ r₄ := h23.trans h34.le
  have hf12 := hsub hf le_rfl h12.le h24
  have hg12 := hsub hg le_rfl h12.le h24
  have hf34 := hsub hf (h12.le.trans h23) h34.le le_rfl
  have hg34 := hsub hg (h12.le.trans h23) h34.le le_rfl
  have hr3 : r₃ ∈ Ioo r₁ r₄ := ⟨h12.trans_le h23, h34⟩
  set ρ := f r₃ / g r₃ with hρ
  have hD : 0 < ∫ t in r₁..r₂, g t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hg12
      (fun t ht ↦ hg0 t ⟨ht.1, ht.2.trans_le h24⟩) h12
  have hB : 0 < ∫ t in r₃..r₄, g t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hg34
      (fun t ht ↦ hg0 t ⟨(h12.trans_le h23).trans ht.1, ht.2⟩) h34
  have h1 : ρ * ∫ t in r₁..r₂, g t ≤ ∫ t in r₁..r₂, f t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo h12.le (hg12.const_mul ρ) hf12 ?_
    intro t ht
    have ht' : t ∈ Ioo r₁ r₄ := ⟨ht.1, ht.2.trans_le h24⟩
    have := hfg ht' hr3 (ht.2.le.trans h23)
    rwa [le_div_iff₀ (hg0 t ht')] at this
  have h2 : ∫ t in r₃..r₄, f t ≤ ρ * ∫ t in r₃..r₄, g t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo h34.le hf34 (hg34.const_mul ρ) ?_
    intro t ht
    have ht' : t ∈ Ioo r₁ r₄ := ⟨(h12.trans_le h23).trans ht.1, ht.2⟩
    have := hfg hr3 ht' ht.1.le
    rwa [div_le_iff₀ (hg0 t ht')] at this
  rw [div_eq_div_iff hB.ne' hD.ne'] at heq
  -- equality in both integral inequalities
  have e1 : ρ * ∫ t in r₁..r₂, g t = ∫ t in r₁..r₂, f t := by
    refine le_antisymm h1 ?_
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul_of_nonneg_right h2 hD.le, mul_lt_mul_of_pos_right hlt hB]
  have e2 : ∫ t in r₃..r₄, f t = ρ * ∫ t in r₃..r₄, g t := by
    refine le_antisymm h2 ?_
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul_of_nonneg_right h1 hB.le, mul_lt_mul_of_pos_right hlt hD]
  have hρe : ρ = (∫ t in r₁..r₂, f t) / (∫ t in r₁..r₂, g t) := by
    rw [eq_div_iff hD.ne', e1]
  -- the nonnegative differences vanish
  have hint12 : ∫ t in r₁..r₂, (f t - ρ * g t) = 0 := by
    rw [intervalIntegral.integral_sub hf12 (hg12.const_mul ρ), intervalIntegral.integral_const_mul,
      ← e1, sub_self]
  have hint34 : ∫ t in r₃..r₄, (ρ * g t - f t) = 0 := by
    rw [intervalIntegral.integral_sub (hg34.const_mul ρ) hf34, intervalIntegral.integral_const_mul,
      ← e2, sub_self]
  have hF12 : ∀ t ∈ Ioo r₁ r₂, 0 ≤ f t - ρ * g t := by
    intro t ht
    have ht' : t ∈ Ioo r₁ r₄ := ⟨ht.1, ht.2.trans_le h24⟩
    have := hfg ht' hr3 (ht.2.le.trans h23)
    rw [le_div_iff₀ (hg0 t ht')] at this
    linarith
  have hF34 : ∀ t ∈ Ioo r₃ r₄, 0 ≤ ρ * g t - f t := by
    intro t ht
    have ht' : t ∈ Ioo r₁ r₄ := ⟨(h12.trans_le h23).trans ht.1, ht.2⟩
    have := hfg hr3 ht' ht.1.le
    rw [div_le_iff₀ (hg0 t ht')] at this
    linarith
  have hzero : ∀ s ∈ Ioo r₁ r₄, (f s - ρ * g s = 0 ∨ ρ * g s - f s = 0) → f s / g s = ρ := by
    intro s hs h
    rw [div_eq_iff (hg0 s hs).ne']
    rcases h with h | h <;> linarith
  intro t ht
  rw [← hρe]
  rcases le_or_gt t r₃ with htr | htr
  · obtain ⟨s, hs, hs0⟩ := exists_eq_zero_of_integral_eq_zero h12.le
      (hf12.sub (hg12.const_mul ρ)) hF12 hint12 (le_refl r₁) (lt_min ht.1 h12)
      (min_le_right _ _)
    have hs' : s ∈ Ioo r₁ r₄ := ⟨hs.1, hs.2.trans_le ((min_le_right _ _).trans h24)⟩
    have hst : s ≤ t := hs.2.le.trans (min_le_left _ _)
    have h1' := hfg hs' ht hst
    have h2' := hfg ht hr3 htr
    have := hzero s hs' (Or.inl hs0)
    simp only at h1' h2'
    exact le_antisymm (this ▸ h1') h2'
  · obtain ⟨s, hs, hs0⟩ := exists_eq_zero_of_integral_eq_zero h34.le
      (hg34.const_mul ρ |>.sub hf34) hF34 hint34 htr.le ht.2 le_rfl
    have hs' : s ∈ Ioo r₁ r₄ := ⟨ht.1.trans hs.1, hs.2⟩
    have h1' := hfg ht hs' hs.1.le
    have h2' := hfg hr3 ht htr.le
    have := hzero s hs' (Or.inr hs0)
    simp only at h1' h2'
    exact le_antisymm h2' (this ▸ h1')

end RicciGeometry
