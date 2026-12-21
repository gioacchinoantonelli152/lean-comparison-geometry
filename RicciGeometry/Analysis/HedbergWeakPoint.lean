module

public import RicciGeometry.Analysis.HedbergWeakBound
public import RicciGeometry.Analysis.HedbergWeakSum

/-!
# The pointwise Hedberg estimate

Abstract metric-measure level. For `x ∈ B_R(p)` with `𝓜 g̃ (x) < ∞`, where `g̃ = 1_B g`:
`|u(x) − u_{B_{R/8}(p)}| ≤ 9 K C R K^(1-1/n) (Cm ⨍_B g)^(1/n) 𝓜 g̃ (x)^(1-1/n)`
(`hedberg_pointwise`), in `[0, ∞]`. Hypotheses: those of `hedberg_chain_bound`, the mass lower bound
`HedbergLower` with exponent `n ≥ 2`, `g ≥ 0` integrable on `B`, and `0 ≤ C`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology NNReal

namespace RicciGeometry

/-- The constant of the pointwise Hedberg estimate:
`9 K C R K^(1-1/n) (Cm A)^(1/n)` (`A = ⨍_B g`). -/
def hedbergBound (K C Cm R A : ℝ) (n : ℕ) : ℝ :=
  9 * K * C * R * K ^ (1 - 1 / (n : ℝ)) * (Cm * A) ^ (1 / (n : ℝ))

/-- `∑ f i ≤ 8 a^(1-1/n) b^(1/n)` for `a, b ≥ 0` (the degenerate cases included). -/
theorem tsum_ofReal_le_of_min_nonneg {n : ℕ} (hn : 2 ≤ n) {a b s₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs₀ : 0 < s₀) (f : ℕ → ℝ)
    (hf : ∀ i, f i ≤ min (a * ((3 / 4 : ℝ) ^ i * s₀)) (b / ((3 / 4 : ℝ) ^ i * s₀) ^ (n - 1))) :
    ∑' i : ℕ, ENNReal.ofReal (f i) ≤
      ENNReal.ofReal (8 * (a ^ (1 - 1 / (n : ℝ)) * b ^ (1 / (n : ℝ)))) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ : (0 : ℝ) < 1 / n := by positivity
  have hθ1 : 0 < 1 - 1 / (n : ℝ) := by
    have : (1 : ℝ) / n ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hn
    linarith
  have hzero : (∀ i, f i ≤ 0) → ∑' i : ℕ, ENNReal.ofReal (f i) ≤
      ENNReal.ofReal (8 * (a ^ (1 - 1 / (n : ℝ)) * b ^ (1 / (n : ℝ)))) := fun h ↦ by
    simp [ENNReal.ofReal_of_nonpos (h _)]
  rcases ha.eq_or_lt with rfl | ha'
  · exact hzero fun i ↦ (hf i).trans ((min_le_left _ _).trans (by simp))
  rcases hb.eq_or_lt with rfl | hb'
  · exact hzero fun i ↦ (hf i).trans ((min_le_right _ _).trans (by simp))
  refine (tsum_ofReal_le_of_min hn ha' hb' hs₀ f hf).trans (le_of_eq ?_)
  congr 2
  rw [Real.div_rpow hb'.le ha'.le]
  have : a ^ (1 - 1 / (n : ℝ)) = a / a ^ (1 / (n : ℝ)) := by
    rw [Real.rpow_sub ha', Real.rpow_one]
  rw [this]
  have : 0 < a ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos ha' _
  field_simp

section Pointwise

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {p : X} {R : ℝ} {u g : X → ℝ} {C : ℝ} {K : ℝ≥0}

/-- **Pointwise Hedberg estimate.** -/
theorem hedberg_pointwise {n : ℕ} (hn : 2 ≤ n) {Cm : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hseg : HedbergSegments p R) (hfin : HedbergFinite μ p R) (hmass : HedbergMass μ p R K)
    (hL : HedbergLower μ p R n Cm) (hP : HedbergPoincare μ p R u g C) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : IntegrableOn g (eball p (ENNReal.ofReal R)) μ) {x : X}
    (hx : x ∈ eball p (ENNReal.ofReal R)) (hu : ContinuousAt u x)
    (hM : localMaximalFunction μ ((eball p (ENNReal.ofReal R)).indicator g) R x ≠ ∞) :
    ENNReal.ofReal |u x - ⨍ y in eball p (ENNReal.ofReal (R / 8)), u y ∂μ| ≤
      ENNReal.ofReal (hedbergBound K C Cm R (⨍ y in eball p (ENNReal.ofReal R), g y ∂μ) n *
        (localMaximalFunction μ ((eball p (ENNReal.ofReal R)).indicator g) R x).toReal ^
          (1 - 1 / (n : ℝ))) := by
  obtain ⟨s₀, z, hch, hbound⟩ := hedberg_chain_bound hR hseg hfin hmass hP hx hu
  obtain ⟨hs8, hs₀R, hz0, hzp, hxz, hzz⟩ := hch
  have hs₀ : 0 < s₀ := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ : (0 : ℝ) < 1 / n := by positivity
  have hθ1 : 0 < 1 - 1 / (n : ℝ) := by
    have : (1 : ℝ) / n ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hn
    linarith
  set s : ℕ → ℝ := fun i ↦ (3 / 4) ^ i * s₀ with hs
  have hs0 : ∀ i, 0 < s i := fun i ↦ by simp only [hs]; positivity
  have hsle : ∀ i, s i ≤ s₀ := fun i ↦ by
    have := pow_le_one₀ (n := i) (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    simp only [hs]; nlinarith
  have hsR : ∀ i, s i ≤ R := fun i ↦ by linarith [hsle i]
  have hzB : ∀ i, z i ∈ eball p (ENNReal.ofReal R) := fun i ↦ by
    rw [mem_eball]
    exact lt_of_le_of_lt (hzp i) ((ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith [hs0 i]))
  have hbig : ∀ i, eball (z i) (ENNReal.ofReal (s i)) ⊆ eball p (ENNReal.ofReal R) := fun i ↦
    eball_subset_eball_of_edist_le (hzp i) (by linarith [hsR i]) (hs0 i).le
      (by simp only [hs]; linarith)
  have hp : p ∈ eball p (ENNReal.ofReal R) := mem_eball_self (ENNReal.ofReal_pos.2 hR)
  set 𝓜 := localMaximalFunction μ ((eball p (ENNReal.ofReal R)).indicator g) R x with h𝓜
  set m : ℝ := 𝓜.toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  set A : ℝ := ⨍ y in eball p (ENNReal.ofReal R), g y ∂μ with hA
  have hA0 : 0 ≤ A := average_nonneg (fun y ↦ hg0 y)
  have hCm := hL.one_le hR hfin
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have conv : ∀ {a : ℝ}, ENNReal.ofReal a ≤ K * 𝓜 → a ≤ K * m := fun {a} h ↦ by
    have := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hM)).1 h
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at this
  have hAi1 : ∀ i, ⨍ y in eball (z i) (ENNReal.ofReal (s i)), g y ∂μ ≤ K * m := fun i ↦
    conv (ofReal_setAverage_le_mul_localMaximalFunction hfin hmass hg0 hgi hx (hzB i) (hs0 i)
      (hsR i) (hxz i) (hbig i))
  have hAK : A ≤ K * m :=
    conv (ofReal_setAverage_le_mul_localMaximalFunction hfin hmass hg0 hgi hx hp hR le_rfl
      hx.le subset_rfl)
  have hAi2 : ∀ i, ⨍ y in eball (z i) (ENNReal.ofReal (s i)), g y ∂μ ≤ Cm * (R / s i) ^ n * A :=
    fun i ↦ setAverage_le_mul_setAverage hR hfin hL hg0 hgi (hzB i) (hs0 i) (hsR i) (hbig i)
  -- the terms
  set a : ℝ := K * C * (K * m) with ha
  set b : ℝ := K * C * (Cm * R ^ n * A) with hb
  have ha0 : 0 ≤ a := by positivity
  have hCm0 : 0 ≤ Cm := by linarith
  have hb0 : 0 ≤ b := by positivity
  have hterm : ∀ i, K * C * ((3 / 4 : ℝ) ^ i * s₀) *
      ⨍ y in eball (z i) (ENNReal.ofReal ((3 / 4 : ℝ) ^ i * s₀)), g y ∂μ ≤
        min (a * ((3 / 4 : ℝ) ^ i * s₀)) (b / ((3 / 4 : ℝ) ^ i * s₀) ^ (n - 1)) := fun i ↦ by
    have h0 : 0 < s i := hs0 i
    have hKC : 0 ≤ (K : ℝ) * C := by positivity
    refine le_min ?_ ?_
    · calc _ ≤ K * C * s i * (K * m) := by gcongr; exact hAi1 i
        _ = _ := by simp only [ha, hs]; ring
    · calc _ ≤ K * C * s i * (Cm * (R / s i) ^ n * A) := by gcongr; exact hAi2 i
        _ = _ := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          simp only [hb, hs, Nat.add_sub_cancel] at h0 ⊢
          generalize (3 / 4 : ℝ) ^ i * s₀ = t at h0 ⊢
          rw [div_pow]
          field_simp
          ring
  have htsum := tsum_ofReal_le_of_min_nonneg hn ha0 hb0 hs₀
    (fun i ↦ K * C * ((3 / 4 : ℝ) ^ i * s₀) *
      ⨍ y in eball (z i) (ENNReal.ofReal ((3 / 4 : ℝ) ^ i * s₀)), g y ∂μ) hterm
  -- the closed form
  set M : ℝ := K * C * R * ((K * m) ^ (1 - 1 / (n : ℝ)) * (Cm * A) ^ (1 / (n : ℝ))) with hMdef
  have hKC : 0 ≤ (K : ℝ) * C := by positivity
  have hKm : 0 ≤ (K : ℝ) * m := by positivity
  have hident : a ^ (1 - 1 / (n : ℝ)) * b ^ (1 / (n : ℝ)) = M := by
    have e1 : a ^ (1 - 1 / (n : ℝ)) = (K * C) ^ (1 - 1 / (n : ℝ)) * (K * m) ^ (1 - 1 / (n : ℝ)) :=
      Real.mul_rpow hKC hKm
    have e2 : b ^ (1 / (n : ℝ)) =
        (K * C) ^ (1 / (n : ℝ)) * (R * (Cm * A) ^ (1 / (n : ℝ))) := by
      have : Cm * R ^ n * A = R ^ n * (Cm * A) := by ring
      rw [hb, this, Real.mul_rpow hKC (by positivity), Real.mul_rpow (pow_nonneg hR.le n) (mul_nonneg hCm0 hA0),
        ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      have : (n : ℝ) * (1 / n) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have e3 : (K * C : ℝ) ^ (1 - 1 / (n : ℝ)) * (K * C) ^ (1 / (n : ℝ)) = K * C := by
      rw [← Real.rpow_add' hKC (by linarith), show 1 - 1 / (n : ℝ) + 1 / n = 1 by ring,
        Real.rpow_one]
    rw [e1, e2, hMdef]
    calc _ = ((K * C) ^ (1 - 1 / (n : ℝ)) * (K * C) ^ (1 / (n : ℝ))) *
          (R * ((K * m) ^ (1 - 1 / (n : ℝ)) * (Cm * A) ^ (1 / (n : ℝ)))) := by ring
      _ = _ := by rw [e3]; ring
  have hlast : ENNReal.ofReal (K * C * R * A) ≤ ENNReal.ofReal M := by
    apply ENNReal.ofReal_le_ofReal
    have hA1 : A = A ^ (1 - 1 / (n : ℝ)) * A ^ (1 / (n : ℝ)) := by
      rw [← Real.rpow_add' hA0 (by linarith), show 1 - 1 / (n : ℝ) + 1 / n = 1 by ring,
        Real.rpow_one]
    have h1 : A ^ (1 - 1 / (n : ℝ)) ≤ (K * m) ^ (1 - 1 / (n : ℝ)) :=
      Real.rpow_le_rpow hA0 hAK hθ1.le
    have h2 : A ^ (1 / (n : ℝ)) ≤ (Cm * A) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow hA0 (by nlinarith) hθ.le
    have h3 : A ≤ (K * m) ^ (1 - 1 / (n : ℝ)) * (Cm * A) ^ (1 / (n : ℝ)) := by
      calc A = A ^ (1 - 1 / (n : ℝ)) * A ^ (1 / (n : ℝ)) := hA1
        _ ≤ _ := by gcongr
    rw [hMdef]
    have : 0 ≤ (K : ℝ) * C * R := by positivity
    calc (K : ℝ) * C * R * A ≤ K * C * R * _ := mul_le_mul_of_nonneg_left h3 this
      _ = _ := by ring
  have hfinal : hedbergBound K C Cm R A n * m ^ (1 - 1 / (n : ℝ)) = 9 * M := by
    rw [hedbergBound, hMdef, Real.mul_rpow hK hm0]
    ring
  rw [hfinal]
  refine hbound.trans ?_
  calc _ ≤ ENNReal.ofReal (8 * M) + ENNReal.ofReal M := by
        rw [← hident]; exact add_le_add htsum (by rw [hident]; exact hlast)
    _ = ENNReal.ofReal (9 * M) := by
        have hM0 : 0 ≤ M := by rw [hMdef]; positivity
        rw [← ENNReal.ofReal_add (by positivity) hM0]; ring_nf

end Pointwise

end RicciGeometry
