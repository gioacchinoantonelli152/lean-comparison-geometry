module

public import RicciGeometry.Analysis.MoserIteration
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Moser iteration, abstract form (Step 4 of Theorem 15.14, lintegral / essential-supremum version)

The proof of Step 4 (lecture notes, Theorem 15.14, p. 92-93, inequality (16)) uses only the reverse
Hölder inequality of Step 3 (15) for nested sets; it is stated here without any geometry or
regularity of `u`, for a measure `μ` on an abstract measurable space, an increasing family of
sets `S s` (the balls `B_s(p)`), a measurable `f : X → ℝ≥0∞` (read `f = |u|`) and the average
normalisation `V` (read `V = μ(B_r(p))`), all in `ℝ≥0∞`, so that no integrability is assumed.

* `essSup_le_of_lintegral_rpow_le`: if `(c ∫⁻ f^{b_j} dν)^{1/b_j} ≤ D` for exponents `b_j → ∞`, then
  `ess sup_ν f ≤ D`.
* `le_moser_sup_abstract` (Step 4): if for `a ≤ ρ < σ < r` and `β ≥ 2`
  `(V⁻¹ ∫⁻_{S ρ} f^{qβ})^{1/q} ≤ A β (r/(σ−ρ))² V⁻¹ ∫⁻_{S σ} f^β` (`q = sobExp n`, `A = moserA n`),
  then `ess sup_{S ρ} f ≤ moserB n (r/(σ−ρ))^ν (V⁻¹ ∫⁻_{S σ} f²)^{1/2}`, `ν = sobNu n`.
* `le_moser_sup_abstract_eLpNorm`: the same for `f = ‖u‖ₑ`, with `eLpNorm u ∞`.

The real-variable constant lemmas (`sum_one_div_le`, `sum_nat_div_le`, `moserB`) are those of
`MoserIteration.lean`, unchanged.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace RicciGeometry

/-- If `(c ∫⁻ f^{b_j} dν)^{1/b_j} ≤ D` for a sequence of exponents `b_j → ∞` and `0 < c < ∞`, then
`ess sup_ν f ≤ D`. -/
theorem essSup_le_of_lintegral_rpow_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ≥0∞} (hf : AEMeasurable f ν) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcT : c ≠ ⊤)
    {b : ℕ → ℝ} (hb0 : ∀ j, 0 < b j) (hb : Tendsto b atTop atTop) {D : ℝ≥0∞}
    (h : ∀ j, (c * ∫⁻ x, f x ^ b j ∂ν) ^ (1 / b j) ≤ D) : essSup f ν ≤ D := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hDv, hvs⟩ := exists_between hcon
  have hm : ν {x | v < f x} ≠ 0 := by
    intro hz
    have : ∀ᵐ x ∂ν, f x ≤ v := by
      rw [ae_iff]; simpa using hz
    exact absurd (essSup_le_of_ae_le v this) (not_le.2 hvs)
  have hvT : v ≠ ⊤ := by
    intro hv; apply hm; subst hv; simp
  set m0 := min (ν {x | v < f x}) 1 with hm0
  have hm00 : m0 ≠ 0 := by
    rw [hm0]; exact (lt_min (pos_iff_ne_zero.2 hm) one_pos).ne'
  have hm0T : m0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set w := c * m0 with hw
  have hw0 : w ≠ 0 := mul_ne_zero hc0 hm00
  have hwT : w ≠ ⊤ := ENNReal.mul_ne_top hcT hm0T
  have hlow : ∀ j, v * w ^ (1 / b j) ≤ (c * ∫⁻ x, f x ^ b j ∂ν) ^ (1 / b j) := by
    intro j
    have h1 := mul_meas_ge_le_lintegral₀ (hf.pow_const (b j)) (v ^ b j)
    have h2 : m0 ≤ ν {x | v ^ b j ≤ f x ^ b j} :=
      (min_le_left _ _).trans (measure_mono fun x hx ↦
        ENNReal.rpow_le_rpow (le_of_lt hx) (hb0 j).le)
    have h3 : v ^ b j * m0 ≤ ∫⁻ x, f x ^ b j ∂ν := (mul_le_mul' le_rfl h2).trans h1
    have h4 := ENNReal.rpow_le_rpow (mul_le_mul' (le_refl c) h3) (one_div_nonneg.2 (hb0 j).le)
    refine le_trans (le_of_eq ?_) h4
    have e : c * (v ^ b j * m0) = v ^ b j * w := by rw [hw]; ring
    rw [e, ENNReal.mul_rpow_of_nonneg (v ^ b j) w (one_div_nonneg.2 (hb0 j).le),
      ← ENNReal.rpow_mul v, mul_one_div_cancel (hb0 j).ne', ENNReal.rpow_one]
  have htend : Tendsto (fun j ↦ w ^ (1 / b j)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j ↦ 1 / b j) atTop (𝓝 0) := by
      have h3 := tendsto_inv_atTop_zero.comp hb
      simpa only [Function.comp_def, one_div] using h3
    have hwr : 0 < w.toReal := ENNReal.toReal_pos hw0 hwT
    have h2 := ((Real.continuousAt_const_rpow hwr.ne').tendsto).comp h1
    rw [Real.rpow_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_one] at h3
    refine h3.congr fun j ↦ ?_
    simp only [Function.comp_apply]
    rw [← ENNReal.ofReal_rpow_of_pos hwr, ENNReal.ofReal_toReal hwT]
  have htend2 := ENNReal.Tendsto.const_mul htend (Or.inr hvT)
  rw [mul_one] at htend2
  obtain ⟨j, hj⟩ := (htend2.eventually (lt_mem_nhds hDv)).exists
  exact absurd ((hj.trans_le (hlow j)).trans_le (h j)) (lt_irrefl _)

/-- **Moser iteration, Step 4, abstract form**: see the module docstring. -/
theorem le_moser_sup_abstract {X : Type*} [MeasurableSpace X] (n : ℕ) {μ : Measure X}
    {S : ℝ → Set X} (hS : ∀ s t, s ≤ t → S s ⊆ S t) {f : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    {V : ℝ≥0∞} (hV0 : V ≠ 0) (hVT : V ≠ ⊤) {r a : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ ρ σ β : ℝ, a ≤ ρ → ρ < σ → σ < r → 2 ≤ β →
      (V⁻¹ * ∫⁻ x in S ρ, f x ^ (sobExp n * β) ∂μ) ^ (1 / sobExp n) ≤
        ENNReal.ofReal (moserA n * β * (r / (σ - ρ)) ^ 2) *
          (V⁻¹ * ∫⁻ x in S σ, f x ^ β ∂μ))
    {ρ σ : ℝ} (hρ : a ≤ ρ) (hρσ : ρ < σ) (hσr : σ < r) :
    essSup f (μ.restrict (S ρ)) ≤
      ENNReal.ofReal (moserB n * (r / (σ - ρ)) ^ sobNu n) *
        (V⁻¹ * ∫⁻ x in S σ, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  set q := sobExp n with hq
  set ν := sobNu n with hν
  set A := moserA n with hA
  have hq1 : 1 < q := one_lt_sobExp n
  have hq0 : 0 < q := by linarith
  have hA1 : 1 ≤ A := one_le_moserA n
  have hσρ : 0 < σ - ρ := by linarith
  have hr : 0 < r := by linarith
  set T := (r / (σ - ρ)) ^ 2 with hT
  have hT1 : 1 ≤ T := by
    rw [hT]; exact one_le_pow₀ ((one_le_div hσρ).2 (by linarith))
  set β : ℕ → ℝ := fun j ↦ 2 * q ^ j with hβ
  have hβ2 : ∀ j, 2 ≤ β j := fun j ↦ by
    have := one_le_pow₀ (n := j) hq1.le; simp only [hβ]; linarith
  have hβ0 : ∀ j, 0 < β j := fun j ↦ by linarith [hβ2 j]
  set ρs : ℕ → ℝ := fun j ↦ ρ + (σ - ρ) / 2 ^ j with hρs
  have hρs0 : ρs 0 = σ := by simp [hρs]
  have hρsρ : ∀ j, ρ < ρs j := fun j ↦ by
    simp only [hρs]
    have : 0 < (σ - ρ) / 2 ^ j := div_pos hσρ (by positivity)
    linarith
  have hρsσ : ∀ j, ρs j ≤ σ := fun j ↦ by
    simp only [hρs]
    have : (σ - ρ) / 2 ^ j ≤ σ - ρ := div_le_self hσρ.le (one_le_pow₀ (by norm_num))
    linarith
  have hgap : ∀ j, ρs j - ρs (j + 1) = (σ - ρ) / 2 ^ (j + 1) := fun j ↦ by
    simp only [hρs]; rw [pow_succ]; field_simp; ring
  set X : ℕ → ℝ≥0∞ := fun j ↦ V⁻¹ * ∫⁻ x in S (ρs j), f x ^ β j ∂μ with hX
  set Ψ : ℕ → ℝ≥0∞ := fun j ↦ X j ^ (1 / β j) with hΨ
  -- one step
  have hc0 : 0 ≤ 8 * A * T := by nlinarith
  have hstep' : ∀ j, Ψ (j + 1) ≤
      ENNReal.ofReal ((8 * A * T) ^ (1 / β j) * (4 * q) ^ ((j : ℝ) / β j)) * Ψ j := by
    intro j
    have h := hstep (ρs (j + 1)) (ρs j) (β j) (hρ.trans (hρsρ (j + 1)).le)
      (by linarith [hgap j, (div_pos hσρ (by positivity) : 0 < (σ - ρ) / 2 ^ (j + 1))])
      (lt_of_le_of_lt (hρsσ j) hσr) (hβ2 j)
    have e1 : q * β j = β (j + 1) := by simp only [hβ]; ring
    rw [e1] at h
    have e2 : (r / (ρs j - ρs (j + 1))) ^ 2 = 4 ^ (j + 1) * T := by
      have e4 : (4 : ℝ) ^ (j + 1) = (2 ^ (j + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hgap j, hT, div_div_eq_mul_div, e4, div_pow, div_pow, mul_pow]
      ring
    rw [e2] at h
    have hc : A * β j * (4 ^ (j + 1) * T) = 8 * A * T * (4 * q) ^ j := by
      simp only [hβ]; rw [mul_pow, pow_succ]; ring
    rw [hc] at h
    have hq4' : 0 ≤ (4 * q) ^ j := pow_nonneg (by linarith) _
    have hβj := hβ0 j
    have hcr : (8 * A * T * (4 * q) ^ j) ^ (1 / β j) =
        (8 * A * T) ^ (1 / β j) * (4 * q) ^ ((j : ℝ) / β j) := by
      rw [Real.mul_rpow hc0 hq4', ← Real.rpow_natCast (4 * q) j,
        ← Real.rpow_mul (by linarith), mul_one_div]
    have hΨe : Ψ (j + 1) = (X (j + 1) ^ (1 / q)) ^ (1 / β j) := by
      simp only [hΨ]
      rw [← ENNReal.rpow_mul, ← e1]; congr 1; field_simp
    calc Ψ (j + 1) = (X (j + 1) ^ (1 / q)) ^ (1 / β j) := hΨe
      _ ≤ (ENNReal.ofReal (8 * A * T * (4 * q) ^ j) * X j) ^ (1 / β j) :=
          ENNReal.rpow_le_rpow h (one_div_nonneg.2 hβj.le)
      _ = ENNReal.ofReal ((8 * A * T) ^ (1 / β j) * (4 * q) ^ ((j : ℝ) / β j)) * Ψ j := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hβj.le),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc0 hq4') (one_div_nonneg.2 hβj.le), hcr]
  -- the uniform bound
  have hbase1 : 1 ≤ 8 * A * T := by nlinarith
  have hbase2 : 1 ≤ 4 * q := by linarith
  have hunif : ∀ j, Ψ j ≤ ENNReal.ofReal ((8 * A * T) ^ (∑ i ∈ range j, 1 / β i) *
      (4 * q) ^ (∑ i ∈ range j, (i : ℝ) / β i)) * Ψ 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      refine (hstep' j).trans ?_
      have h1 : 0 ≤ (8 * A * T) ^ (1 / β j) * (4 * q) ^ ((j : ℝ) / β j) :=
        mul_nonneg (Real.rpow_nonneg hc0 _) (Real.rpow_nonneg (by linarith) _)
      have e : (8 * A * T) ^ (∑ i ∈ range (j + 1), 1 / β i) *
          (4 * q) ^ (∑ i ∈ range (j + 1), (i : ℝ) / β i) =
          ((8 * A * T) ^ (1 / β j) * (4 * q) ^ ((j : ℝ) / β j)) *
            ((8 * A * T) ^ (∑ i ∈ range j, 1 / β i) *
              (4 * q) ^ (∑ i ∈ range j, (i : ℝ) / β i)) := by
        rw [sum_range_succ, sum_range_succ, Real.rpow_add (by linarith),
          Real.rpow_add (by linarith)]
        ring
      rw [e, ENNReal.ofReal_mul h1]
      exact (mul_le_mul' le_rfl ih).trans (le_of_eq (mul_assoc _ _ _).symm)
  have hs1 : ∀ j, ∑ i ∈ range j, 1 / β i ≤ ν / 2 := fun j ↦ sum_one_div_le n j
  have hs2 : ∀ j, ∑ i ∈ range j, (i : ℝ) / β i ≤ moserSum n / 2 := fun j ↦ sum_nat_div_le n j
  have hTe : (8 * A * T) ^ (ν / 2) = (8 * A) ^ (ν / 2) * (r / (σ - ρ)) ^ ν := by
    rw [Real.mul_rpow (by linarith) (by linarith), hT, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg hr.le hσρ.le),
      show ((2 : ℕ) : ℝ) * (ν / 2) = ν by push_cast; ring]
  have hΨ0e : Ψ 0 = (V⁻¹ * ∫⁻ x in S σ, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    simp [hΨ, hX, hρs0, hβ]
  have hbound : ∀ j, Ψ j ≤ ENNReal.ofReal (moserB n * (r / (σ - ρ)) ^ ν) *
      (V⁻¹ * ∫⁻ x in S σ, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    intro j
    refine (hunif j).trans ?_
    rw [hΨ0e]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    · 
      have h1 := Real.rpow_le_rpow_of_exponent_le hbase1 (hs1 j)
      have h2 := Real.rpow_le_rpow_of_exponent_le hbase2 (hs2 j)
      have := mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by linarith) _)
      refine this.trans (le_of_eq ?_)
      rw [hTe, moserB]; ring
  -- the essential supremum
  have hVi0 : V⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hVT
  have hViT : V⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hV0
  have hbt : Tendsto β atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq1).const_mul_atTop (by norm_num)
  refine essSup_le_of_lintegral_rpow_le hf.restrict hVi0 hViT hβ0 hbt fun j ↦ ?_
  refine le_trans ?_ (hbound j)
  refine le_trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (one_div_nonneg.2 (hβ0 j).le)) le_rfl
  exact lintegral_mono_set (hS _ _ (hρsρ j).le)

/-- `le_moser_sup_abstract` for `f = ‖u‖ₑ`, with the essential supremum as `eLpNorm u ∞`. -/
theorem le_moser_sup_abstract_eLpNorm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (n : ℕ) {μ : Measure X}
    {S : ℝ → Set X} (hS : ∀ s t, s ≤ t → S s ⊆ S t) {u : X → E}
    (hu : AEStronglyMeasurable u μ)
    {V : ℝ≥0∞} (hV0 : V ≠ 0) (hVT : V ≠ ⊤) {r a : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ ρ σ β : ℝ, a ≤ ρ → ρ < σ → σ < r → 2 ≤ β →
      (V⁻¹ * ∫⁻ x in S ρ, ‖u x‖ₑ ^ (sobExp n * β) ∂μ) ^ (1 / sobExp n) ≤
        ENNReal.ofReal (moserA n * β * (r / (σ - ρ)) ^ 2) *
          (V⁻¹ * ∫⁻ x in S σ, ‖u x‖ₑ ^ β ∂μ))
    {ρ σ : ℝ} (hρ : a ≤ ρ) (hρσ : ρ < σ) (hσr : σ < r) :
    eLpNorm u ∞ (μ.restrict (S ρ)) ≤
      ENNReal.ofReal (moserB n * (r / (σ - ρ)) ^ sobNu n) *
        (V⁻¹ * ∫⁻ x in S σ, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_exponent_top hu.restrict, eLpNormEssSup_eq_essSup_enorm]
  exact le_moser_sup_abstract n hS hu.enorm hV0 hVT ha hstep hρ hρσ hσr

end RicciGeometry
