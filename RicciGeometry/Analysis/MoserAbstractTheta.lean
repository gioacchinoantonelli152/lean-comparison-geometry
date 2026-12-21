module

public import RicciGeometry.Analysis.MoserAbstract
public import RicciGeometry.Analysis.MoserThetaLocal

/-!
# Moser iteration, abstract `θ`-step (Step 5 of Theorem 15.14, essential-supremum version)

Abstract counterpart of `le_moser_theta_local`, with no geometry and no regularity of `f`
(read `f = |u|`), for a measure `μ` on a measurable space, an increasing family of sets `S s`
(the balls `B_s(p)`) and the normalisation `V = μ (S r)`, all in `ℝ≥0∞`.

* `le_moser_theta_abstract_local`: if the Step 3/4 reverse Hölder inequality (`hstep`, the
  hypothesis of `le_moser_sup_abstract` with window `a = r/2` and `V = μ (S r)`) holds, then for
  every `θ > 0`
  `ess sup_{S (r/2)} f ≤ moserThetaConst n θ · (V⁻¹ ∫⁻_{S r} f^θ)^{1/θ}`,
  with the constant of `le_moser_theta_local`, unchanged.
  For `θ < 2` the proof additionally needs `∫⁻_{S r} f² < ∞` (`hL2`, only used when `θ < 2`):
  it gives the a-priori finiteness of `ess sup_{S s} f` for `s < r` required by `iter_lemma`
  (the iteration lemma is applied on `[r/2, b']`, `b' < r`, and `b' ↑ r` afterwards).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace RicciGeometry

theorem iterConst_pos {α : ℝ} (hα : 0 < α) : 0 < iterConst α := by
  unfold iterConst
  have h : (3 / 4 : ℝ) ^ (1 / α) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.2 hα)
  have : 0 < 1 - (3 / 4 : ℝ) ^ (1 / α) := by linarith
  positivity

theorem youngC_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < youngC t := by
  unfold youngC
  have : 0 < 2 * (1 - t) := by linarith
  positivity

theorem moserB_pos (n : ℕ) : 0 < moserB n := by
  unfold moserB
  have h1 := one_le_moserA n
  have h2 := sobExp_pos n
  have h3 : 0 < 8 * moserA n := by linarith
  have h4 : 0 < 4 * sobExp n := by linarith
  positivity

theorem moserThetaConst_pos (n : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < moserThetaConst n θ := by
  unfold moserThetaConst
  split_ifs with h
  · have ht0 : 0 < θ / 2 := by linarith
    have ht1 : θ / 2 < 1 := by linarith
    have hα : 0 < sobNu n / (θ / 2) := div_pos (by linarith [two_le_sobNu n]) ht0
    have := iterConst_pos hα
    have := youngC_pos ht0 ht1
    have := moserB_pos n
    positivity
  · have := moserB_pos n
    positivity

/-- Jensen (Hölder) in `lintegral` form: `ν(X)⁻¹ ∫⁻ f² ≤ (ν(X)⁻¹ ∫⁻ f^θ)^{2/θ}` for `θ ≥ 2`. -/
theorem lintegral_sq_avg_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f ν) (hV0 : ν univ ≠ 0) (hVT : ν univ ≠ ⊤) {θ : ℝ} (hθ : 2 ≤ θ) :
    (ν univ)⁻¹ * ∫⁻ x, f x ^ (2 : ℝ) ∂ν ≤
      ((ν univ)⁻¹ * ∫⁻ x, f x ^ θ ∂ν) ^ (2 / θ) := by
  rcases hθ.eq_or_lt with h | h
  · subst h; norm_num
  set V := ν univ with hV
  set p : ℝ := θ / 2 with hp
  have hp1 : 1 < p := by rw [hp]; linarith
  have hpq := Real.HolderConjugate.conjExponent hp1
  set q := p.conjExponent with hq
  set s : ℝ := 1 / p with hs
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : 1 / q = 1 - s := by
    have := hpq.inv_add_inv_eq_one
    rw [hs]; simp only [one_div]; linarith
  have hsθ : s = 2 / θ := by rw [hs, hp]; field_simp
  have hs1' : s ≤ 1 := by
    rw [hs]; exact (div_le_one (by linarith)).2 hp1.le
  have hg : AEMeasurable (fun x ↦ f x ^ (2 : ℝ)) ν := hf.pow_const _
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hg (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have e1 : ∀ x, (f x ^ (2 : ℝ)) ^ p = f x ^ θ := fun x ↦ by
    rw [← ENNReal.rpow_mul]; congr 1; rw [hp]; ring
  simp only [Pi.mul_apply, mul_one, e1, ENNReal.one_rpow, lintegral_const, one_mul] at hH
  rw [hs1] at hH
  rw [hsθ.symm]
  set I := ∫⁻ x, f x ^ θ ∂ν
  have hVs0 : V ^ s ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVT).ne'
  have hVsT : V ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0 hVT
  have hW0 : V ^ (1 - s) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVT).ne'
  have hWT : V ^ (1 - s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hVT
  have hVe : V = V ^ s * V ^ (1 - s) := by
    rw [← ENNReal.rpow_add _ _ hV0 hVT]; simp
  have hVi : V⁻¹ = (V ^ s)⁻¹ * (V ^ (1 - s))⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl hVs0) (Or.inl hVsT), ← hVe]
  have hc : V⁻¹ * V ^ (1 - s) = (V ^ s)⁻¹ := by
    rw [hVi, mul_assoc, ENNReal.inv_mul_cancel hW0 hWT, mul_one]
  calc V⁻¹ * ∫⁻ x, f x ^ (2 : ℝ) ∂ν ≤ V⁻¹ * (I ^ s * V ^ (1 - s)) := mul_le_mul' le_rfl hH
    _ = (V⁻¹ * V ^ (1 - s)) * I ^ s := by ring
    _ = (V⁻¹ * I) ^ s := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0, ENNReal.inv_rpow, hc]

/-- Interpolation: `∫⁻ f² ≤ (ess sup f)^{2−θ} ∫⁻ f^θ` for `0 < θ ≤ 2`. -/
theorem lintegral_sq_le_essSup_mul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ≥0∞} (hf : AEMeasurable f ν) {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ ≤ 2) :
    ∫⁻ x, f x ^ (2 : ℝ) ∂ν ≤ essSup f ν ^ (2 - θ) * ∫⁻ x, f x ^ θ ∂ν := by
  calc ∫⁻ x, f x ^ (2 : ℝ) ∂ν ≤ ∫⁻ x, essSup f ν ^ (2 - θ) * f x ^ θ ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [ENNReal.ae_le_essSup f] with x hx
        have e : f x ^ (2 : ℝ) = f x ^ (2 - θ) * f x ^ θ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hθ0.le]; congr 1; ring
        rw [e]
        exact mul_le_mul' (ENNReal.rpow_le_rpow hx (by linarith)) le_rfl
    _ = _ := lintegral_const_mul'' _ (hf.pow_const _)

/-- **Step 5, abstract form, `0 < θ < 2`**: see the module docstring. -/
theorem le_moser_theta_abstract_of_lt_two {X : Type*} [MeasurableSpace X] (n : ℕ)
    {μ : Measure X} {S : ℝ → Set X} (hS : ∀ s t, s ≤ t → S s ⊆ S t) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) {r : ℝ} (hr : 0 < r) (hV0 : μ (S r) ≠ 0) (hVT : μ (S r) ≠ ⊤)
    (hstep : ∀ ρ σ β : ℝ, r / 2 ≤ ρ → ρ < σ → σ < r → 2 ≤ β →
      ((μ (S r))⁻¹ * ∫⁻ x in S ρ, f x ^ (sobExp n * β) ∂μ) ^ (1 / sobExp n) ≤
        ENNReal.ofReal (moserA n * β * (r / (σ - ρ)) ^ 2) *
          ((μ (S r))⁻¹ * ∫⁻ x in S σ, f x ^ β ∂μ))
    (hL2 : ∫⁻ x in S r, f x ^ (2 : ℝ) ∂μ ≠ ⊤) {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2) :
    essSup f (μ.restrict (S (r / 2))) ≤ ENNReal.ofReal (moserThetaConst n θ) *
      ((μ (S r))⁻¹ * ∫⁻ x in S r, f x ^ θ ∂μ) ^ (1 / θ) := by
  set t := θ / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht1 : t < 1 := by rw [ht]; linarith
  set α := sobNu n / t with hα
  have hα0 : 0 < α := div_pos (by linarith [two_le_sobNu n]) ht0
  have hB0 := moserB_nonneg n
  set V := μ (S r) with hV
  set fE : ℝ → ℝ≥0∞ := fun s ↦ essSup f (μ.restrict (S s)) with hfE
  set I2 := ∫⁻ x in S r, f x ^ (2 : ℝ) ∂μ with hI2
  set Iθ := ∫⁻ x in S r, f x ^ θ ∂μ with hIθ
  have hViT : V⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hV0
  have hstep4 : ∀ ρ σ, r / 2 ≤ ρ → ρ < σ → σ < r → fE ρ ≤
      ENNReal.ofReal (moserB n * (r / (σ - ρ)) ^ sobNu n) *
        (V⁻¹ * ∫⁻ x in S σ, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := fun ρ σ h1 h2 h3 ↦
    le_moser_sup_abstract n hS hf hV0 hVT (a := r / 2) (by positivity) hstep h1 h2 h3
  have hI2σ : ∀ σ, σ ≤ r → ∫⁻ x in S σ, f x ^ (2 : ℝ) ∂μ ≤ I2 := fun σ h ↦
    lintegral_mono_set (hS _ _ h)
  have hfin : ∀ s, r / 2 ≤ s → s < r → fE s ≠ ⊤ := by
    intro s h1 h2
    refine ne_top_of_le_ne_top ?_ (hstep4 s ((s + r) / 2) h1 (by linarith) (by linarith))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top hViT (ne_top_of_le_ne_top hL2 (hI2σ _ (by linarith)))))
  have hIθT : Iθ ≠ ⊤ := by
    have hpt : ∀ x : ℝ≥0∞, x ^ θ ≤ 1 + x ^ (2 : ℝ) := fun x ↦ by
      by_cases hx : x ≤ 1
      · exact (ENNReal.rpow_le_one hx hθ0.le).trans le_self_add
      · push Not at hx
        exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le hθ2.le).trans le_add_self
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x ↦ hpt (f x))
    rw [lintegral_add_left measurable_const, setLIntegral_const]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.one_ne_top hVT, hL2⟩
  set Wθ := V⁻¹ * Iθ with hWθ
  have hWθT : Wθ ≠ ⊤ := ENNReal.mul_ne_top hViT hIθT
  set Wr := Wθ.toReal with hWr
  have hWr0 : 0 ≤ Wr := ENNReal.toReal_nonneg
  set fR : ℝ → ℝ := fun s ↦ (fE s).toReal with hfR
  have hE1 : ∀ ρ σ, r / 2 ≤ ρ → ρ < σ → σ < r → fE ρ ≤
      ENNReal.ofReal (moserB n * (r / (σ - ρ)) ^ sobNu n) *
        (fE σ ^ (2 - θ) * Wθ) ^ (1 / 2 : ℝ) := by
    intro ρ σ h1 h2 h3
    refine (hstep4 ρ σ h1 h2 h3).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
    have hint := lintegral_sq_le_essSup_mul (ν := μ.restrict (S σ)) hf.restrict hθ0 hθ2.le
    calc V⁻¹ * ∫⁻ x in S σ, f x ^ (2 : ℝ) ∂μ
        ≤ V⁻¹ * (fE σ ^ (2 - θ) * ∫⁻ x in S σ, f x ^ θ ∂μ) := mul_le_mul' le_rfl hint
      _ ≤ V⁻¹ * (fE σ ^ (2 - θ) * Iθ) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono_set (hS _ _ h3.le)))
      _ = _ := by rw [hWθ]; ring
  have hkey : ∀ ρ σ, r / 2 ≤ ρ → ρ < σ → σ < r →
      fR ρ ≤ fR σ / 2 + (youngC t * moserB n ^ (1 / t) * Wr ^ (1 / θ) * r ^ α) / (σ - ρ) ^ α := by
    intro ρ σ hρ hρσ hσ
    have hσρ : 0 < σ - ρ := by linarith
    have hg0 : 0 < r / (σ - ρ) := div_pos hr hσρ
    have hfσ : 0 ≤ fR σ := ENNReal.toReal_nonneg
    have hnn : 0 ≤ moserB n * (r / (σ - ρ)) ^ sobNu n := by positivity
    have hRHS : ENNReal.ofReal (moserB n * (r / (σ - ρ)) ^ sobNu n) *
        (fE σ ^ (2 - θ) * Wθ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          (hfin σ (by linarith) hσ)) hWθT))
    have h1 : fR ρ ≤ moserB n * (r / (σ - ρ)) ^ sobNu n *
        (fR σ ^ (2 - θ) * Wr) ^ (1 / 2 : ℝ) := by
      have := ENNReal.toReal_mono hRHS (hE1 ρ σ hρ hρσ hσ)
      simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hnn, hfR, hWr]
        using this
    have h2 : (fR σ ^ (2 - θ) * Wr) ^ (1 / 2 : ℝ) = fR σ ^ (1 - t) * Wr ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hfσ _) hWr0, ← Real.rpow_mul hfσ]
      congr 2; rw [ht]; ring
    have hZ0 : 0 ≤ moserB n * (r / (σ - ρ)) ^ sobNu n * Wr ^ (1 / 2 : ℝ) := by positivity
    have hZt : (moserB n * (r / (σ - ρ)) ^ sobNu n * Wr ^ (1 / 2 : ℝ)) ^ (1 / t) =
        moserB n ^ (1 / t) * (r ^ α / (σ - ρ) ^ α) * Wr ^ (1 / θ) := by
      have e : (1 : ℝ) / 2 * (1 / t) = 1 / θ := by rw [ht]; field_simp
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hWr0 _),
        Real.mul_rpow hB0 (Real.rpow_nonneg hg0.le _), ← Real.rpow_mul hg0.le,
        ← Real.rpow_mul hWr0, Real.div_rpow hr.le hσρ.le, hα, mul_one_div, e]
    calc fR ρ ≤ _ := h1
      _ = fR σ ^ (1 - t) * (moserB n * (r / (σ - ρ)) ^ sobNu n * Wr ^ (1 / 2 : ℝ)) := by
          rw [h2]; ring
      _ ≤ fR σ / 2 + youngC t *
            (moserB n * (r / (σ - ρ)) ^ sobNu n * Wr ^ (1 / 2 : ℝ)) ^ (1 / t) :=
          young_half hfσ hZ0 ht0 ht1
      _ = _ := by rw [hZt]; ring
  set A := youngC t * moserB n ^ (1 / t) * Wr ^ (1 / θ) * r ^ α with hA
  have hA0 : 0 ≤ A := by
    have := youngC_nonneg ht1 ht0
    positivity
  have hit : ∀ b, r / 2 < b → b < r → fR (r / 2) ≤ iterConst α * A / (b - r / 2) ^ α := by
    intro b hb1 hb2
    have hfb := hfin b (by linarith) hb2
    refine iter_lemma (f := fR) (a := r / 2) (b := b) (M := fR b) hb1 hA0 hα0 ?_ ?_
    · intro s hs
      exact ENNReal.toReal_mono hfb
        (essSup_mono_measure' (Measure.restrict_mono (hS _ _ hs.2.le) le_rfl))
    · intro ρ σ h1 h2 h3
      exact hkey ρ σ h1 h2 (h3.trans hb2)
  have hlim : fR (r / 2) ≤ iterConst α * A / (r - r / 2) ^ α := by
    have hc : Tendsto (fun b : ℝ ↦ iterConst α * A / (b - r / 2) ^ α) (𝓝[<] r)
        (𝓝 (iterConst α * A / (r - r / 2) ^ α)) := by
      have : ContinuousAt (fun b : ℝ ↦ iterConst α * A / (b - r / 2) ^ α) r := by
        refine continuousAt_const.div ?_ ?_
        · exact (continuousAt_id.sub continuousAt_const).rpow_const (Or.inr hα0.le)
        · exact (Real.rpow_pos_of_pos (by linarith) _).ne'
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT (show r / 2 < r by linarith)] with b hb
    exact hit b hb.1 hb.2
  have hfr : fE (r / 2) = ENNReal.ofReal (fR (r / 2)) :=
    (ENNReal.ofReal_toReal (hfin _ le_rfl (by linarith))).symm
  have hC0 := moserThetaConst_pos n hθ0
  have hreal : iterConst α * A / (r - r / 2) ^ α = moserThetaConst n θ * Wr ^ (1 / θ) := by
    have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr _
    have h2α : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
    rw [hA, show r - r / 2 = r / 2 by ring, Real.div_rpow hr.le (by norm_num)]
    unfold moserThetaConst
    simp only [hθ2, ↓reduceIte]
    rw [← ht, ← hα]
    field_simp
  calc essSup f (μ.restrict (S (r / 2))) = fE (r / 2) := rfl
    _ ≤ ENNReal.ofReal (fR (r / 2)) := hfr.le
    _ ≤ ENNReal.ofReal (moserThetaConst n θ * Wr ^ (1 / θ)) :=
        ENNReal.ofReal_le_ofReal (hlim.trans hreal.le)
    _ = ENNReal.ofReal (moserThetaConst n θ) * (V⁻¹ * Iθ) ^ (1 / θ) := by
        rw [ENNReal.ofReal_mul hC0.le, ← ENNReal.ofReal_rpow_of_nonneg hWr0 (by positivity), hWr,
          ENNReal.ofReal_toReal hWθT]

/-- **Step 5, abstract form, `θ ≥ 2`**: `le_moser_sup_abstract` and Jensen. -/
theorem le_moser_theta_abstract_of_two_le {X : Type*} [MeasurableSpace X] (n : ℕ)
    {μ : Measure X} {S : ℝ → Set X} (hS : ∀ s t, s ≤ t → S s ⊆ S t) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) {r : ℝ} (hr : 0 < r) (hV0 : μ (S r) ≠ 0) (hVT : μ (S r) ≠ ⊤)
    (hstep : ∀ ρ σ β : ℝ, r / 2 ≤ ρ → ρ < σ → σ < r → 2 ≤ β →
      ((μ (S r))⁻¹ * ∫⁻ x in S ρ, f x ^ (sobExp n * β) ∂μ) ^ (1 / sobExp n) ≤
        ENNReal.ofReal (moserA n * β * (r / (σ - ρ)) ^ 2) *
          ((μ (S r))⁻¹ * ∫⁻ x in S σ, f x ^ β ∂μ))
    {θ : ℝ} (hθ : 2 ≤ θ) :
    essSup f (μ.restrict (S (r / 2))) ≤ ENNReal.ofReal (moserThetaConst n θ) *
      ((μ (S r))⁻¹ * ∫⁻ x in S r, f x ^ θ ∂μ) ^ (1 / θ) := by
  have hle := le_moser_sup_abstract n hS hf hV0 hVT (a := r / 2) (by positivity) hstep
    (ρ := r / 2) (σ := 3 * r / 4) le_rfl (by linarith) (by linarith)
  have hne : 3 * r / 4 - r / 2 ≠ 0 := by
    have : 0 < 3 * r / 4 - r / 2 := by linarith
    exact this.ne'
  have e : r / (3 * r / 4 - r / 2) = 4 := by rw [div_eq_iff hne]; ring
  rw [e] at hle
  have hJ := lintegral_sq_avg_le (ν := μ.restrict (S r)) hf.restrict
    (by rwa [Measure.restrict_apply_univ]) (by rwa [Measure.restrict_apply_univ]) hθ
  rw [Measure.restrict_apply_univ] at hJ
  have h1 : (μ (S r))⁻¹ * ∫⁻ x in S (3 * r / 4), f x ^ (2 : ℝ) ∂μ ≤
      (μ (S r))⁻¹ * ∫⁻ x in S r, f x ^ (2 : ℝ) ∂μ :=
    mul_le_mul' le_rfl (lintegral_mono_set (hS _ _ (by linarith)))
  have h2 := ENNReal.rpow_le_rpow (h1.trans hJ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show 2 / θ * (1 / 2) = 1 / θ by field_simp] at h2
  unfold moserThetaConst
  simp only [not_lt.2 hθ, ↓reduceIte]
  exact hle.trans (mul_le_mul' le_rfl h2)

/-- **Step 5, abstract form, every `θ > 0`** (see the module docstring): the abstract counterpart
of `le_moser_theta_local`, with the same constant `moserThetaConst n θ`.  The finiteness
hypothesis `hL2` is needed only for `θ < 2`. -/
theorem le_moser_theta_abstract_local {X : Type*} [MeasurableSpace X] (n : ℕ)
    {μ : Measure X} {S : ℝ → Set X} (hS : ∀ s t, s ≤ t → S s ⊆ S t) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) {r : ℝ} (hr : 0 < r) (hV0 : μ (S r) ≠ 0) (hVT : μ (S r) ≠ ⊤)
    (hstep : ∀ ρ σ β : ℝ, r / 2 ≤ ρ → ρ < σ → σ < r → 2 ≤ β →
      ((μ (S r))⁻¹ * ∫⁻ x in S ρ, f x ^ (sobExp n * β) ∂μ) ^ (1 / sobExp n) ≤
        ENNReal.ofReal (moserA n * β * (r / (σ - ρ)) ^ 2) *
          ((μ (S r))⁻¹ * ∫⁻ x in S σ, f x ^ β ∂μ))
    {θ : ℝ} (hθ : 0 < θ) (hL2 : θ < 2 → ∫⁻ x in S r, f x ^ (2 : ℝ) ∂μ ≠ ⊤) :
    essSup f (μ.restrict (S (r / 2))) ≤ ENNReal.ofReal (moserThetaConst n θ) *
      ((μ (S r))⁻¹ * ∫⁻ x in S r, f x ^ θ ∂μ) ^ (1 / θ) := by
  rcases lt_or_ge θ 2 with h | h
  · exact le_moser_theta_abstract_of_lt_two n hS hf hr hV0 hVT hstep (hL2 h) hθ h
  · exact le_moser_theta_abstract_of_two_le n hS hf hr hV0 hVT hstep h

end RicciGeometry
