module

public import RicciGeometry.Analysis.MeyersSerrinEuclid
public import RicciGeometry.Analysis.WeakSobolevChain

/-!
# Limit lemmas for the Euclidean `H¹` chain rule

Euclidean (`volume` on `𝔼 n`, global `lintegral`) versions of the estimates of
`comp_smooth_tendsto` (`WeakSobolevChain.lean`):

* `euclid_gradient_comp`: `∇(Φ ∘ w) = Φ'(w) ∇w`;
* `euclid_exists_ae_tendsto`: `L²` convergence has an a.e. convergent subsequence;
* `euclid_comp_tendsto`: `Φ ∘ w_k → Φ ∘ u` and `∇(Φ ∘ w_k) → Φ'(u) V` in `L²`;
* `tendsto_lintegral_mul_enorm_of_sq`: `L²` convergence against a bounded compactly supported
  factor gives `L¹` convergence.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section EuclidChain

variable {n : ℕ}

/-- Chain rule for the gradient of a composition with a smooth function of one variable. -/
theorem euclid_gradient_comp {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : (𝔼 n) → ℝ} {x : 𝔼 n}
    (hw : DifferentiableAt ℝ w x) :
    gradient (fun y ↦ Φ (w y)) x = deriv Φ (w x) • gradient w x := by
  have hΦd : DifferentiableAt ℝ Φ (w x) := (hΦ.differentiable (by simp)) _
  have h : fderiv ℝ (fun y ↦ Φ (w y)) x = deriv Φ (w x) • fderiv ℝ w x :=
    (hΦd.hasDerivAt.comp_hasFDerivAt x hw.hasFDerivAt).fderiv
  unfold gradient
  rw [h, map_smul]

/-- `L²` convergence (global) has an a.e. convergent subsequence. -/
theorem euclid_exists_ae_tendsto {f : ℕ → (𝔼 n) → ℝ} {g : (𝔼 n) → ℝ}
    (hf : ∀ k, AEMeasurable (f k)) (hg : AEMeasurable g)
    (h : Tendsto (fun k ↦ ∫⁻ x, ‖f k x - g x‖ₑ ^ 2) atTop (𝓝 0)) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧
      ∀ᵐ x, Tendsto (fun k ↦ f (ms k) x) atTop (𝓝 (g x)) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae (tendstoInMeasure_of_ne_top fun ε hε hεt ↦ ?_)
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hε2t : ε ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hεt
  have hb : Tendsto (fun k ↦ (∫⁻ x, ‖f k x - g x‖ₑ ^ 2) * (ε ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h (Or.inr (ENNReal.inv_ne_top.2 hε2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ bot_le)
    fun k ↦ ?_
  have hm : AEMeasurable (fun x ↦ ‖f k x - g x‖ₑ ^ 2) volume :=
    ((hf k).sub hg).enorm.pow_const 2
  have := meas_ge_le_lintegral_div hm hε2 hε2t
  rw [div_eq_mul_inv] at this
  refine le_trans (measure_mono fun x hx ↦ ?_) this
  simp only [mem_ofPred_eq, edist_eq_enorm_sub] at hx ⊢
  exact pow_le_pow_left' hx 2

/-- **Chain rule, sequence form (Euclidean).** For smooth `w_k` with `w_k → u` and `∇w_k → V` in
`L²(𝔼 n)` and `Φ` smooth with `|Φ'| ≤ L`: `Φ ∘ w_k → Φ ∘ u` and `∇(Φ ∘ w_k) → Φ'(u) V` in `L²`. -/
theorem euclid_comp_tendsto {u : (𝔼 n) → ℝ} {V : (𝔼 n) → 𝔼 n} {w : ℕ → (𝔼 n) → ℝ}
    (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (h1 : Tendsto (fun k ↦ ∫⁻ x, ‖w k x - u x‖ₑ ^ 2) atTop (𝓝 0))
    (h2 : Tendsto (fun k ↦ ∫⁻ x, ‖gradient (w k) x - V x‖ₑ ^ 2) atTop (𝓝 0))
    (hu' : AEMeasurable u) (hV' : AEMeasurable (fun x ↦ ‖V x‖ₑ))
    (hV2 : ∫⁻ x, ‖V x‖ₑ ^ 2 < ⊤)
    {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {L : ℝ≥0} (hL : ∀ t, ‖deriv G t‖ ≤ L) :
    Tendsto (fun k ↦ ∫⁻ x, ‖G (w k x) - G (u x)‖ₑ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫⁻ x, ‖gradient (fun x ↦ G (w k x)) x - deriv G (u x) • V x‖ₑ ^ 2)
      atTop (𝓝 0) := by
  have hGd : Continuous (deriv G) := hG.continuous_deriv (by simp)
  have hGdL : ∀ t, ‖deriv G t‖ₑ ≤ L := fun t ↦ by
    rw [← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal (hL t)
  have hLc : (L : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hwm : ∀ k, Measurable (w k) := fun k ↦ (hw k).continuous.measurable
  refine ⟨?_, ?_⟩
  · have h3 : Tendsto (fun k ↦ (L : ℝ≥0∞) ^ 2 * ∫⁻ x, ‖w k x - u x‖ₑ ^ 2) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.pow_ne_top hLc))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ bot_le)
      fun k ↦ ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hLc)]
    refine lintegral_mono fun x ↦ ?_
    calc ‖G (w k x) - G (u x)‖ₑ ^ 2 ≤ (L * ‖w k x - u x‖ₑ) ^ 2 := by
          gcongr; exact enorm_sub_le_of_deriv_le hG hL _ _
      _ = _ := by ring
  set b : ℕ → (𝔼 n) → ℝ≥0∞ := fun k x ↦ (‖deriv G (w k x) - deriv G (u x)‖ₑ * ‖V x‖ₑ) ^ 2
    with hb
  have hbm : ∀ k, AEMeasurable (b k) volume := fun k ↦ by
    have : AEMeasurable (fun x ↦ ‖deriv G (w k x) - deriv G (u x)‖ₑ) volume :=
      (((hGd.measurable.comp (hwm k)).aemeasurable).sub
        (hGd.measurable.comp_aemeasurable hu')).enorm
    exact (this.mul hV').pow_const 2
  have hbt : Tendsto (fun k ↦ ∫⁻ x, b k x) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, hms, hae⟩ := euclid_exists_ae_tendsto (f := fun k ↦ w (ns k)) (g := u)
      (fun k ↦ (hwm _).aemeasurable) hu' (h1.comp hns)
    have hfin : ∫⁻ x, (2 * L * ‖V x‖ₑ) ^ 2 ≠ ⊤ := by
      have : ∀ x, (2 * (L : ℝ≥0∞) * ‖V x‖ₑ) ^ 2 = (2 * L) ^ 2 * ‖V x‖ₑ ^ 2 := fun x ↦ by ring
      simp only [this]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp)))]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp)))
        hV2.ne
    have := tendsto_lintegral_of_dominated_convergence' (μ := volume)
      (F := fun k ↦ b (ns (ms k))) (f := fun _ ↦ 0) (fun x ↦ (2 * L * ‖V x‖ₑ) ^ 2)
      (fun k ↦ hbm _) (fun k ↦ Eventually.of_forall fun x ↦ ?_) hfin ?_
    · exact ⟨ms, by simpa using this⟩
    · simp only [hb]
      gcongr
      calc ‖deriv G (w (ns (ms k)) x) - deriv G (u x)‖ₑ
          ≤ ‖deriv G (w (ns (ms k)) x)‖ₑ + ‖deriv G (u x)‖ₑ := enorm_sub_le
        _ ≤ L + L := add_le_add (hGdL _) (hGdL _)
        _ = 2 * L := by ring
    · filter_upwards [hae] with x hx
      have h3 : Tendsto (fun k ↦ deriv G (w (ns (ms k)) x)) atTop (𝓝 (deriv G (u x))) :=
        (hGd.tendsto _).comp hx
      have h4 : Tendsto (fun k ↦ ‖deriv G (w (ns (ms k)) x) - deriv G (u x)‖ₑ) atTop (𝓝 0) := by
        have := ((continuous_enorm (E := ℝ)).tendsto (deriv G (u x) - deriv G (u x))).comp
          (h3.sub_const (deriv G (u x)))
        simpa [Function.comp_def] using this
      have h5 := ENNReal.Tendsto.mul_const h4 (Or.inr (by simp : ‖V x‖ₑ ≠ ⊤))
      have h6 := ((ENNReal.continuous_pow 2).tendsto _).comp h5
      simpa [hb, Function.comp_def] using h6
  have hpt : ∀ k, ∀ x, ‖gradient (fun x ↦ G (w k x)) x - deriv G (u x) • V x‖ₑ ^ 2 ≤
      2 * (L : ℝ≥0∞) ^ 2 * ‖gradient (w k) x - V x‖ₑ ^ 2 + 2 * b k x := by
    intro k x
    have hd : DifferentiableAt ℝ (w k) x := ((hw k).differentiable (by simp)) x
    rw [euclid_gradient_comp hG hd]
    have e : deriv G (w k x) • gradient (w k) x - deriv G (u x) • V x =
        deriv G (w k x) • (gradient (w k) x - V x) +
          (deriv G (w k x) - deriv G (u x)) • V x := by
      rw [smul_sub, sub_smul]; abel
    rw [e]
    calc _ ≤ (L * ‖gradient (w k) x - V x‖ₑ +
          ‖deriv G (w k x) - deriv G (u x)‖ₑ * ‖V x‖ₑ) ^ 2 := by
          gcongr
          refine enorm_add_le _ _ |>.trans (add_le_add ?_ ?_)
          · rw [enorm_smul]; gcongr; exact hGdL _
          · rw [enorm_smul]
      _ ≤ 2 * ((L * ‖gradient (w k) x - V x‖ₑ) ^ 2 +
          (‖deriv G (w k x) - deriv G (u x)‖ₑ * ‖V x‖ₑ) ^ 2) := ennreal_add_sq_le _ _
      _ = _ := by simp only [hb]; ring
  have hc1 : (2 * (L : ℝ≥0∞) ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top hLc)
  have hup : Tendsto (fun k ↦ 2 * (L : ℝ≥0∞) ^ 2 *
      (∫⁻ x, ‖gradient (w k) x - V x‖ₑ ^ 2) + 2 * ∫⁻ x, b k x) atTop (𝓝 0) := by
    have a1 := ENNReal.Tendsto.const_mul h2 (Or.inr hc1)
    have a2 := ENNReal.Tendsto.const_mul hbt (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    simpa using a1.add a2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ ↦ bot_le)
    fun k ↦ ?_
  calc _ ≤ ∫⁻ x, (2 * (L : ℝ≥0∞) ^ 2 * ‖gradient (w k) x - V x‖ₑ ^ 2 + 2 * b k x) :=
        lintegral_mono (hpt k)
    _ = _ := by
      rw [lintegral_add_right' _ ((hbm k).const_mul 2), lintegral_const_mul' _ _ hc1,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]

/-- `L²` convergence of `h_k` gives `L¹` convergence of `h_k ψ` for `ψ` bounded with compact
support (Cauchy–Schwarz). -/
theorem tendsto_lintegral_mul_enorm_of_sq {h : ℕ → (𝔼 n) → ℝ} {ψ : (𝔼 n) → ℝ}
    (hh : ∀ k, AEMeasurable (h k)) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (h0 : Tendsto (fun k ↦ ∫⁻ x, ‖h k x‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x, ‖h k x * ψ x‖ₑ) atTop (𝓝 0) := by
  have hψ2 : ∫⁻ x, ‖ψ x‖ₑ ^ 2 < ⊤ := by
    have := (hψ.memLp_of_hasCompactSupport (p := 2) (μ := volume) hψc).eLpNorm_lt_top
    rw [lintegral_enorm_sq_eq hψ.aestronglyMeasurable]
    exact ENNReal.pow_lt_top this
  have hcs : ∀ k, ∫⁻ x, ‖h k x * ψ x‖ₑ ≤ (∫⁻ x, ‖h k x‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
      (∫⁻ x, ‖ψ x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := fun k ↦ by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (hh k).enorm hψ.aestronglyMeasurable.enorm
    simpa [enorm_mul, ENNReal.rpow_two] using this
  have h3 : Tendsto (fun k ↦ (∫⁻ x, ‖h k x‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
      (∫⁻ x, ‖ψ x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have a := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h0
    have a' := ENNReal.Tendsto.mul_const a (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hψ2.ne))
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using a'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ bot_le) hcs

/-- `L²` convergence of `F_k - F₀` gives convergence of the integrals `∫ F_k ψ → ∫ F₀ ψ` for `ψ`
continuous with compact support (the products being integrable). -/
theorem tendsto_integral_mul_of_sq {F : ℕ → (𝔼 n) → ℝ} {F0 ψ : (𝔼 n) → ℝ}
    (hF : ∀ k, Integrable (fun x ↦ F k x * ψ x)) (hF0 : Integrable (fun x ↦ F0 x * ψ x))
    (hm : ∀ k, AEMeasurable (fun x ↦ F k x - F0 x)) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (h0 : Tendsto (fun k ↦ ∫⁻ x, ‖F k x - F0 x‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, F k x * ψ x) atTop (𝓝 (∫ x, F0 x * ψ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have key := tendsto_lintegral_mul_enorm_of_sq (h := fun k x ↦ F k x - F0 x) hm hψ hψc h0
  have key2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp key
  have hev : ∀ᶠ k in atTop, ∫⁻ x, ‖F k x - F0 x‖ₑ * ‖ψ x‖ₑ < ⊤ := by
    have := key.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))
    filter_upwards [this] with k hk
    simpa [enorm_mul] using hk
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using key2)
  filter_upwards [hev] with k hk
  rw [← integral_sub (hF k) hF0]
  refine (norm_integral_le_lintegral_norm (fun x ↦ F k x * ψ x - F0 x * ψ x)).trans ?_
  refine ENNReal.toReal_mono hk.ne (lintegral_mono fun x ↦ le_of_eq ?_)
  rw [← sub_mul, ofReal_norm, enorm_mul]

/-- Inner products with a fixed vector preserve `L²` convergence. -/
theorem tendsto_lintegral_sq_inner {X : ℕ → (𝔼 n) → 𝔼 n} {Y : (𝔼 n) → 𝔼 n} (v : 𝔼 n)
    (h : Tendsto (fun k ↦ ∫⁻ x, ‖X k x - Y x‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x, ‖⟪X k x, v⟫ - ⟪Y x, v⟫‖ₑ ^ 2) atTop (𝓝 0) := by
  have hc : (‖v‖ₑ) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
  have h3 : Tendsto (fun k ↦ ‖v‖ₑ ^ 2 * ∫⁻ x, ‖X k x - Y x‖ₑ ^ 2) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ bot_le)
    fun k ↦ ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun x ↦ ?_
  have h1 := ENNReal.ofReal_le_ofReal (norm_inner_le_norm (𝕜 := ℝ) (X k x - Y x) v)
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at h1
  calc ‖⟪X k x, v⟫ - ⟪Y x, v⟫‖ₑ ^ 2 = ‖⟪X k x - Y x, v⟫‖ₑ ^ 2 := by rw [inner_sub_left]
    _ ≤ (‖X k x - Y x‖ₑ * ‖v‖ₑ) ^ 2 := by gcongr
    _ = _ := by ring

end EuclidChain

end RicciGeometry
