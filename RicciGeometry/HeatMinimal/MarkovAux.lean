module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Beurling-Deny ingredients

* `hmPsi`: a smooth convex function, `0` on `[0,∞)`, positive on `(-∞,0)`, with `Ψ'' ∈ [0,1]`
  (two antiderivatives of `s ↦ smoothTransition (-s)`);
* the energy functional `hmJ Θ f = ∫ Θ(f)` on `L²(ν)` for a smooth `Θ` with `Θ 0 = 0 = Θ' 0` and
  bounded `Θ''`: Taylor bound `|J(f+d) - J f - ⟪Θ'∘f, d⟫| ≤ L ‖d‖²`, hence Fréchet derivative
  `innerSL (Θ'∘f)`, and the chain rule along `L²`-differentiable curves.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal

namespace RicciGeometry

section Psi

/-- The second derivative profile `χ(s) = smoothTransition (-s)`. -/
def hmBDChi (s : ℝ) : ℝ := Real.smoothTransition (-s)

theorem hmBDChi_contDiff : ContDiff ℝ ∞ hmBDChi :=
  Real.smoothTransition.contDiff.comp contDiff_neg

theorem hmBDChi_nonneg (s : ℝ) : 0 ≤ hmBDChi s := Real.smoothTransition.nonneg _

theorem hmBDChi_le_one (s : ℝ) : hmBDChi s ≤ 1 := Real.smoothTransition.le_one _

theorem hmBDChi_eq_zero {s : ℝ} (hs : 0 ≤ s) : hmBDChi s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem hmBDChi_pos {s : ℝ} (hs : s < 0) : 0 < hmBDChi s :=
  Real.smoothTransition.pos_of_pos (by linarith)

/-- The antiderivative `∫_0^s f`. -/
def hmInt (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, f r

theorem hmInt_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (hmInt f) (f s) s :=
  (hf.integral_hasStrictDerivAt 0 s).hasDerivAt

theorem hmInt_deriv {f : ℝ → ℝ} (hf : Continuous f) : deriv (hmInt f) = f :=
  funext fun s ↦ (hmInt_hasDerivAt hf s).deriv

theorem hmInt_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (hmInt f) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun s ↦ (hmInt_hasDerivAt hf.continuous s).differentiableAt, by
    rw [hmInt_deriv hf.continuous]; exact hf⟩

theorem hmInt_eq_zero {f : ℝ → ℝ} (hf : ∀ r, 0 ≤ r → f r = 0) {s : ℝ} (hs : 0 ≤ s) :
    hmInt f s = 0 := by
  unfold hmInt
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
  · simp
  · intro r hr
    rw [uIcc_of_le hs] at hr
    exact hf r hr.1

theorem hmInt_neg_of_neg {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ r, r < 0 → 0 < f r) {s : ℝ}
    (hs : s < 0) : hmInt f s < 0 := by
  unfold hmInt
  rw [intervalIntegral.integral_symm, neg_lt_zero]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun r hr ↦ hf r hr.2) hs

/-- The first antiderivative `Ψ' `. -/
def hmPsi1 : ℝ → ℝ := hmInt hmBDChi

/-- **The Beurling-Deny function**: smooth, convex, `0` on `[0,∞)`, positive on `(-∞,0)`,
with `Ψ'' = χ ∈ [0,1]`. -/
def hmPsi : ℝ → ℝ := hmInt hmPsi1

theorem hmPsi1_contDiff : ContDiff ℝ ∞ hmPsi1 := hmInt_contDiff hmBDChi_contDiff

theorem hmPsi_contDiff : ContDiff ℝ ∞ hmPsi := hmInt_contDiff hmPsi1_contDiff

theorem hmPsi_deriv : deriv hmPsi = hmPsi1 := hmInt_deriv hmPsi1_contDiff.continuous

theorem hmPsi_deriv_deriv : deriv (deriv hmPsi) = hmBDChi := by
  rw [hmPsi_deriv]; exact hmInt_deriv hmBDChi_contDiff.continuous

theorem hmPsi1_eq_zero {s : ℝ} (hs : 0 ≤ s) : hmPsi1 s = 0 :=
  hmInt_eq_zero (fun _ hr ↦ hmBDChi_eq_zero hr) hs

theorem hmPsi_eq_zero {s : ℝ} (hs : 0 ≤ s) : hmPsi s = 0 :=
  hmInt_eq_zero (fun _ hr ↦ hmPsi1_eq_zero hr) hs

theorem hmPsi1_neg {s : ℝ} (hs : s < 0) : hmPsi1 s < 0 :=
  hmInt_neg_of_neg hmBDChi_contDiff.continuous (fun _ hr ↦ hmBDChi_pos hr) hs

theorem hmPsi_pos {s : ℝ} (hs : s < 0) : 0 < hmPsi s := by
  have h : 0 < ∫ r in s..0, -hmPsi1 r :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hmPsi1_contDiff.continuous.neg.intervalIntegrable _ _)
      (fun r hr ↦ neg_pos.2 (hmPsi1_neg hr.2)) hs
  rw [intervalIntegral.integral_neg] at h
  unfold hmPsi hmInt
  rw [intervalIntegral.integral_symm]
  linarith

theorem hmPsi_nonneg (s : ℝ) : 0 ≤ hmPsi s := by
  rcases lt_or_ge s 0 with h | h
  · exact (hmPsi_pos h).le
  · exact (hmPsi_eq_zero h).ge

theorem hmPsi_eq_zero_iff {s : ℝ} : hmPsi s = 0 ↔ 0 ≤ s := by
  refine ⟨fun h ↦ ?_, hmPsi_eq_zero⟩
  by_contra hs
  exact (hmPsi_pos (not_le.1 hs)).ne' h

theorem hmPsi_deriv_zero : deriv hmPsi 0 = 0 := by
  rw [hmPsi_deriv]; exact hmPsi1_eq_zero le_rfl

theorem hmPsi_abs_dd (s : ℝ) : |deriv (deriv hmPsi) s| ≤ 1 := by
  rw [hmPsi_deriv_deriv, abs_of_nonneg (hmBDChi_nonneg s)]; exact hmBDChi_le_one s

theorem hmPsi_dd_nonneg (s : ℝ) : 0 ≤ deriv (deriv hmPsi) s := by
  rw [hmPsi_deriv_deriv]; exact hmBDChi_nonneg s

/-- The reflected function `Ψ(1 - ·)`, vanishing exactly on `(-∞,1]`. -/
def hmPsiR (s : ℝ) : ℝ := hmPsi (1 - s)

theorem hmPsiR_contDiff : ContDiff ℝ ∞ hmPsiR :=
  hmPsi_contDiff.comp (contDiff_const.sub contDiff_id)

theorem hmPsiR_deriv : deriv hmPsiR = fun s ↦ -hmPsi1 (1 - s) := by
  funext s
  have h : HasDerivAt hmPsi (hmPsi1 (1 - s)) (1 - s) := by
    have := (hmPsi_contDiff.differentiable (by simp) (1 - s)).hasDerivAt
    rwa [congrFun hmPsi_deriv] at this
  exact (h.comp_const_sub 1 s).deriv

theorem hmPsiR_deriv_deriv : deriv (deriv hmPsiR) = fun s ↦ hmBDChi (1 - s) := by
  rw [hmPsiR_deriv]
  funext s
  have h : HasDerivAt hmPsi1 (hmBDChi (1 - s)) (1 - s) := hmInt_hasDerivAt hmBDChi_contDiff.continuous _
  have := (h.comp_const_sub 1 s).neg
  rw [neg_neg] at this
  exact this.deriv

theorem hmPsiR_eq_zero_iff {s : ℝ} : hmPsiR s = 0 ↔ s ≤ 1 := by
  rw [hmPsiR, hmPsi_eq_zero_iff]; constructor <;> intro h <;> linarith

theorem hmPsiR_deriv_zero : deriv hmPsiR 0 = 0 := by
  rw [hmPsiR_deriv]; simp [hmPsi1_eq_zero]

end Psi

section Taylor

variable {Θ : ℝ → ℝ} {L : ℝ}

theorem hm_deriv_lipschitz (hΘ : ContDiff ℝ ∞ Θ) (hL : ∀ s, |deriv (deriv Θ) s| ≤ L) (a b : ℝ) :
    |deriv Θ b - deriv Θ a| ≤ L * |b - a| := by
  have hd : ContDiff ℝ ∞ (deriv Θ) := (contDiff_infty_iff_deriv.1 hΘ).2
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv Θ) (s := (univ : Set ℝ)) (C := L)
    (fun x _ ↦ (hd.differentiable (by simp)) x)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using hL x) convex_univ (mem_univ a) (mem_univ b)
  simpa [Real.norm_eq_abs] using this

theorem hm_taylor (hΘ : ContDiff ℝ ∞ Θ) (hL : ∀ s, |deriv (deriv Θ) s| ≤ L) (a δ : ℝ) :
    |Θ (a + δ) - Θ a - deriv Θ a * δ| ≤ L * δ ^ 2 := by
  have hdiff : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hder : ∀ x : ℝ, HasDerivAt (fun s ↦ Θ s - deriv Θ a * s) (deriv Θ x - deriv Θ a) x := by
    intro x
    have h2 : HasDerivAt (fun s : ℝ ↦ deriv Θ a * s) (deriv Θ a) x := by
      simpa using (hasDerivAt_id x).const_mul (deriv Θ a)
    exact (hdiff x).hasDerivAt.sub h2
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s ↦ Θ s - deriv Θ a * s)
    (s := uIcc a (a + δ)) (C := L * |δ|) (fun x _ ↦ (hder x).differentiableAt)
    (fun x hx ↦ by
      rw [(hder x).deriv, Real.norm_eq_abs]
      have h1 := hm_deriv_lipschitz hΘ hL a x
      have h2 : |x - a| ≤ |δ| := by
        have := abs_sub_left_of_mem_uIcc hx
        simpa using this
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL0))
    (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, add_sub_cancel_left] at key
  have e : Θ (a + δ) - deriv Θ a * (a + δ) - (Θ a - deriv Θ a * a) =
      Θ (a + δ) - Θ a - deriv Θ a * δ := by ring
  rw [e] at key
  calc _ ≤ L * |δ| * |δ| := key
    _ = L * δ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem hm_deriv_bound (hΘ : ContDiff ℝ ∞ Θ) (hL : ∀ s, |deriv (deriv Θ) s| ≤ L)
    (h1 : deriv Θ 0 = 0) (a : ℝ) : |deriv Θ a| ≤ L * |a| := by
  have := hm_deriv_lipschitz hΘ hL 0 a
  simpa [h1] using this

theorem hm_Theta_bound (hΘ : ContDiff ℝ ∞ Θ) (hL : ∀ s, |deriv (deriv Θ) s| ≤ L)
    (h0 : Θ 0 = 0) (h1 : deriv Θ 0 = 0) (a : ℝ) : |Θ a| ≤ L * a ^ 2 := by
  have := hm_taylor hΘ hL 0 a
  simpa [h0, h1] using this

theorem hm_lipschitzWith_deriv (hΘ : ContDiff ℝ ∞ Θ) (hL : ∀ s, |deriv (deriv Θ) s| ≤ L) :
    LipschitzWith L.toNNReal (deriv Θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  rw [Real.coe_toNNReal _ hL0, Real.dist_eq, Real.dist_eq]
  exact hm_deriv_lipschitz hΘ hL y x

end Taylor

section Functional

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {Θ : ℝ → ℝ} {L : ℝ}

/-- The energy `J_Θ(f) = ∫ Θ(f) dν`. -/
def hmJ (ν : Measure α) (Θ : ℝ → ℝ) (f : Lp ℝ 2 ν) : ℝ := ∫ x, Θ (f x) ∂ν

theorem hm_integrable_comp (hΘ : ContDiff ℝ ∞ Θ) (hL : ∀ s, |deriv (deriv Θ) s| ≤ L)
    (h0 : Θ 0 = 0) (h1 : deriv Θ 0 = 0) (f : Lp ℝ 2 ν) :
    Integrable (fun x ↦ Θ (f x)) ν := by
  refine Integrable.mono' ((Lp.memLp f).integrable_sq.const_mul L)
    (hΘ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hm_Theta_bound hΘ hL h0 h1 (f x)

/-- **Second-order Taylor bound for the energy** on `L²`. -/
theorem hm_J_taylor (hΘ : ContDiff ℝ ∞ Θ) (hL : ∀ s, |deriv (deriv Θ) s| ≤ L)
    (h0 : Θ 0 = 0) (h1 : deriv Θ 0 = 0) (f d : Lp ℝ 2 ν) :
    |hmJ ν Θ (f + d) - hmJ ν Θ f -
        ⟪(hm_lipschitzWith_deriv hΘ hL).compLp h1 f, d⟫| ≤ L * ‖d‖ ^ 2 := by
  set v := (hm_lipschitzWith_deriv hΘ hL).compLp h1 f with hv
  have hvae : v =ᵐ[ν] deriv Θ ∘ f := LipschitzWith.coeFn_compLp _ _ f
  have hvd : Integrable (fun x ↦ ⟪v x, d x⟫) ν := L2.integrable_inner v d
  have hi1 := hm_integrable_comp hΘ hL h0 h1 (f + d)
  have hi2 := hm_integrable_comp hΘ hL h0 h1 f
  have hsq : Integrable (fun x ↦ L * (d x) ^ 2) ν := (Lp.memLp d).integrable_sq.const_mul L
  have e1 : ⟪v, d⟫ = ∫ x, ⟪v x, d x⟫ ∂ν := L2.inner_def _ _
  have e2 : ‖d‖ ^ 2 = ∫ x, (d x) ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
  have e3 : hmJ ν Θ (f + d) - hmJ ν Θ f - ⟪v, d⟫ =
      ∫ x, (Θ ((f + d) x) - Θ (f x) - ⟪v x, d x⟫) ∂ν := by
    rw [e1, hmJ, hmJ, ← integral_sub hi1 hi2]
    exact (integral_sub (hi1.sub hi2) hvd).symm
  rw [e3]
  have : ‖∫ x, (Θ ((f + d) x) - Θ (f x) - ⟪v x, d x⟫) ∂ν‖ ≤ ∫ x, L * (d x) ^ 2 ∂ν := by
    refine norm_integral_le_of_norm_le hsq ?_
    filter_upwards [hvae, Lp.coeFn_add f d] with x hx hx2
    rw [Real.norm_eq_abs, hx2, Pi.add_apply, Real.inner_apply, hx]
    have := hm_taylor hΘ hL (f x) (d x)
    simpa [Function.comp_apply] using this
  rw [integral_const_mul, ← e2] at this
  simpa [Real.norm_eq_abs] using this

/-- **Fréchet derivative of the energy**: `D J_Θ(f) = ⟪Θ'∘f, ·⟫`. -/
theorem hm_J_hasFDerivAt (hΘ : ContDiff ℝ ∞ Θ) (hL : ∀ s, |deriv (deriv Θ) s| ≤ L)
    (h0 : Θ 0 = 0) (h1 : deriv Θ 0 = 0) (f : Lp ℝ 2 ν) :
    HasFDerivAt (hmJ ν Θ)
      (innerSL ℝ ((hm_lipschitzWith_deriv hΘ hL).compLp h1 f)) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun d : Lp ℝ 2 ν ↦ ‖d‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound L (Eventually.of_forall fun d ↦ ?_)
  have := hm_J_taylor hΘ hL h0 h1 f d
  rw [add_comm f d] at this
  simp only [innerSL_apply_apply, Real.norm_eq_abs, norm_pow]
  rw [add_comm d f] at this
  simpa [sq_abs] using this

/-- **Chain rule along a differentiable curve in `L²`.** -/
theorem hm_J_hasDerivAt (hΘ : ContDiff ℝ ∞ Θ) (hL : ∀ s, |deriv (deriv Θ) s| ≤ L)
    (h0 : Θ 0 = 0) (h1 : deriv Θ 0 = 0) {F : ℝ → Lp ℝ 2 ν} {F' : Lp ℝ 2 ν} {t : ℝ}
    (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s ↦ hmJ ν Θ (F s))
      ⟪(hm_lipschitzWith_deriv hΘ hL).compLp h1 (F t), F'⟫ t := by
  have := (hm_J_hasFDerivAt hΘ hL h0 h1 (F t)).comp_hasDerivAt t hF
  rw [innerSL_apply_apply] at this
  exact this

end Functional

end RicciGeometry
