module

public import RicciGeometry.HeatMinimal.SemigroupAbs
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Real analyticity in time of the abstract heat semigroup

For a Hilbert basis `b` with multipliers `lam i ≥ 0`, `t ↦ ⟪a, P_t c⟫` is real analytic on `(0,∞)`:
it is the restriction to the real axis of the holomorphic Dirichlet series
`z ↦ Σ e^{-λ_i z} a_i c_i` on `Re z > 0`. Consequences: an identity theorem (`hmSG_inner_eq_zero_of_*`)
and the semigroup identity `⟪a, P_t a⟫ = ‖P_{t/2} a‖²`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped RealInnerProductSpace Topology

set_option linter.unusedSectionVars false

namespace RicciGeometry

section Analytic

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hl : ∀ i, 0 ≤ lam i)

include hl

/-- `Σ |a_i c_i|` is summable. -/
theorem hmBasis_summable_abs_mul (a c : H) :
    Summable (fun i ↦ |b.repr a i * b.repr c i|) := by
  have ha := (hmBasis_hasSum_sq (b := b) a).summable
  have hc := (hmBasis_hasSum_sq (b := b) c).summable
  refine Summable.of_nonneg_of_le (fun i ↦ abs_nonneg _)
    (fun i ↦ ?_) ((ha.add hc).mul_left (1 / 2))
  rw [abs_mul]
  nlinarith [sq_nonneg (|b.repr a i| - |b.repr c i|), sq_abs (b.repr a i), sq_abs (b.repr c i)]

/-- The coordinate series for `⟪a, P_t c⟫`, `t > 0`. -/
theorem hmSG_inner_eq_tsum (a c : H) {t : ℝ} (ht : 0 < t) :
    ⟪a, hmSG b hl t c⟫ = ∑' i, Real.exp (-lam i * t) * (b.repr a i * b.repr c i) := by
  rw [real_inner_comm (hmSG b hl t c) a]
  have h := (hmDiag_inner_hasSum (b := b) (fun i ↦ Real.exp (-lam i * max t 0)) (hmExp_bdd hl t) c a).tsum_eq
  rw [hmSG, ← h]
  refine tsum_congr fun i ↦ ?_
  simp only [max_eq_left ht.le]
  ring

/-- **Real analyticity in time** of `t ↦ ⟪a, P_t c⟫` on `(0,∞)`. -/
theorem hmSG_inner_analytic (a c : H) :
    AnalyticOnNhd ℝ (fun t ↦ ⟪a, hmSG b hl t c⟫) (Ioi 0) := by
  set u : ι → ℝ := fun i ↦ |b.repr a i * b.repr c i| with hu
  let F : ι → ℂ → ℂ := fun i z ↦ Complex.exp (-(lam i : ℂ) * z) * ((b.repr a i * b.repr c i : ℝ) : ℂ)
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' i, F i w) {z : ℂ | 0 < z.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := u)
      (hmBasis_summable_abs_mul b hl a c) (fun i ↦ ?_) hU (fun i w hw ↦ ?_)
    · exact Differentiable.differentiableOn (by fun_prop)
    · simp only [F, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have : (-(lam i : ℂ) * w).re = -lam i * w.re := by simp
      rw [this]
      have h1 : Real.exp (-lam i * w.re) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hl i, (show 0 < w.re from hw)]
      simp only [hu, abs_mul]
      exact mul_le_of_le_one_left (by positivity) h1
  have han := hdiff.analyticOnNhd hU
  intro t ht
  have hF : AnalyticAt ℝ (fun x : ℝ ↦ (∑' i, F i (x : ℂ)).re) t := by
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ ∑' i, F i w) (t : ℂ) :=
      han _ (by simpa using ht)
    have h2 := h1.restrictScalars (𝕜 := ℝ)
    exact (Complex.reCLM.analyticAt _).comp (h2.comp (Complex.ofRealCLM.analyticAt t))
  refine hF.congr ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  have hx : (0 : ℝ) < x := hx
  rw [hmSG_inner_eq_tsum b hl a c hx]
  have : ∑' i, F i (x : ℂ) = ((∑' i, Real.exp (-lam i * x) * (b.repr a i * b.repr c i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun i ↦ ?_
    simp only [F]
    push_cast
    ring_nf
  rw [this, Complex.ofReal_re]

/-- Identity theorem: vanishing on a set accumulating at a point `t₀ > 0` forces vanishing for all
`t > 0`. -/
theorem hmSG_inner_eq_zero_of_frequently (a c : H) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∃ᶠ t in 𝓝[≠] t₀, ⟪a, hmSG b hl t c⟫ = 0) {t : ℝ} (ht : 0 < t) :
    ⟪a, hmSG b hl t c⟫ = 0 :=
  (hmSG_inner_analytic b hl a c).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_Ioi ht₀ h ht

/-- Vanishing on a nonempty open interval inside `(0,∞)` forces vanishing for all `t > 0`. -/
theorem hmSG_inner_eq_zero_of_Ioo (a c : H) {s e : ℝ} (hs : 0 ≤ s) (hse : s < e)
    (h : ∀ t ∈ Ioo s e, ⟪a, hmSG b hl t c⟫ = 0) {t : ℝ} (ht : 0 < t) :
    ⟪a, hmSG b hl t c⟫ = 0 := by
  have hm : (s + e) / 2 ∈ Ioo s e := ⟨by linarith, by linarith⟩
  refine hmSG_inner_eq_zero_of_frequently b hl a c (t₀ := (s + e) / 2) (by linarith) ?_ ht
  have : ∀ᶠ x in 𝓝 ((s + e) / 2), x ∈ Ioo s e := Ioo_mem_nhds hm.1 hm.2
  exact ((this.filter_mono nhdsWithin_le_nhds).mono fun x hx ↦ h x hx).frequently

/-- `⟪a, P_t a⟫ = ‖P_{t/2} a‖²` for `t ≥ 0`. -/
theorem hmSG_inner_self_eq_norm_sq (a : H) {t : ℝ} (ht : 0 ≤ t) :
    ⟪a, hmSG b hl t a⟫ = ‖hmSG b hl (t / 2) a‖ ^ 2 := by
  have h2 : hmSG b hl t = hmSG b hl (t / 2) ∘L hmSG b hl (t / 2) := by
    rw [← hmSG_add b hl (by linarith) (by linarith)]; congr 1; ring
  rw [h2, ContinuousLinearMap.comp_apply, ← real_inner_self_eq_norm_sq]
  exact ((hmSG_isSymmetric b hl (t / 2)) a (hmSG b hl (t / 2) a)).symm

/-- If `⟪a, P_t c⟫ = 0` for all `t > 0` then `⟪a, c⟫ = 0` (strong continuity at `0⁺`). -/
theorem hmSG_inner_eq_zero_of_forall_pos (a c : H)
    (h : ∀ t, 0 < t → ⟪a, hmSG b hl t c⟫ = 0) : ⟪a, c⟫ = 0 := by
  have h1 : Tendsto (fun t ↦ ⟪a, hmSG b hl t c⟫) (𝓝[>] 0) (𝓝 ⟪a, c⟫) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp (hmSG_tendsto_id b hl c)
  have h2 : Tendsto (fun t ↦ ⟪a, hmSG b hl t c⟫) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (h t ht).symm)
  exact tendsto_nhds_unique h1 h2

end Analytic

end RicciGeometry
