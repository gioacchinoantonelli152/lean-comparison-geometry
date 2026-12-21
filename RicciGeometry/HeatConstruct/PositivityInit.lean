module

public import RicciGeometry.HeatConstruct.KernelInitSmoothAbs

/-!
# Positivity of the eigen-kernel, part 1: the solution `u` is continuous up to `t = 0`

For `ψ` with a spectral expansion (`ψs`, as in `heatKInit_initial_abs`), the function
`u(x, t) = ∫ H(x, y, t) ψ(y) dμ(y)` for `t > 0`, `u(x, 0) = ψ(x)` is continuous on `M × [0, T]`.
The kernel is jointly continuous in `(x, y, t)` on `t ≥ t₁ > 0` and `u(·, t) → ψ` uniformly in `x`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Filter
open scoped Topology

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Countable ι] {μ : Measure M} [IsFiniteMeasure μ] {φ : ι → M → ℝ} {lam : ι → ℝ}

/-- The solution with initial datum `ψ`: `u(x, t) = ∫ H(x, y, t) ψ(y) dμ(y)` for `t ≠ 0`, `u(x, 0) = ψ x`. -/
def heatPosU (μ : Measure M) (φ : ι → M → ℝ) (lam : ι → ℝ) (ψ : M → ℝ) (x : M) (t : ℝ) : ℝ :=
  if t = 0 then ψ x else ∫ y, heatKer μ φ lam x y t * ψ y ∂μ

theorem heatPosU_zero (ψ : M → ℝ) (x : M) : heatPosU μ φ lam ψ x 0 = ψ x := by
  simp [heatPosU]

theorem heatPosU_of_ne {ψ : M → ℝ} {t : ℝ} (ht : t ≠ 0) (x : M) :
    heatPosU μ φ lam ψ x t = ∫ y, heatKer μ φ lam x y t * ψ y ∂μ := by
  simp [heatPosU, ht]

/-- Joint continuity of the kernel in `(x, y, t)` for `t ≥ t₁ > 0`. -/
theorem heatPos_ker_continuousOn (h : HeatKerEigenData μ φ lam) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ContinuousOn (fun p : M × M × ℝ => heatKer μ φ lam p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ Ici t₁) := by
  obtain ⟨u, hu, hb⟩ := heatKer_uniform_summable h ht₁
  unfold heatKer
  refine continuousOn_const.add (continuousOn_tsum (fun i => ?_) hu (fun i p hp => ?_))
  · refine Continuous.continuousOn ?_
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.comp continuous_snd))).mul
      (((h.cont i).comp continuous_fst).mul ((h.cont i).comp (continuous_fst.comp continuous_snd)))
  · have ht : t₁ ≤ p.2.2 := hp.2.2
    have hl := (h.lam_pos i).le
    have hexp : Real.exp (-lam i * p.2.2) ≤ Real.exp (-lam i * t₁) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h5 := hb i p.1 p.2.1
    rw [Real.norm_eq_abs]
    refine le_trans ?_ h5
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul (Real.exp (-lam i * t₁)),
      abs_of_pos (Real.exp_pos (-lam i * t₁)), abs_mul]
    exact mul_le_mul_of_nonneg_right hexp (by positivity)

/-- `u` is continuous at every point with `t > 0`. -/
theorem heatPos_u_continuousAt [CompactSpace M] [FirstCountableTopology M] [LocallyCompactSpace M]
    (h : HeatKerEigenData μ φ lam) {ψ : M → ℝ} (hψ : Continuous ψ)
    (x₀ : M) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun q : M × ℝ => heatPosU μ φ lam ψ q.1 q.2) (x₀, t₀) := by
  set t₁ := t₀ / 2 with ht₁def
  have ht₁ : 0 < t₁ := by positivity
  have hk : Continuous (fun p : M × M × ℝ => heatKer μ φ lam p.1 p.2.1 (max p.2.2 t₁)) := by
    have hc := (heatPos_ker_continuousOn h ht₁).comp_continuous
      (f := fun p : M × M × ℝ => (p.1, p.2.1, max p.2.2 t₁))
      (by fun_prop) (fun p => ⟨mem_univ _, mem_univ _, le_max_right _ _⟩)
    exact hc
  have hG : Continuous (fun q : M × ℝ => ∫ y, heatKer μ φ lam q.1 y (max q.2 t₁) * ψ y ∂μ) := by
    have := continuous_parametric_integral_of_continuous (μ := μ) (s := (univ : Set M))
      (f := fun (q : M × ℝ) (y : M) => heatKer μ φ lam q.1 y (max q.2 t₁) * ψ y)
      (by
        refine Continuous.mul ?_ (hψ.comp continuous_snd)
        exact hk.comp (by fun_prop : Continuous fun p : (M × ℝ) × M => (p.1.1, p.2, p.1.2)))
      isCompact_univ
    simpa using this
  refine hG.continuousAt.congr ?_
  have : ∀ᶠ q : M × ℝ in 𝓝 (x₀, t₀), t₁ < q.2 :=
    (continuous_snd.continuousAt.eventually (lt_mem_nhds (show t₁ < t₀ by rw [ht₁def]; linarith)))
  filter_upwards [this] with q hq
  have hq0 : q.2 ≠ 0 := (ht₁.trans hq).ne'
  rw [heatPosU_of_ne hq0, max_eq_left hq.le]

/-- Uniform convergence to the initial datum: `|u(x, t) - ψ(x)| ≤ Θ(t)` with `Θ(t) → 0`. -/
theorem heatPos_u_uniform [CompactSpace M] [μ.IsOpenPosMeasure] (h : HeatKerEigenData μ φ lam)
    {ψs : ℕ → M → ℝ} (hc : ∀ m, Continuous (ψs m))
    (hG : ∀ m i, ∫ x, ψs (m + 1) x * φ i x ∂μ = -lam i * ∫ x, ψs m x * φ i x ∂μ) :
    ∃ Θ : ℝ → ℝ, Tendsto Θ (𝓝[>] 0) (𝓝 0) ∧
      ∀ t, 0 < t → ∀ x, |heatPosU μ φ lam (ψs 0) x t - ψs 0 x| ≤ Θ t := by
  obtain ⟨w, hw, hb⟩ := heatKInit_majorant h hc hG
  set ψ := ψs 0 with hψdef
  have hψc : Continuous ψ := hc 0
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hψc.continuousOn
  have hB' : ∀ z, |ψ z| ≤ B := fun z => by simpa using hB z (mem_univ z)
  set c : ι → ℝ := fun i => ∫ x, ψ x * φ i x ∂μ with hcdef
  set v : ι → ℝ := fun i => |w i| with hvdef
  have hv : Summable v := hw.abs
  have hbv : ∀ i y, |c i * φ i y| ≤ v i := fun i y => (hb i y).trans (le_abs_self _)
  set Θ : ℝ → ℝ := fun t => ∑' i, (1 - Real.exp (-lam i * t)) * v i with hΘ
  have hexp : ∀ t : ℝ, 0 < t → ∀ i, 0 ≤ 1 - Real.exp (-lam i * t) ∧ 1 - Real.exp (-lam i * t) ≤ 1 := by
    intro t ht i
    have hl := h.lam_pos i
    have h1 : Real.exp (-lam i * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := Real.exp_pos (-lam i * t)
    constructor <;> linarith
  refine ⟨Θ, ?_, fun t ht x => ?_⟩
  · have := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
      (f := fun (t : ℝ) i => (1 - Real.exp (-lam i * t)) * v i) (g := fun _ => (0 : ℝ))
      (bound := v) hv (fun i => ?_) ?_
    · rw [tsum_zero] at this; exact this
    · have : Tendsto (fun t : ℝ => (1 - Real.exp (-lam i * t)) * v i) (𝓝 0) (𝓝 ((1 - Real.exp (-lam i * 0)) * v i)) :=
        ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht k
      obtain ⟨h1, h2⟩ := hexp t ht k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
      calc (1 - Real.exp (-lam k * t)) * |v k| ≤ 1 * |v k| := by gcongr
        _ = v k := by simp [hvdef]
  · have ht' : t ≠ 0 := ht.ne'
    rw [heatPosU_of_ne ht', heatKer_integral_mul h ht x hψc hB']
    obtain ⟨he, -⟩ := heatKInit_expansion h hc hG x
    rw [← hψdef] at he
    set a : ℝ := (μ.real univ)⁻¹ * ∫ z, ψ z ∂μ
    have hs1 : Summable fun i => Real.exp (-lam i * t) * (c i * φ i x) := by
      refine Summable.of_norm_bounded hv fun i => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-lam i * t) * |c i * φ i x| ≤ 1 * v i := by
            have := (hexp t ht i).1
            have h3 := Real.exp_pos (-lam i * t)
            have h4 : Real.exp (-lam i * t) ≤ 1 := by linarith
            exact mul_le_mul h4 (hbv i x) (abs_nonneg _) zero_le_one
        _ = v i := one_mul _
    have hs2 : Summable fun i => c i * φ i x := Summable.of_norm_bounded hv fun i => by
      simpa using hbv i x
    have e1 : ∀ i, Real.exp (-lam i * t) * φ i x * ∫ z, φ i z * ψ z ∂μ =
        Real.exp (-lam i * t) * (c i * φ i x) := fun i => by
      have : ∫ z, φ i z * ψ z ∂μ = c i := by
        simp only [hcdef]; exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
      rw [this]; ring
    simp_rw [e1]
    rw [he]
    have hd : a + ∑' i, Real.exp (-lam i * t) * (c i * φ i x) - (a + ∑' i, c i * φ i x) =
        ∑' i, (Real.exp (-lam i * t) * (c i * φ i x) - c i * φ i x) := by
      rw [hs1.tsum_sub hs2]; ring
    rw [hd]
    have hg : Summable fun i => (1 - Real.exp (-lam i * t)) * v i :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (hexp t ht i).1 (abs_nonneg _))
        (fun i => by
          have := mul_le_mul_of_nonneg_right (hexp t ht i).2 (abs_nonneg (w i))
          simpa [hvdef] using this) hv
    have := tsum_of_norm_bounded hg.hasSum (f := fun i => Real.exp (-lam i * t) * (c i * φ i x) - c i * φ i x)
      (fun i => by
        have e : Real.exp (-lam i * t) * (c i * φ i x) - c i * φ i x =
            -((1 - Real.exp (-lam i * t)) * (c i * φ i x)) := by ring
        rw [e, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hexp t ht i).1]
        exact mul_le_mul_of_nonneg_left (hbv i x) (hexp t ht i).1)
    rw [Real.norm_eq_abs] at this
    exact this

end RicciGeometry
