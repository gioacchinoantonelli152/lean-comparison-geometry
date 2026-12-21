module

public import RicciGeometry.HeatMinimal.Energy
public import RicciGeometry.HeatConstruct.GreenRegChart
public import IntermediateCurvature.PDE.ChartTransfer3
public import IntermediateCurvature.PDE.SobolevL2

/-!
# Chart weak form on `H¹₀(U)`: fast sequences and chart convergence

* `HmFastSeq μ U φ`: test functions `φ k` on `U` that are fast Cauchy (`4^{-N}`) in `L²(μ)` and in
  the Dirichlet energy;
* `exists_hmFastSeq`: every `w ∈ H¹₀(U)` is the limit of such a sequence (`dist (φ k) w < 2^{-(k+1)}`);
* `hmChart_conv`: on a compact subset of a chart target, the chart values and chart gradients of a
  fast sequence converge in `L²` (to `limFn φ ∘ Ψ` and `chartGradLim x₀ φ`), a.e. for the gradients
  (this is `IsDirichletSeq.chart_conv` without the equation, with constant `1`);
* `hmChart_exists_const`: the chart `L²` norms of a test function on `K` are bounded by `D ‖φ‖_{H¹}`
  with `D` depending only on the chart and `K` (not on `U`);
* `hm_integral_sq_le_of_tendsto`: lower semicontinuity of `∫ ‖·‖²` under `L²` convergence.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Test functions on `U`, fast Cauchy in `L²(μ)` and in the Dirichlet energy. -/
def HmFastSeq (μ : Measure M) (U : Set M) (φ : ℕ → M → ℝ) : Prop :=
  (∀ k, IsTestFnOn (𝔼 n) U (φ k)) ∧
    (∀ N k l, N ≤ k → N ≤ l → ∫ x, (φ k x - φ l x) ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ N) ∧
    ∀ N k l, N ≤ k → N ≤ l →
      ∫ x, ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ N

section Fast

variable {hμ : IsRiemannianVolume n M μ} {U : Set M}

/-- Every element of `H¹₀(U)` is the limit of a fast Cauchy sequence of test functions. -/
theorem exists_hmFastSeq (w : HmH10 hμ U) :
    ∃ φ : ℕ → HmTest hμ U, (∀ k, dist (φ k : HmH10 hμ U) w < (1 / 2 : ℝ) ^ (k + 1)) ∧
      HmFastSeq (n := n) μ U (fun k ↦ (φ k : M → ℝ)) := by
  have h1 : ∀ k : ℕ, ∃ φ : HmTest hμ U, dist (φ : HmH10 hμ U) w < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe) w _
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1))
    exact ⟨y, by rwa [dist_comm]⟩
  choose φ hφ using h1
  refine ⟨φ, hφ, fun k ↦ hmFn_isTest (φ k), fun N k l hk hl ↦ ?_, fun N k l hk hl ↦ ?_⟩
  all_goals
    have hd : ‖φ k - φ l‖ ≤ (1 / 2 : ℝ) ^ N := by
      have e : ‖φ k - φ l‖ = dist (φ k : HmH10 hμ U) (φ l : HmH10 hμ U) := by
        rw [UniformSpace.Completion.dist_eq, dist_eq_norm]
      have h2 := dist_triangle_right (φ k : HmH10 hμ U) (φ l : HmH10 hμ U) w
      have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h4 : (1 / 2 : ℝ) ^ (l + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h5 : (1 / 2 : ℝ) ^ (N + 1) * 2 = (1 / 2 : ℝ) ^ N := by rw [pow_succ]; ring
      rw [e]
      linarith [hφ k, hφ l]
    have hn2 : ‖φ k - φ l‖ ^ 2 ≤ (1 / 4 : ℝ) ^ N := by
      have : (1 / 4 : ℝ) ^ N = ((1 / 2 : ℝ) ^ N) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hnorm := hmTest_norm_sq (φ k - φ l)
    have hdE := dirE_self_nonneg (φ k - φ l)
    have hI := integral_hmFn_sq_nonneg (φ k - φ l)
  · have : ∫ x, ((φ k : M → ℝ) x - (φ l : M → ℝ) x) ^ 2 ∂μ =
        ∫ x, ((φ k - φ l : HmTest hμ U) : M → ℝ) x * ((φ k - φ l : HmTest hμ U) : M → ℝ) x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by rw [hmFn_sub]; simp [sq])
    rw [this]
    linarith
  · have : ∫ x, ‖rgrad (E := 𝔼 n) ((φ k : M → ℝ) - (φ l : M → ℝ)) x‖ ^ 2 ∂μ =
        dirE (n := n) μ (φ k - φ l : HmTest hμ U) (φ k - φ l : HmTest hμ U) := by
      unfold dirE
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only
      rw [real_inner_self_eq_norm_sq, hmFn_sub]
    rw [this]
    linarith

/-- Convergence in the chart, on a compact subset `K` of the chart target, of a fast sequence. -/
theorem hmChart_conv (hμ : IsRiemannianVolume n M μ) {U : Set M} {φ : ℕ → M → ℝ}
    (hD : HmFastSeq (n := n) μ U φ) (x₀ : M)
    {K : Set (𝔼 n)} (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    (∀ k, MemLp (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K)) ∧
    MemLp (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K) ∧
    Tendsto (fun k ↦ eLpNorm (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm -
      limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K)) atTop (𝓝 0) ∧
    (∀ k, MemLp (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) 2 (volume.restrict K)) ∧
    MemLp (chartGradLim x₀ φ) 2 (volume.restrict K) ∧
    Tendsto (fun k ↦ eLpNorm (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) - chartGradLim x₀ φ) 2
      (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hK hKT
  obtain ⟨c, hc0, hc⟩ := exists_elliptic_chartQ x₀ hK hKT
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hKm := hK.measurableSet
  have hgT : ∀ k, ContDiffOn ℝ ∞ (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun k ↦
    contDiffOn_comp_extChartAt_symm (hD.1 k).1 x₀
  have hgradT : ∀ k, ContinuousOn (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm))
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun k ↦
    continuousOn_gradient hTo ((hgT k).of_le (by simp))
  have htest : ∀ k l, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (φ k - φ l) ∧ HasCompactSupport (φ k - φ l) :=
    fun k l ↦ ⟨(hD.1 k).1.sub (hD.1 l).1, (hD.1 k).2.1.sub (hD.1 l).2.1⟩
  have hval := limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict K)
    (f := fun k ↦ φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (a := 1 / d)
    (fun k ↦ ((hgT k).continuousOn.mono hKT).aestronglyMeasurable hKm) (by positivity)
    (fun k l ↦ (((hgT k).continuousOn.sub (hgT l).continuousOn).mono hKT).norm.pow 2
      |>.integrableOn_compact hK)
    (fun N k l hk hl ↦ by
      have h1 := chart_integral_sq_le hμ x₀ hK hKT hd (htest k l).1 (htest k l).2
      have h2 := hD.2.1 N k l hk hl
      have h3 : d * ∫ y in K, ‖(φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y -
          (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 ≤ (1 / 4 : ℝ) ^ N :=
        le_trans h1 h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
      linarith)
  have hmemv : ∀ k, MemLp (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K) :=
    fun k ↦ memLp_two_of_continuousOn hK ((hgT k).continuousOn.mono hKT)
  have hgrad := limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict K)
    (f := fun k ↦ gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) (a := 1 / (c * d))
    (fun k ↦ ((hgradT k).mono hKT).aestronglyMeasurable hKm) (by positivity)
    (fun k l ↦ (((hgradT k).sub (hgradT l)).mono hKT).norm.pow 2 |>.integrableOn_compact hK)
    (fun N k l hk hl ↦ by
      have h1 := chart_integral_grad_sq_le hμ x₀ hK hKT hd0.le hd hc (htest k l).1 (htest k l).2
      have h2 := hD.2.2 N k l hk hl
      have heq : ∫ y in K, c * ‖gradient ((φ k - φ l) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 =
          c * ∫ y in K, ‖gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y -
            gradient (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hKm fun y hy ↦ ?_
        have hdk := ((hgT k).differentiableOn (by simp)).differentiableAt
          (hTo.mem_nhds (hKT hy))
        have hdl := ((hgT l).differentiableOn (by simp)).differentiableAt
          (hTo.mem_nhds (hKT hy))
        rw [← gradient_sub_apply hdk hdl]
        rfl
      rw [heq] at h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith)
  have hmemg : ∀ k, MemLp (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) 2 (volume.restrict K) :=
    fun k ↦ memLp_two_of_continuousOn hK ((hgradT k).mono hKT)
  refine ⟨hmemv, ?_, hval.2, hmemg, ?_, hgrad.2⟩
  · exact memLp_of_tendsto_eLpNorm hmemv
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmemv k).aestronglyMeasurable) hval.1)
      hval.2
  · exact memLp_of_tendsto_eLpNorm hmemg
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmemg k).aestronglyMeasurable) hgrad.1)
      hgrad.2

/-- The chart `L²` norms of a test function on a compact `K` in the chart target are bounded by
its `H¹` norm, with a constant depending only on the chart and `K` (not on `U`). -/
theorem hmChart_exists_const (hμ : IsRiemannianVolume n M μ) (x₀ : M) {K : Set (𝔼 n)}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (U : Set M) (φ : HmTest hμ U),
      ∫ y in K, ‖(φ : M → ℝ) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)‖ ^ 2 ≤ D * ‖φ‖ ^ 2 ∧
      ∫ y in K, ‖gradient ((φ : M → ℝ) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 ≤ D * ‖φ‖ ^ 2 := by
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hK hKT
  obtain ⟨c, hc0, hc⟩ := exists_elliptic_chartQ x₀ hK hKT
  refine ⟨max (1 / d) (1 / (c * d)), by positivity, fun U φ ↦ ⟨?_, ?_⟩⟩
  · have h1 := chart_integral_sq_le hμ x₀ hK hKT hd (hmFn_contMDiff φ) (hmFn_hasCompactSupport φ)
    have h2 := integral_hmFn_sq_le φ
    have h3 : ∫ z, (φ : M → ℝ) z ^ 2 ∂μ = ∫ z, (φ : M → ℝ) z * φ z ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ sq _)
    have h4 : ∫ y in K, ‖(φ : M → ℝ) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)‖ ^ 2 ≤ (1 / d) * ‖φ‖ ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hd0]; linarith
    exact h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have h1 := chart_integral_grad_sq_le hμ x₀ hK hKT hd0.le hd hc (hmFn_contMDiff φ)
      (hmFn_hasCompactSupport φ)
    have h2 : ∫ z, ‖rgrad (E := 𝔼 n) (φ : M → ℝ) z‖ ^ 2 ∂μ ≤ ‖φ‖ ^ 2 := by
      have h5 := hmTest_norm_sq φ
      have h6 : dirE (n := n) μ φ φ = ∫ z, ‖rgrad (E := 𝔼 n) (φ : M → ℝ) z‖ ^ 2 ∂μ := by
        unfold dirE
        exact integral_congr_ae (Eventually.of_forall fun z ↦ real_inner_self_eq_norm_sq _)
      linarith [integral_hmFn_sq_nonneg φ]
    rw [integral_const_mul] at h1
    have h4 : ∫ y in K, ‖gradient ((φ : M → ℝ) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 ≤
        (1 / (c * d)) * ‖φ‖ ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
    exact h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-! ### Two `L²` lemmas -/

section Lp

variable {α F : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

theorem hm_eLpNorm_toReal_sq {g : α → F} (hg : MemLp g 2 ν) :
    (eLpNorm g 2 ν).toReal ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂ν := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal
    (Real.rpow_nonneg (integral_nonneg fun x ↦ by positivity) _)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x ↦ by positivity)]
  norm_num

/-- Lower semicontinuity of `∫ ‖·‖²` under `L²` convergence. -/
theorem hm_integral_sq_le_of_tendsto {f : ℕ → α → F} {g : α → F} (hf : ∀ k, MemLp (f k) 2 ν)
    (hg : MemLp g 2 ν) (ht : Tendsto (fun k ↦ eLpNorm (f k - g) 2 ν) atTop (𝓝 0))
    {B : ℕ → ℝ} {b : ℝ} (hB : ∀ k, ∫ x, ‖f k x‖ ^ 2 ∂ν ≤ B k) (hBb : Tendsto B atTop (𝓝 b)) :
    ∫ x, ‖g x‖ ^ 2 ∂ν ≤ b := by
  have hb0 : 0 ≤ b := ge_of_tendsto hBb (Eventually.of_forall fun k ↦
    (integral_nonneg fun x ↦ by positivity).trans (hB k))
  have hle : ∀ k, (eLpNorm g 2 ν).toReal ≤ (eLpNorm (f k - g) 2 ν).toReal + √(B k) := by
    intro k
    have h1 : eLpNorm g 2 ν ≤ eLpNorm (f k - g) 2 ν + eLpNorm (f k) 2 ν := by
      have := eLpNorm_sub_le (f := f k) (g := f k - g) (p := 2) (μ := ν) (by norm_num)
      rw [sub_sub_cancel] at this
      rwa [add_comm] at this
    have h2 : eLpNorm g 2 ν ≠ ⊤ := hg.eLpNorm_ne_top
    have h3 : (eLpNorm (f k - g) 2 ν) ≠ ⊤ := ((hf k).sub hg).eLpNorm_ne_top
    have h4 : (eLpNorm (f k) 2 ν) ≠ ⊤ := (hf k).eLpNorm_ne_top
    have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3, h4⟩) h1
    rw [ENNReal.toReal_add h3 h4] at h5
    have h6 : (eLpNorm (f k) 2 ν).toReal ≤ √(B k) := by
      have := hm_eLpNorm_toReal_sq (hf k)
      exact (Real.abs_le_sqrt (by rw [this]; exact hB k)).trans' (le_abs_self _)
    linarith
  have hlim : Tendsto (fun k ↦ (eLpNorm (f k - g) 2 ν).toReal + √(B k)) atTop
      (𝓝 (0 + √b)) := by
    refine Tendsto.add ?_ ((Real.continuous_sqrt.tendsto b).comp hBb)
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simpa [Function.comp_def] using this
  have h7 : (eLpNorm g 2 ν).toReal ≤ √b := by
    have := ge_of_tendsto' hlim hle
    simpa using this
  rw [← hm_eLpNorm_toReal_sq hg]
  calc (eLpNorm g 2 ν).toReal ^ 2 ≤ √b ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h7 2
    _ = b := Real.sq_sqrt hb0

/-- Two `L²` limits of the same sequence agree a.e. -/
theorem hm_ae_eq_of_tendsto {f : ℕ → α → F} {a b : α → F}
    (hta : Tendsto (fun k ↦ eLpNorm (f k - a) 2 ν) atTop (𝓝 0))
    (htb : Tendsto (fun k ↦ eLpNorm (f k - b) 2 ν) atTop (𝓝 0)) : a =ᵐ[ν] b := by
  have hle : ∀ k, eLpNorm (a - b) 2 ν ≤ eLpNorm (f k - a) 2 ν + eLpNorm (f k - b) 2 ν := by
    intro k
    have e : a - b = (f k - b) - (f k - a) := by abel
    rw [e]
    calc _ ≤ eLpNorm (f k - b) 2 ν + eLpNorm (f k - a) 2 ν :=
          eLpNorm_sub_le (by norm_num)
      _ = _ := add_comm _ _
  have h0 : eLpNorm (a - b) 2 ν ≤ 0 := by
    have := ge_of_tendsto' (hta.add htb) hle
    simpa using this
  have h1 : eLpNorm (a - b) 2 ν = 0 := le_antisymm h0 bot_le
  rw [eLpNorm_eq_zero_iff (by norm_num)] at h1
  filter_upwards [h1] with x hx
  simpa [sub_eq_zero] using hx

end Lp

end Fast

end RicciGeometry
