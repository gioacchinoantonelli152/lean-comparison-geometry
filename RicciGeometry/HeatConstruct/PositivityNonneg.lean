module

public import RicciGeometry.HeatConstruct.PositivityInit
public import RicciGeometry.HeatConstruct.MaxPrinciple
public import RicciGeometry.HeatConstruct.KernelInitSmooth

/-!
# Positivity of the eigen-kernel, part 2: nonnegativity

For `ψ ≥ 0` with a spectral expansion, `u(x, t) = ∫ H(x, y, t) ψ(y) dμ(y)` (and `u(·, 0) = ψ`) is
continuous on `M × [0, T]`, hence by the weak maximum principle `heatMax_nonneg` (given, as hypotheses,
that `u` is `C²` in `x` with `∂ₜ u = Δ u` for `t > 0`) `u ≥ 0`.  A smooth bump then gives `H ≥ 0`.

The regularity hypotheses (`hsm`, `hheat`) are the content of later files.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {ι : Type*} [Countable ι] {φ : ι → M → ℝ} {lam : ι → ℝ}

/-- `u` is continuous on `M × [0, T]`, including `t = 0`. -/
theorem heatPos_u_continuousOn [μ.IsOpenPosMeasure] (h : HeatKerEigenData μ φ lam)
    {ψs : ℕ → M → ℝ} (hc : ∀ m, Continuous (ψs m))
    (hG : ∀ m i, ∫ x, ψs (m + 1) x * φ i x ∂μ = -lam i * ∫ x, ψs m x * φ i x ∂μ) (T : ℝ) :
    ContinuousOn (fun q : M × ℝ => heatPosU μ φ lam (ψs 0) q.1 q.2) (univ ×ˢ Icc 0 T) := by
  obtain ⟨Θ, hΘ, hb⟩ := heatPos_u_uniform h hc hG
  rintro ⟨x₀, t₀⟩ ⟨-, ht₀0, ht₀T⟩
  rcases ht₀0.eq_or_lt with h0 | h0
  · -- `t₀ = 0`
    subst h0
    rw [ContinuousWithinAt, heatPosU_zero]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hψ := (hc 0).continuousAt (x := x₀)
    have hnear : ∀ᶠ z in 𝓝 x₀, dist (ψs 0 z) (ψs 0 x₀) < ε / 2 :=
      Metric.tendsto_nhds.1 hψ (ε / 2) (by positivity)
    have hΘ' : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (Θ t) 0 < ε / 2 :=
      Metric.tendsto_nhds.1 hΘ (ε / 2) (by positivity)
    obtain ⟨δ, hδ, hδ'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 by norm_num)).1 hΘ'
    have hq1 : ∀ᶠ q : M × ℝ in 𝓝 (x₀, (0 : ℝ)), dist (ψs 0 q.1) (ψs 0 x₀) < ε / 2 ∧ q.2 < δ := by
      refine Filter.Eventually.and ?_ ?_
      · exact (continuous_fst.tendsto (x₀, (0 : ℝ))).eventually hnear
      · exact (continuous_snd.tendsto (x₀, (0 : ℝ))).eventually (gt_mem_nhds hδ)
    filter_upwards [nhdsWithin_le_nhds hq1, self_mem_nhdsWithin] with q hq hqS
    obtain ⟨hq1, hq2⟩ := hq
    rcases hqS.2.1.eq_or_lt with e | e
    · simp only [← e, heatPosU_zero]
      linarith [show dist (ψs 0 q.1) (ψs 0 x₀) < ε by linarith]
    · have h3 := hb q.2 e q.1
      have h4 : dist (Θ q.2) 0 < ε / 2 := hδ' ⟨e, hq2⟩
      rw [Real.dist_eq, sub_zero] at h4
      rw [Real.dist_eq] at hq1 ⊢
      have h5 : |heatPosU μ φ lam (ψs 0) q.1 q.2 - ψs 0 x₀| ≤
          |heatPosU μ φ lam (ψs 0) q.1 q.2 - ψs 0 q.1| + |ψs 0 q.1 - ψs 0 x₀| := abs_sub_le _ _ _
      linarith [le_abs_self (Θ q.2)]
  · exact (heatPos_u_continuousAt h (hc 0) x₀ h0).continuousWithinAt

/-- **Nonnegativity of the solution** `u(x, t) = ∫ H(x, y, t) ψ(y) dμ(y)` for `ψ = ψs 0 ≥ 0`, from the weak
maximum principle.  Hypotheses: `u(·, t)` is `C²` and `∂ₜ u = Δ u` for `t > 0` (K6b). -/
theorem heatPos_u_nonneg [μ.IsOpenPosMeasure] (h : HeatKerEigenData μ φ lam)
    {ψs : ℕ → M → ℝ} (hc : ∀ m, Continuous (ψs m))
    (hG : ∀ m i, ∫ x, ψs (m + 1) x * φ i x ∂μ = -lam i * ∫ x, ψs m x * φ i x ∂μ)
    (hψ : ∀ x, 0 ≤ ψs 0 x)
    (hsm : ∀ t, 0 < t → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2
      (fun z ↦ ∫ y, heatKer μ φ lam z y t * ψs 0 y ∂μ))
    (hheat : ∀ x, ∀ t, 0 < t → HasDerivAt (fun s ↦ ∫ y, heatKer μ φ lam x y s * ψs 0 y ∂μ)
      (rlap (𝔼 n) (fun z ↦ ∫ y, heatKer μ φ lam z y t * ψs 0 y ∂μ) x) t)
    (x : M) {t : ℝ} (ht : 0 < t) :
    0 ≤ ∫ y, heatKer μ φ lam x y t * ψs 0 y ∂μ := by
  have hfun : ∀ s, 0 < s → (fun z ↦ heatPosU μ φ lam (ψs 0) z s) =
      fun z ↦ ∫ y, heatKer μ φ lam z y s * ψs 0 y ∂μ :=
    fun s hs ↦ funext fun z ↦ heatPosU_of_ne hs.ne' z
  have := heatMax_nonneg (n := n) (u := fun z s ↦ heatPosU μ φ lam (ψs 0) z s) (T := t)
    (heatPos_u_continuousOn h hc hG t)
    (fun s hs ↦ by rw [hfun s hs.1]; exact hsm s hs.1)
    (fun z s hs ↦ by
      rw [hfun s hs.1]
      refine (hheat z s hs.1).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs.1] with r hr
      exact heatPosU_of_ne hr.ne' z)
    (fun z ↦ by rw [heatPosU_zero]; exact hψ z) x t ⟨ht.le, le_rfl⟩
  rwa [heatPosU_of_ne ht.ne'] at this

variable [T2Space M]

/-- **Nonnegativity of the eigen-kernel.**  Every smooth `ψ` has a spectral expansion (`hψs`; proved for the
concrete eigendata in `heatPos_ker_nonneg_eigen`), and `u = ∫ H ψ` is `C²` in `x` with `∂ₜ u = Δ u`
(`hsm`, `hheat`; K6b).  Then `H(x, y, t) ≥ 0` for `t > 0`. -/
theorem heatPos_ker_nonneg [μ.IsOpenPosMeasure] (h : HeatKerEigenData μ φ lam)
    (hψs : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∃ ψs : ℕ → M → ℝ, ψs 0 = ψ ∧
      (∀ m, Continuous (ψs m)) ∧
      ∀ m i, ∫ x, ψs (m + 1) x * φ i x ∂μ = -lam i * ∫ x, ψs m x * φ i x ∂μ)
    (hsm : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∀ t, 0 < t →
      ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ ∫ y, heatKer μ φ lam z y t * ψ y ∂μ))
    (hheat : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∀ x, ∀ t, 0 < t →
      HasDerivAt (fun s ↦ ∫ y, heatKer μ φ lam x y s * ψ y ∂μ)
        (rlap (𝔼 n) (fun z ↦ ∫ y, heatKer μ φ lam z y t * ψ y ∂μ) x) t)
    (x y : M) {t : ℝ} (ht : 0 < t) :
    0 ≤ heatKer μ φ lam x y t := by
  by_contra hneg
  rw [not_le] at hneg
  have hg : Continuous (fun z ↦ heatKer μ φ lam x z t) := heatKer_continuous_right h ht x
  have hU : {z | heatKer μ φ lam x z t < 0} ∈ 𝓝 y :=
    hg.continuousAt.eventually (gt_mem_nhds hneg)
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, 𝔼 n)) y).mem_iff.1 hU
  have hbs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (b : M → ℝ) := b.contMDiff
  obtain ⟨ψs, h0, hc, hG⟩ := hψs b hbs
  have hnn := heatPos_u_nonneg (n := n) h hc hG (fun z ↦ by rw [h0]; exact b.nonneg)
    (by rw [h0]; exact hsm b hbs) (by rw [h0]; exact hheat b hbs) x ht
  rw [h0] at hnn
  have hpos : 0 < ∫ z, -(heatKer μ φ lam x z t * b z) ∂μ := by
    refine (hg.mul b.continuous).neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun z ↦ ?_) (x := y) ?_
    · by_cases hz : b z = 0
      · simp [hz]
      · have : z ∈ tsupport b := subset_tsupport _ hz
        have h1 : heatKer μ φ lam x z t < 0 := hb this
        have h2 : 0 ≤ b z := b.nonneg
        simp only [Pi.zero_apply]
        nlinarith
    · rw [b.eq_one]
      simp only [mul_one, neg_ne_zero]
      exact hneg.ne
  rw [integral_neg] at hpos
  linarith

section Eigen

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]

/-- Every smooth function has a spectral expansion for the concrete eigendata of the Green operator. -/
theorem heatPos_smooth_expansion (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (ψ : M → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ) :
    ∃ ψs : ℕ → M → ℝ, ψs 0 = ψ ∧ (∀ m, Continuous (ψs m)) ∧
      ∀ m i, ∫ x, ψs (m + 1) x * heatEigFun hn hμ b ν i x ∂μ =
        -(ν i)⁻¹ * ∫ x, ψs m x * heatEigFun hn hμ b ν i x ∂μ := by
  refine ⟨fun m ↦ (rlap (𝔼 n))^[m] ψ, rfl, fun m ↦ (heatKInit_iter_smooth hψ m).continuous,
    fun m i ↦ ?_⟩
  have := heatKInit_green hn hμ b ν hν heig (heatKInit_iter_smooth hψ m) i
  simpa [Function.iterate_succ_apply'] using this

/-- **Nonnegativity of the concrete eigen-kernel** `H = heatKer μ (heatEigFun …) (ν⁻¹)`, conditional on the
regularity hypotheses `hsm`, `hheat` for `u = ∫ H ψ` (K6b). -/
theorem heatPos_ker_nonneg_eigen [μ.IsOpenPosMeasure] (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i)
    (hsm : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∀ t, 0 < t →
      ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i))
        (fun i ↦ (ν i)⁻¹) z y t * ψ y ∂μ))
    (hheat : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ψ → ∀ x, ∀ t, 0 < t →
      HasDerivAt (fun s ↦ ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i))
          (fun i ↦ (ν i)⁻¹) x y s * ψ y ∂μ)
        (rlap (𝔼 n) (fun z ↦ ∫ y, heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i))
          (fun i ↦ (ν i)⁻¹) z y t * ψ y ∂μ) x) t)
    (x y : M) {t : ℝ} (ht : 0 < t) :
    0 ≤ heatKer μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) x y t := by
  have := heatL2_isFiniteMeasure hμ
  exact heatPos_ker_nonneg (heatEigS_kernelData hn hμ b ν hν heig)
    (fun ψ hψ ↦ by simpa using heatPos_smooth_expansion hn hμ b ν hν heig ψ hψ) hsm hheat x y ht

end Eigen

end RicciGeometry
