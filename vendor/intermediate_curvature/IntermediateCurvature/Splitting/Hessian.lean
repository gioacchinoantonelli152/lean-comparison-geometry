module

public import IntermediateCurvature.Analysis.GoodCutoff2
public import IntermediateCurvature.Analysis.HessNormContinuous
public import IntermediateCurvature.Analysis.DivergenceTheorem
public import IntermediateCurvature.Analysis.LipSmoothing3
public import IntermediateCurvature.Analysis.CurvatureIdentity

/-!
# Step D of Prop 2.2: the L² Hessian bound

For `u` harmonic on `B_{16r}(x)` with `‖∇u‖ ≤ C₁` on `B_{8r}(x)` and `Ric ≥ -ε/r²`, `4ε ≤ gcKappa n`:
`r² ∫_{B_{2r}} |Hess u|² ≤ (gcConst n / 8) ∫_{B_{8r}} |‖∇u‖² - 1| + ε C₁² μ(B_{8r})`.

Proof: the Bochner identity `rlap_inner_rgrad_self_of_contMDiffAt` with `Δu = 0` and
`Ric ≥ -ε/r²` gives `2|Hess u|² ≤ Δ‖∇u‖² + 2(ε/r²)C₁²` on `B_{8r}`. Integrate against the good
cutoff `φ` of `exists_good_cutoff` at `R = 2r` (`φ = 1` on `B̄_{2r}`, `tsupport φ ⊆ B_{8r}`,
`|Δφ| ≤ gcConst n / (2r)²`), and move the Laplacian to `φ` by Green twice
(`integral_mul_rlap_comm`), subtracting `∫ Δφ = 0` (`integral_rlap_eq_zero`):
`∫ φ Δ‖∇u‖² = ∫ (‖∇u‖² - 1) Δφ ≤ gcConst n/(4r²) ∫_{B_{8r}} |‖∇u‖² - 1|`.
`u` is first replaced by a global smooth function agreeing with it near `B̄_{8r}`
(`exists_global_eq_near`). The constant is derived from
`|Δφ| ≤ gcConst n / R²` at `R = 2r`; the hypothesis `4ε ≤ gcKappa n` is `κR² ≤ gcKappa n`.
No Laplacian-comparison hypothesis is needed (the good cutoff is unconditional).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Green's identity, symmetric form**: `∫ f Δh = ∫ h Δf` for `C²` functions with compact
support. -/
theorem integral_mul_rlap_comm [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    {f h : M → ℝ} (hf : CMDiff 2 f) (hh : CMDiff 2 h) (hfc : HasCompactSupport f)
    (hhc : HasCompactSupport h) :
    ∫ z, f z * rlap (𝔼 n) h z ∂μ = ∫ z, h z * rlap (𝔼 n) f z ∂μ := by
  rw [integral_mul_rlap hμ (hf.of_le (by norm_num)) hh hfc.isCompact
      fun z hz ↦ image_eq_zero_of_notMem_tsupport hz,
    integral_mul_rlap hμ (hh.of_le (by norm_num)) hf hhc.isCompact
      fun z hz ↦ image_eq_zero_of_notMem_tsupport hz]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z ↦ real_inner_comm _ _)

/-- `∫ Δφ = 0` for a `C²` function with compact support (divergence theorem). -/
theorem integral_rlap_eq_zero [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    {φ : M → ℝ} (hφ : CMDiff 2 φ) (hφc : HasCompactSupport φ) :
    ∫ z, rlap (𝔼 n) φ z ∂μ = 0 :=
  integral_rdiv_eq_zero hμ (contMDiff_rgrad hφ) hφc.isCompact
    fun _ hz ↦ rgrad_eq_zero_of_notMem_tsupport hz

omit [MeasurableSpace M] [BorelSpace M] in
/-- `z ↦ ‖∇w‖²` (as an inner product) is `C²` for smooth `w`. -/
theorem contMDiff_inner_rgrad_self {w : M → ℝ} (hw : CMDiff ∞ w) :
    CMDiff 2 (fun z ↦ ⟪rgrad (E := 𝔼 n) w z, rgrad (E := 𝔼 n) w z⟫) := by
  have hR : CMDiff 2 (T% (rgrad (E := 𝔼 n) w)) :=
    contMDiff_rgrad_of_le (k := 2) (by norm_num) (hw.of_le (by simp))
  exact fun z ↦ contMDiffAt_inner_two (k := 2) (hR z) (hR z)

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

omit [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
  [ConnectedSpace M] in
/-- **Pointwise Bochner inequality for a harmonic function**: if `Δw = 0` near `y` and
`Ric ≥ -κ`, then `2|Hess w|² ≤ Δ‖∇w‖² + 2κ‖∇w‖²` at `y`. -/
theorem two_hsNormSq_le_rlap {κ : ℝ} (hRic : RicciGE n M (-κ)) {w : M → ℝ} (hw : CMDiff ∞ w)
    {y : M} (hΔ : rlap (𝔼 n) w =ᶠ[𝓝 y] fun _ ↦ 0) :
    2 * hsNormSq (rhess (𝔼 n) w y) ≤
      rlap (𝔼 n) (fun z ↦ ⟪rgrad (E := 𝔼 n) w z, rgrad (E := 𝔼 n) w z⟫) y +
        2 * κ * ‖rgrad (E := 𝔼 n) w y‖ ^ 2 := by
  rw [rlap_inner_rgrad_self_of_contMDiffAt (hw.of_le (by simp) y),
    (rgrad_rlap_of_eventuallyEq_const hΔ).1, inner_zero_right]
  have := ricci_ge_of_ricciGE hRic y (rgrad (E := 𝔼 n) w y)
  linarith

/-- **L² Hessian bound** (Step D of Prop 2.2, S4). -/
theorem setIntegral_hsNormSq_rhess_le (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {ε r C₁ : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hεn : 4 * ε ≤ gcKappa n)
    (hRic : RicciGE n M (-(ε / r ^ 2))) {x : M} {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball x (ENNReal.ofReal (16 * r))))
    (harm : ∀ y ∈ eball x (ENNReal.ofReal (16 * r)), rlap (𝔼 n) u y = 0)
    (hgrad : ∀ y ∈ eball x (ENNReal.ofReal (8 * r)), ‖rgrad (E := 𝔼 n) u y‖ ≤ C₁) :
    r ^ 2 * ∫ y in eball x (ENNReal.ofReal (2 * r)), hsNormSq (rhess (𝔼 n) u y) ∂μ ≤
      gcConst n / 8 * ∫ y in eball x (ENNReal.ofReal (8 * r)),
          |‖rgrad (E := 𝔼 n) u y‖ ^ 2 - 1| ∂μ +
        ε * C₁ ^ 2 * (μ (eball x (ENNReal.ofReal (8 * r)))).toReal := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  set B2 := eball x (ENNReal.ofReal (2 * r)) with hB2
  set B8 := eball x (ENNReal.ofReal (8 * r)) with hB8
  set U := eball x (ENNReal.ofReal (16 * r)) with hU
  set K8 := closedEBall x (ENNReal.ofReal (8 * r)) with hK8
  have hK8c : IsCompact K8 :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x ENNReal.ofReal_ne_top
  have hK8U : K8 ⊆ U := fun y hy ↦ by
    rw [hK8, mem_closedEBall_ofReal_iff (by positivity)] at hy
    rw [hU, mem_eball_ofReal_iff]; linarith
  have hB8K : B8 ⊆ K8 := eball_subset_closedEBall
  have hB8U : B8 ⊆ U := hB8K.trans hK8U
  have hB8f : μ B8 < ⊤ := measure_eball_lt_top hμ x (8 * r)
  -- the good cutoff at `R = 2r`
  have hκ : 0 ≤ ε / r ^ 2 := by positivity
  have hκR : ε / r ^ 2 * (2 * r) ^ 2 ≤ gcKappa n := by
    rw [show ε / r ^ 2 * (2 * r) ^ 2 = 4 * ε by field_simp; ring]; exact hεn
  obtain ⟨φ, hφs, hφI, hφ1, hφt, hφc, -, hφΔ⟩ :=
    exists_good_cutoff hn hμ (by positivity : (0 : ℝ) < 2 * r) hκ hκR hRic x
  rw [show 4 * (2 * r) = 8 * r by ring] at hφt
  -- a global smooth `w` agreeing with `u` near `B̄_{8r}`
  obtain ⟨w, hws, hwc, -, hwu⟩ := exists_global_eq_near isOpen_eball hK8c hK8U hu
  set g : M → ℝ := fun z ↦ ⟪rgrad (E := 𝔼 n) w z, rgrad (E := 𝔼 n) w z⟫ with hg
  have hgs : CMDiff 2 g := contMDiff_inner_rgrad_self hws
  have hgc : HasCompactSupport g := HasCompactSupport.intro hwc.isCompact fun z hz ↦ by
    simp [hg, rgrad_eq_zero_of_notMem_tsupport hz]
  have hgu : ∀ y ∈ B8, g y = ‖rgrad (E := 𝔼 n) u y‖ ^ 2 := fun y hy ↦ by
    simp only [hg]
    rw [real_inner_self_eq_norm_sq, rgrad_congr (hwu y (hB8K hy))]
  have hu2 : ∀ z ∈ U, CMDiffAt 2 u z := fun z hz ↦
    (hu.contMDiffAt (isOpen_eball.mem_nhds hz)).of_le (by simp)
  -- pointwise Bochner on `B_{8r}`
  have hΔw : ∀ y ∈ B8, rlap (𝔼 n) w =ᶠ[𝓝 y] fun _ ↦ 0 := fun y hy ↦ by
    filter_upwards [isOpen_eball.mem_nhds hy] with z hz
    rw [rlap_congr (hu2 z (hB8U hz)) (hwu z (hB8K hz)), harm z (hB8U hz)]
  set c : ℝ := 2 * (ε / r ^ 2) * C₁ ^ 2 with hc
  have hpt : ∀ y, 2 * (φ y * hsNormSq (rhess (𝔼 n) w y)) ≤
      φ y * rlap (𝔼 n) g y + c * φ y := fun y ↦ by
    by_cases hy : y ∈ tsupport φ
    · have hy8 := hφt hy
      have hb := two_hsNormSq_le_rlap hRic hws (hΔw y hy8)
      have hgr : ‖rgrad (E := 𝔼 n) w y‖ ^ 2 ≤ C₁ ^ 2 := by
        rw [rgrad_congr (hwu y (hB8K hy8))]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgrad y hy8) 2
      have hφ0 := (hφI y).1
      have h2 := mul_le_mul_of_nonneg_left hgr (mul_nonneg two_pos.le hκ)
      have h3 := mul_le_mul_of_nonneg_left hb hφ0
      rw [hc]; nlinarith
    · simp [image_eq_zero_of_notMem_tsupport hy]
  -- integrability
  have hφcont : Continuous φ := hφs.continuous
  have hI1 : Integrable (fun y ↦ φ y * hsNormSq (rhess (𝔼 n) w y)) μ :=
    (hφcont.mul (continuous_hsNormSq_rhess (hws.of_le (by simp)))).integrable_of_hasCompactSupport
      (hφc.mul_right)
  have hI2 : Integrable (fun y ↦ φ y * rlap (𝔼 n) g y) μ :=
    (hφcont.mul (continuous_rlap hgs)).integrable_of_hasCompactSupport hφc.mul_right
  have hI3 : Integrable φ μ := hφcont.integrable_of_hasCompactSupport hφc
  have hφ2 : CMDiff 2 φ := hφs.of_le (by simp)
  have hΔφc : HasCompactSupport (rlap (𝔼 n) φ) :=
    HasCompactSupport.intro hφc.isCompact fun z hz ↦ PDE.rlap_eq_zero_of_notMem_tsupport hz
  have hIg : Integrable (fun y ↦ g y * rlap (𝔼 n) φ y) μ :=
    (hgs.continuous.mul (continuous_rlap hφ2)).integrable_of_hasCompactSupport hΔφc.mul_left
  have hIΔ : Integrable (rlap (𝔼 n) φ) μ :=
    (continuous_rlap hφ2).integrable_of_hasCompactSupport hΔφc
  -- the integrated inequality
  have hmain : 2 * ∫ y, φ y * hsNormSq (rhess (𝔼 n) w y) ∂μ ≤
      ∫ y, φ y * rlap (𝔼 n) g y ∂μ + c * ∫ y, φ y ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hI2 (hI3.const_mul c)]
    exact integral_mono (hI1.const_mul 2) (hI2.add (hI3.const_mul c)) hpt
  -- Green twice
  have hgreen : ∫ y, φ y * rlap (𝔼 n) g y ∂μ = ∫ y, (g y - 1) * rlap (𝔼 n) φ y ∂μ := by
    rw [integral_mul_rlap_comm hμ hφ2 hgs hφc hgc]
    have e : (fun y ↦ (g y - 1) * rlap (𝔼 n) φ y) =
        fun y ↦ g y * rlap (𝔼 n) φ y - rlap (𝔼 n) φ y := funext fun y ↦ by ring
    rw [e, integral_sub hIg hIΔ, integral_rlap_eq_zero hμ hφ2 hφc, sub_zero]
  -- the cutoff bound
  set J := ∫ y in B8, |‖rgrad (E := 𝔼 n) u y‖ ^ 2 - 1| ∂μ with hJ
  have hgB : IntegrableOn (fun y ↦ |g y - 1|) B8 μ :=
    ((hgs.continuous.integrable_of_hasCompactSupport hgc).integrableOn.sub
      (integrableOn_const hB8f.ne)).abs
  have hJB : IntegrableOn (fun y ↦ |‖rgrad (E := 𝔼 n) u y‖ ^ 2 - 1|) B8 μ :=
    hgB.congr_fun (fun y hy ↦ by simp only [hgu y hy]) isOpen_eball.measurableSet
  have hΔb : ∫ y, (g y - 1) * rlap (𝔼 n) φ y ∂μ ≤ gcConst n / (2 * r) ^ 2 * J := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B8) fun y hy ↦ by
      rw [PDE.rlap_eq_zero_of_notMem_tsupport (fun h ↦ hy (hφt h)), mul_zero], hJ,
      ← integral_const_mul]
    refine setIntegral_mono_on (hIg.sub hIΔ |>.integrableOn.congr_fun
      (fun y _ ↦ by simp only [Pi.sub_apply]; ring) isOpen_eball.measurableSet)
      (hJB.const_mul _) isOpen_eball.measurableSet fun y hy ↦ ?_
    rw [← hgu y hy, mul_comm (gcConst n / (2 * r) ^ 2)]
    calc (g y - 1) * rlap (𝔼 n) φ y ≤ |(g y - 1) * rlap (𝔼 n) φ y| := le_abs_self _
      _ = |g y - 1| * |rlap (𝔼 n) φ y| := abs_mul _ _
      _ ≤ |g y - 1| * (gcConst n / (2 * r) ^ 2) :=
          mul_le_mul_of_nonneg_left (hφΔ y) (abs_nonneg _)
  -- `∫ φ ≤ μ(B_{8r})`
  have hφB : ∫ y, φ y ∂μ ≤ μ.real B8 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B8) fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφt h)]
    calc ∫ y in B8, φ y ∂μ ≤ ∫ y in B8, (1 : ℝ) ∂μ :=
          setIntegral_mono_on hI3.integrableOn (integrableOn_const hB8f.ne)
            isOpen_eball.measurableSet fun y _ ↦ (hφI y).2
      _ = μ.real B8 := by rw [setIntegral_const, smul_eq_mul, mul_one]
  -- the left-hand side
  have hlhs : ∫ y in B2, hsNormSq (rhess (𝔼 n) u y) ∂μ ≤
      ∫ y, φ y * hsNormSq (rhess (𝔼 n) w y) ∂μ := by
    calc ∫ y in B2, hsNormSq (rhess (𝔼 n) u y) ∂μ
        = ∫ y in B2, φ y * hsNormSq (rhess (𝔼 n) w y) ∂μ := by
          refine setIntegral_congr_fun isOpen_eball.measurableSet fun y hy ↦ ?_
          have hy8 : y ∈ B8 := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hy
          rw [hφ1 y (eball_subset_closedEBall hy), one_mul,
            rhess_congr ((hws.of_le (by simp)) y) (hwu y (hB8K hy8)).symm]
      _ ≤ ∫ y, φ y * hsNormSq (rhess (𝔼 n) w y) ∂μ :=
          setIntegral_le_integral hI1 (Eventually.of_forall fun y ↦
            mul_nonneg (hφI y).1 (hsNormSq_nonneg _))
  -- assembly
  have hc0 : 0 ≤ c := by positivity
  have key : 2 * ∫ y, φ y * hsNormSq (rhess (𝔼 n) w y) ∂μ ≤
      gcConst n / (2 * r) ^ 2 * J + c * μ.real B8 := by
    have := mul_le_mul_of_nonneg_left hφB hc0
    linarith [hmain, hgreen, hΔb]
  have hr2 : 0 ≤ r ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hlhs hr2
  have h2 := mul_le_mul_of_nonneg_left key hr2
  have e : r ^ 2 * (gcConst n / (2 * r) ^ 2 * J + c * μ.real B8) =
      2 * (gcConst n / 8 * J + ε * C₁ ^ 2 * μ.real B8) := by
    rw [hc]; field_simp; ring
  rw [e] at h2
  rw [← measureReal_def]
  linarith

end IntermediateCurvature
