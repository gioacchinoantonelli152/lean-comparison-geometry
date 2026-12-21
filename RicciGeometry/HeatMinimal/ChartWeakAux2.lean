module

public import RicciGeometry.HeatMinimal.ChartWeakAux

/-!
# Chart weak form on `H¹₀(U)`: the approximating sequence and pairings

* `hmPullTest hμ x₀ hψ`: the chart test function `ψ` on `chartΩ x₀ U` transported to `M`
  (`pullFn x₀ ψ`) as an element of `HmTest hμ U`;
* `hmSeq w`: a fast approximating sequence of `w ∈ H¹₀(U)` (chosen), `hmChartGrad x₀ w` the
  `L²_loc` limit of its chart gradients;
* `hmSeq_ae`: `limFn (hmSeq w) =ᵐ[μ|U] ι w`;
* `hm_ae_chart`, `hm_inner_L2_pull`, `hm_inner_coe_sub`, `hm_integrable_chart`: a.e. transfer to the
  chart, the `L²(U)` pairing with a transported test function, the `H¹`-pairing of test functions
  split into energy and `L²` parts, local integrability in the chart.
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
  {hμ : IsRiemannianVolume n M μ} {U : Set M}

/-- The chart test function `ψ` on `chartΩ x₀ U`, transported to `M`, as a test function on `U`. -/
def hmPullTest (hμ : IsRiemannianVolume n M μ) (x₀ : M) {U : Set M} {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ) : HmTest hμ U :=
  (⟨pullFn x₀ ψ, isTestFnOn_pullFn x₀ hψ⟩ : mTestSubmodule (𝔼 n) U)

theorem hmFn_hmPullTest (x₀ : M) {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ) :
    ((hmPullTest hμ x₀ hψ : HmTest hμ U) : M → ℝ) = pullFn x₀ ψ := rfl

/-! ### The approximating sequence -/

/-- A chosen fast approximating sequence of test functions of `w ∈ H¹₀(U)`. -/
def hmSeq (w : HmH10 hμ U) : ℕ → HmTest hμ U := Classical.choose (exists_hmFastSeq w)

theorem hmSeq_dist (w : HmH10 hμ U) (k : ℕ) :
    dist (hmSeq w k : HmH10 hμ U) w < (1 / 2 : ℝ) ^ (k + 1) :=
  (Classical.choose_spec (exists_hmFastSeq w)).1 k

theorem hmSeq_fast (w : HmH10 hμ U) :
    HmFastSeq (n := n) μ U (fun k ↦ (hmSeq w k : M → ℝ)) :=
  (Classical.choose_spec (exists_hmFastSeq w)).2

theorem hmSeq_tendsto (w : HmH10 hμ U) :
    Tendsto (fun k ↦ (hmSeq w k : HmH10 hμ U)) atTop (𝓝 w) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k ↦ dist_nonneg)
    (fun k ↦ (hmSeq_dist w k).le) ?_)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

/-- The `L²_loc` limit of the chart gradients of the approximating sequence of `w`. -/
def hmChartGrad (x₀ : M) (w : HmH10 hμ U) : (𝔼 n) → (𝔼 n) :=
  chartGradLim x₀ (fun k ↦ (hmSeq w k : M → ℝ))

theorem hm_integrable_sub_sq (φ ψ : HmTest hμ U) :
    Integrable (fun x ↦ ‖(φ : M → ℝ) x - (ψ : M → ℝ) x‖ ^ 2) μ := by
  refine (integrable_hmFn_mul (φ - ψ) (φ - ψ)).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [hmFn_sub, Pi.sub_apply, Real.norm_eq_abs]
  rw [sq_abs, sq]

/-- The pointwise limit of the approximating sequence is a representative of `ι w`. -/
theorem hmSeq_ae (hU : IsOpen U) (w : HmH10 hμ U) :
    limFn (fun k ↦ (hmSeq w k : M → ℝ)) =ᵐ[μ.restrict U] ⇑(hmIota hμ hU w) := by
  have hD := hmSeq_fast (n := n) w
  have hval := limUnder_ae_and_tendsto_eLpNorm (μ := μ.restrict U)
    (f := fun k ↦ (hmSeq w k : M → ℝ)) (a := 1)
    (fun k ↦ (hmFn_continuous (hmSeq w k)).aestronglyMeasurable) zero_le_one
    (fun k l ↦ (hm_integrable_sub_sq (hmSeq w k) (hmSeq w l)).restrict)
    (fun N k l hk hl ↦ by
      have h1 : ∫ x, ‖(hmSeq w k : M → ℝ) x - (hmSeq w l : M → ℝ) x‖ ^ 2 ∂μ.restrict U ≤
          ∫ x, ‖(hmSeq w k : M → ℝ) x - (hmSeq w l : M → ℝ) x‖ ^ 2 ∂μ :=
        setIntegral_le_integral (hm_integrable_sub_sq (hmSeq w k) (hmSeq w l))
          (Eventually.of_forall fun x ↦ by positivity)
      have h2 : ∫ x, ‖(hmSeq w k : M → ℝ) x - (hmSeq w l : M → ℝ) x‖ ^ 2 ∂μ =
          ∫ x, ((hmSeq w k : M → ℝ) x - (hmSeq w l : M → ℝ) x) ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
      have h3 := hD.2.1 N k l hk hl
      rw [one_mul]
      linarith)
  have hι : Tendsto (fun k ↦ eLpNorm ((hmSeq w k : M → ℝ) - ⇑(hmIota hμ hU w)) 2 (μ.restrict U))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ hmIota hμ hU (hmSeq w k : HmH10 hμ U)) atTop
        (𝓝 (hmIota hμ hU w)) := ((hmIota hμ hU).continuous.tendsto w).comp (hmSeq_tendsto w)
    have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1
    refine h2.congr fun k ↦ ?_
    exact (eLpNorm_congr_ae ((hmIota_coe hU (hmSeq w k)).symm.sub EventuallyEq.rfl)).symm
  exact hm_ae_eq_of_tendsto hval.2 hι

/-! ### Transfer to the chart -/

/-- An a.e. identity on `U` holds a.e. on `chartΩ x₀ U` in the chart. -/
theorem hm_ae_chart (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) (x₀ : M) {a b : M → ℝ}
    (h : a =ᵐ[μ.restrict U] b) :
    ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U →
      a ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = b ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
  have h1 : ∀ᵐ z ∂μ, z ∈ U → a z = b z := (ae_restrict_iff' hU.measurableSet).1 h
  filter_upwards [heatGReg_ae_chart hμ x₀ (P := fun z ↦ z ∈ U → a z = b z) h1] with y hy hyΩ
  exact hy hyΩ.1 hyΩ.2

/-- `L²_loc` is stable under a.e. modification on the open set. -/
theorem hm_memLpLoc_congr {Ω : Set (𝔼 n)} {u u' : (𝔼 n) → ℝ} (hu : MemLpLoc Ω 2 u)
    (hae : ∀ᵐ x, x ∈ Ω → u' x = u x) : MemLpLoc Ω 2 u' := by
  intro K hKΩ hK
  refine (hu K hKΩ hK).ae_eq ?_
  refine (ae_restrict_iff' hK.measurableSet).2 ?_
  filter_upwards [hae] with x hx hxK using (hx (hKΩ hxK)).symm

/-- A weight `√det g · g · ψ` with `g ∈ L²_loc` is integrable. -/
theorem hm_integrable_chart (x₀ : M) {Ω : Set (𝔼 n)} (hΩT : Ω ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {g : (𝔼 n) → ℝ} (hg : MemLpLoc Ω 2 g) {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn Ω ψ) :
    Integrable (fun y ↦ √(chartGram x₀ y).det * g y * ψ y) := by
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  set K := tsupport ψ with hKdef
  have hK : IsCompact K := hψ.2.1
  have hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans hΩT
  have hψ0 : ∀ y ∉ K, ψ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  set θ : (𝔼 n) → ℝ := fun y ↦ √(chartGram x₀ y).det * ψ y with hθ
  have hθc : Continuous θ := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    by_cases hy : y ∈ K
    · exact ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).continuousOn.continuousAt
        (hTo.mem_nhds (hKT hy))).mul hψ.1.continuous.continuousAt
    · have hev : θ =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with y' hy'
        simp [hθ, hψ0 y' hy']
      exact continuousAt_const.congr hev.symm
  have hθK : tsupport θ ⊆ K := tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
    simp [hθ, hψ0 y hy]
  refine (integrable_inner_of_tsupport hK (hg K hψ.2.2 hK) hθc hθK).congr
    (Eventually.of_forall fun y ↦ ?_)
  simp only [hθ, real_inner_eq_mul]
  ring

/-! ### Pairings -/

/-- The `L²(U)` inner product of test functions. -/
theorem hm_inner_toL2 (φ ψ : HmTest hμ U) :
    ⟪hmToL2 hμ U φ, hmToL2 hμ U ψ⟫ = ∫ x, (φ : M → ℝ) x * ψ x ∂μ := by
  rw [L2.inner_def]
  have h1 : (∫ x, ⟪(hmToL2 hμ U φ : M → ℝ) x, (hmToL2 hμ U ψ : M → ℝ) x⟫ ∂μ.restrict U)
      = ∫ x in U, (φ : M → ℝ) x * ψ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hmToL2_ae φ, hmToL2_ae ψ] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  rw [h1]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [hmFn_eq_zero_of_notMem ψ hx, mul_zero]

/-- The `H¹` pairing of two test functions in the completion, minus the `L²(U)` pairing of their
images, is the Dirichlet pairing. -/
theorem hm_inner_coe_sub (hU : IsOpen U) (φ ψ : HmTest hμ U) :
    ⟪(φ : HmH10 hμ U), (ψ : HmH10 hμ U)⟫ -
        ⟪hmIota hμ hU (φ : HmH10 hμ U), hmIota hμ hU (ψ : HmH10 hμ U)⟫ =
      dirE (n := n) μ φ ψ := by
  rw [UniformSpace.Completion.inner_coe, hmIota_apply_coe, hmIota_apply_coe, hm_inner_toL2,
    hmTest_inner_def]
  simp only [dirE]
  ring

/-- The `L²(U)` pairing of `g` with a transported chart test function, in the chart. -/
theorem hm_inner_L2_pull (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) (x₀ : M)
    (g : HmL2 μ U) {u : M → ℝ} (hu : u =ᵐ[μ.restrict U] ⇑g) {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ) :
    ⟪g, hmToL2 hμ U (hmPullTest hμ x₀ hψ)⟫ =
      ∫ y, √(chartGram x₀ y).det * u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y := by
  set P := hmPullTest hμ x₀ hψ with hP
  have hgm : Measurable (⇑g : M → ℝ) := (Lp.stronglyMeasurable g).measurable
  rw [L2.inner_def]
  have h1 : (∫ x, ⟪(g : M → ℝ) x, (hmToL2 hμ U P : M → ℝ) x⟫ ∂μ.restrict U)
      = ∫ x in U, (g : M → ℝ) x * pullFn x₀ ψ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hmToL2_ae P] with x h2
    rw [h2]; simp [mul_comm, hP, hmPullTest, hmFn]
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [show pullFn x₀ ψ x = 0 from hmFn_eq_zero_of_notMem P hx, mul_zero],
    heatGReg_integral_mul_pullFn hμ x₀ hgm hψ]
  refine integral_congr_ae ?_
  filter_upwards [hm_ae_chart hμ hU x₀ hu] with y hy
  by_cases hψy : ψ y = 0
  · simp [hψy]
  · have : y ∈ chartΩ (n := n) x₀ U := hψ.2.2 (subset_tsupport _ hψy)
    rw [← hy this]
    ring

end RicciGeometry
