module

public import IntermediateCurvature.PDE.ChartTransfer2
public import IntermediateCurvature.PDE.Regularity
public import IntermediateCurvature.PDE.Dirichlet

/-!
# Chart transfer of the variational solution

A **Dirichlet sequence** `φ_k` for `h` on `U` (`IsDirichletSeq`): test functions on `U`, fast
Cauchy in `L²(μ)` and in the Dirichlet energy, with `∫⟪∇h + ∇φ_k, ∇ψ⟫ → 0` for every test
function `ψ` on `U`. Its pointwise limit is `limFn φ`.

Main result, **`IsDirichletSeq.isWeakSolutionOn`**: in every preferred chart `x₀`, the function
`(h + limFn φ) ∘ φ⁻¹` is a weak solution of `div(A ∇ũ) = 0` on `Ω = φ(U ∩ dom φ)`, with
`A = √det g · g^{ij}` (`chartA`) and weak gradient `∇(h ∘ φ⁻¹) + lim ∇(φ_k ∘ φ⁻¹)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature.PDE

/-! ### Euclidean limit lemmas -/

section Euclid

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem memLp_two_of_continuousOn {F : Type*} [NormedAddCommGroup F] {K : Set V}
    (hK : IsCompact K) {u : V → F} (hu : ContinuousOn u K) : MemLp u 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu
  exact MemLp.of_bound (hu.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall hC))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Integrability of `⟪u, θ⟫` for `u ∈ L²(K)` and `θ` continuous with support in `K`. -/
theorem integrable_inner_of_tsupport {K : Set V} (hK : IsCompact K) {u θ : V → E}
    (hu : MemLp u 2 (volume.restrict K)) (hθ : Continuous θ) (hθK : tsupport θ ⊆ K) :
    Integrable (fun y ↦ ⟪u y, θ y⟫) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨Λ, hΛ⟩ := hK.exists_bound_of_continuousOn hθ.continuousOn
  have hon : IntegrableOn (fun y ↦ ⟪u y, θ y⟫) K := by
    refine Integrable.mono' ((hu.integrable (by norm_num)).norm.mul_const Λ)
      (hu.aestronglyMeasurable.inner hθ.aestronglyMeasurable) ((ae_restrict_iff' hK.measurableSet).2
        (Eventually.of_forall fun y hy ↦ ?_))
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hΛ y hy) (norm_nonneg _))
  refine hon.integrable_of_forall_notMem_eq_zero fun y hy ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hθK h)), inner_zero_right]

theorem integral_inner_eq_setIntegral {K : Set V} {u θ : V → E} (hθK : tsupport θ ⊆ K) :
    ∫ y, ⟪u y, θ y⟫ = ∫ y in K, ⟪u y, θ y⟫ := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hθK h)), inner_zero_right]

/-- `L²(K)` convergence gives convergence of `∫ ⟪f_k, θ⟫` for `θ` continuous, supported in `K`. -/
theorem tendsto_integral_inner_of_tsupport {K : Set V} (hK : IsCompact K) {f : ℕ → V → E}
    {g θ : V → E} (hf : ∀ k, MemLp (f k) 2 (volume.restrict K))
    (hg : MemLp g 2 (volume.restrict K)) (hθ : Continuous θ) (hθK : tsupport θ ⊆ K)
    (h : Tendsto (fun k ↦ eLpNorm (f k - g) 2 (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ y, ⟪f k y, θ y⟫) atTop (𝓝 (∫ y, ⟪g y, θ y⟫)) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨Λ, hΛ⟩ := hK.exists_bound_of_continuousOn hθ.continuousOn
  set Λ' := max Λ 0
  have hΛ' : ∀ y, ‖θ y‖ ≤ Λ' := by
    intro y
    by_cases hy : y ∈ K
    · exact (hΛ y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hθK h)), norm_zero]
      exact le_max_right _ _
  simp_rw [integral_inner_eq_setIntegral hθK]
  exact tendsto_integral_inner_of_tendsto_eLpNorm hf hg hθ.aestronglyMeasurable hΛ' h

end Euclid

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}


/-- `φ` is a **Dirichlet sequence** for the boundary datum `h` on `U` (with `L²` constant `C`). -/
def IsDirichletSeq (μ : Measure M) (U : Set M) (h : M → ℝ) (C : ℝ) (φ : ℕ → M → ℝ) : Prop :=
  (∀ k, IsTestFnOn (𝔼 n) U (φ k)) ∧
    (∀ N k l, N ≤ k → N ≤ l → ∫ x, (φ k x - φ l x) ^ 2 ∂μ ≤ C * (1 / 4 : ℝ) ^ N) ∧
    (∀ N k l, N ≤ k → N ≤ l →
      ∫ x, ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ N) ∧
    ∀ ψ, IsTestFnOn (𝔼 n) U ψ → Tendsto (fun k ↦ dirE (n := n) μ h ψ + dirE (n := n) μ (φ k) ψ) atTop (𝓝 0)

/-- Pointwise limit of a sequence of functions (junk value where it does not converge). -/
def limFn (φ : ℕ → M → ℝ) (z : M) : ℝ := limUnder atTop fun k ↦ φ k z

/-- Pointwise limit of the Euclidean gradients of `φ_k` in the chart at `x₀`. -/
def chartGradLim (x₀ : M) (φ : ℕ → M → ℝ) (y : 𝔼 n) : 𝔼 n :=
  limUnder atTop fun k ↦ gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y

/-- Convergence in the chart, on a compact subset `K` of the chart target. -/
theorem IsDirichletSeq.chart_conv (hμ : IsRiemannianVolume n M μ) {U : Set M} {h : M → ℝ}
    {C : ℝ} {φ : ℕ → M → ℝ} (hD : IsDirichletSeq (n := n) μ U h C φ) (hC : 0 ≤ C) (x₀ : M)
    {K : Set (𝔼 n)} (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    (∀ k, MemLp (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K)) ∧
    MemLp (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K) ∧
    Tendsto (fun k ↦ eLpNorm (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm - limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K)) atTop
      (𝓝 0) ∧
    (∀ k, MemLp (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) 2 (volume.restrict K)) ∧
    MemLp (chartGradLim x₀ φ) 2 (volume.restrict K) ∧
    Tendsto (fun k ↦ eLpNorm (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) - chartGradLim x₀ φ) 2
      (volume.restrict K)) atTop (𝓝 0) ∧
    (∀ᵐ y ∂(volume.restrict K), Tendsto (fun k ↦ gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y) atTop
      (𝓝 (chartGradLim x₀ φ y))) := by
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hK hKT
  obtain ⟨c, hc0, hc⟩ := exists_elliptic_chartQ x₀ hK hKT
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hKm := hK.measurableSet
  have hgT : ∀ k, ContDiffOn ℝ ∞ (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun k ↦
    contDiffOn_comp_extChartAt_symm (hD.1 k).1 x₀
  have hgradT : ∀ k, ContinuousOn (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun k ↦
    continuousOn_gradient hTo ((hgT k).of_le (by simp))
  have htest : ∀ k l, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (φ k - φ l) ∧ HasCompactSupport (φ k - φ l) :=
    fun k l ↦ ⟨(hD.1 k).1.sub (hD.1 l).1, (hD.1 k).2.1.sub (hD.1 l).2.1⟩
  -- values
  have hval := limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict K)
    (f := fun k ↦ φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (a := C / d)
    (fun k ↦ ((hgT k).continuousOn.mono hKT).aestronglyMeasurable hKm) (by positivity)
    (fun k l ↦ (((hgT k).continuousOn.sub (hgT l).continuousOn).mono hKT).norm.pow 2
      |>.integrableOn_compact hK)
    (fun N k l hk hl ↦ by
      have h1 := chart_integral_sq_le hμ x₀ hK hKT hd (htest k l).1 (htest k l).2
      have h2 := hD.2.1 N k l hk hl
      have h3 : d * ∫ y in K, ‖(φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y - (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 ≤
          C * (1 / 4 : ℝ) ^ N := by
        exact le_trans h1 h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
      linarith)
  have hmemv : ∀ k, MemLp (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K) := fun k ↦
    memLp_two_of_continuousOn hK ((hgT k).continuousOn.mono hKT)
  -- gradients
  have hgrad := limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict K)
    (f := fun k ↦ gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) (a := 1 / (c * d))
    (fun k ↦ ((hgradT k).mono hKT).aestronglyMeasurable hKm) (by positivity)
    (fun k l ↦ (((hgradT k).sub (hgradT l)).mono hKT).norm.pow 2 |>.integrableOn_compact hK)
    (fun N k l hk hl ↦ by
      have h1 := chart_integral_grad_sq_le hμ x₀ hK hKT hd0.le hd hc (htest k l).1 (htest k l).2
      have h2 := hD.2.2.1 N k l hk hl
      have heq : ∫ y in K, c * ‖gradient ((φ k - φ l) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 =
          c * ∫ y in K, ‖gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y - gradient (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 := by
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
  have hmemg : ∀ k, MemLp (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) 2 (volume.restrict K) := fun k ↦
    memLp_two_of_continuousOn hK ((hgradT k).mono hKT)
  refine ⟨hmemv, ?_, hval.2, hmemg, ?_, hgrad.2, hgrad.1⟩
  · exact memLp_of_tendsto_eLpNorm hmemv
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmemv k).aestronglyMeasurable) hval.1) hval.2
  · exact memLp_of_tendsto_eLpNorm hmemg
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmemg k).aestronglyMeasurable) hgrad.1) hgrad.2

theorem real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫ = a * b := by
  rw [RCLike.inner_apply', conj_trivial]

theorem tsupport_subset_of_eq_zero {X F : Type*} [TopologicalSpace X] [Zero F] {θ : X → F}
    {K : Set X} (hK : IsClosed K) (h : ∀ y ∉ K, θ y = 0) : tsupport θ ⊆ K :=
  closure_minimal (fun y hy ↦ by_contra fun h' ↦ hy (h y h')) hK

/-- **Chart transfer**: in every chart, `(h + lim φ_k) ∘ φ⁻¹` is a weak solution of
`div (A ∇ũ) = 0` on `φ(U ∩ dom φ)`, with `A = √det g · g^{ij}`. -/
theorem IsDirichletSeq.isWeakSolutionOn (hμ : IsRiemannianVolume n M μ) {U : Set M}
    (hU : IsOpen U) {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) {C : ℝ}
    {φ : ℕ → M → ℝ} (hD : IsDirichletSeq (n := n) μ U h C φ) (hC : 0 ≤ C) (x₀ : M) :
    IsWeakSolutionOn (chartΩ (n := n) x₀ U) (chartA x₀) ((h + limFn φ) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)
      (fun y ↦ gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y + chartGradLim x₀ φ y) := by
  have hΩo : IsOpen (chartΩ (n := n) x₀ U) := isOpen_chartΩ x₀ hU
  have hΩT : chartΩ (n := n) x₀ U ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := inter_subset_left
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hhT : ContDiffOn ℝ ∞ (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := contDiffOn_comp_extChartAt_symm hh x₀
  have hghT : ContinuousOn (gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    continuousOn_gradient hTo (hhT.of_le (by simp))
  have hconv : ∀ K, IsCompact K → K ⊆ chartΩ (n := n) x₀ U → _ := fun K hK hKΩ ↦
    hD.chart_conv hμ hC x₀ hK (hKΩ.trans hΩT)
  have hu2 : MemLpLoc (chartΩ (n := n) x₀ U) 2 ((h + limFn φ) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) := fun K hKΩ hK ↦
    (memLp_two_of_continuousOn hK (hhT.continuousOn.mono (hKΩ.trans hΩT))).add
      (hconv K hK hKΩ).2.1
  have hG2 : MemLpLoc (chartΩ (n := n) x₀ U) 2
      (fun y ↦ gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y + chartGradLim x₀ φ y) := fun K hKΩ hK ↦
    (memLp_two_of_continuousOn hK (hghT.mono (hKΩ.trans hΩT))).add (hconv K hK hKΩ).2.2.2.2.1
  refine ⟨fun v ↦ ⟨(hu2.mono_exponent (by norm_num)).locallyIntegrableOn hΩo,
    ((hG2.inner_const v).mono_exponent (by norm_num)).locallyIntegrableOn hΩo,
    fun ψ hψ ↦ ?_⟩, hu2, hG2, fun ψ hψ ↦ ?_⟩
  · -- the weak derivative identity
    set K := tsupport ψ with hKdef
    have hK : IsCompact K := hψ.2.1
    have hKΩ : K ⊆ chartΩ (n := n) x₀ U := hψ.2.2
    have hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hKΩ.trans hΩT
    obtain ⟨hmv, hmw, htv, hmg, hmG, htg, -⟩ := hconv K hK hKΩ
    set θ₁ : (𝔼 n) → ℝ := fun y ↦ fderiv ℝ ψ y v with hθ₁
    set θ₂ : (𝔼 n) → (𝔼 n) := fun y ↦ ψ y • v with hθ₂
    have hθ₁c : Continuous θ₁ :=
      (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hθ₂c : Continuous θ₂ := hψ.1.continuous.smul continuous_const
    have hθ₁K : tsupport θ₁ ⊆ K := tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
      simp [hθ₁, (notMem_tsupport_iff_eventuallyEq.mp hy).fderiv_eq]
    have hθ₂K : tsupport θ₂ ⊆ K := tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
      simp [hθ₂, image_eq_zero_of_notMem_tsupport hy]
    have hmh : MemLp (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K) :=
      memLp_two_of_continuousOn hK (hhT.continuousOn.mono hKT)
    have hmgh : MemLp (gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) 2 (volume.restrict K) :=
      memLp_two_of_continuousOn hK (hghT.mono hKT)
    -- rewrite both sides as inner products against `θ₁`, `θ₂`
    have hL : ∀ u : (𝔼 n) → ℝ, ∫ y, u y * fderiv ℝ ψ y v = ∫ y, ⟪u y, θ₁ y⟫ := fun u ↦ by
      simp_rw [real_inner_eq_mul]
      rfl
    have hR : ∀ G : (𝔼 n) → (𝔼 n), ∫ y, ⟪G y, v⟫ * ψ y = ∫ y, ⟪G y, θ₂ y⟫ := fun G ↦ by
      simp_rw [hθ₂, inner_smul_right, mul_comm]
    -- classical integration by parts for smooth functions on the chart
    have hibp : ∀ f : (𝔼 n) → ℝ, ContDiffOn ℝ 1 f (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target →
        ∫ y, ⟪f y, θ₁ y⟫ = -∫ y, ⟪gradient f y, θ₂ y⟫ := by
      intro f hf
      rw [← hL, ← hR, integral_mul_fderiv_of_contDiffOn hTo hf (hψ.mono hΩT) v]
      simp_rw [inner_gradient_apply']
    have hk : ∀ k, ∫ y, ⟪(φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₁ y⟫ = -∫ y, ⟪gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₂ y⟫ :=
      fun k ↦ hibp _ ((contDiffOn_comp_extChartAt_symm (hD.1 k).1 x₀).of_le (by simp))
    have hlim1 := tendsto_integral_inner_of_tsupport hK hmv hmw hθ₁c hθ₁K htv
    have hlim2 := (tendsto_integral_inner_of_tsupport hK hmg hmG hθ₂c hθ₂K htg).neg
    simp_rw [← hk] at hlim2
    have hw := tendsto_nhds_unique hlim1 hlim2
    have hh' := hibp _ (hhT.of_le (by simp))
    rw [hL, hR]
    have e1 : ∫ y, ⟪((h + limFn φ) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₁ y⟫ =
        (∫ y, ⟪(h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₁ y⟫) +
          ∫ y, ⟪(limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₁ y⟫ := by
      rw [← integral_add (integrable_inner_of_tsupport hK hmh hθ₁c hθ₁K)
        (integrable_inner_of_tsupport hK hmw hθ₁c hθ₁K)]
      simp_rw [← inner_add_left]
      rfl
    have e2 : ∫ y, ⟪gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y + chartGradLim x₀ φ y, θ₂ y⟫ =
        (∫ y, ⟪gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₂ y⟫) +
          ∫ y, ⟪chartGradLim x₀ φ y, θ₂ y⟫ := by
      rw [← integral_add (integrable_inner_of_tsupport hK hmgh hθ₂c hθ₂K)
        (integrable_inner_of_tsupport hK hmG hθ₂c hθ₂K)]
      simp_rw [inner_add_left]
    rw [e1, e2, hh', hw]
    ring
  · -- the equation
    set K := tsupport ψ with hKdef
    have hK : IsCompact K := hψ.2.1
    have hKΩ : K ⊆ chartΩ (n := n) x₀ U := hψ.2.2
    have hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hKΩ.trans hΩT
    obtain ⟨-, -, -, hmg, hmG, htg, -⟩ := hconv K hK hKΩ
    set θ₃ : (𝔼 n) → (𝔼 n) := fun y ↦ chartA x₀ y (gradient ψ y) with hθ₃
    have hgψ0 : ∀ y ∉ K, gradient ψ y = 0 := fun y hy ↦ by
      rw [(notMem_tsupport_iff_eventuallyEq.mp hy).gradient_eq]; simp [gradient]
    have hθ₃c : Continuous θ₃ := by
      refine continuous_iff_continuousAt.mpr fun y ↦ ?_
      by_cases hy : y ∈ K
      · exact (((contDiffOn_chartA x₀).continuousOn.continuousAt
          (hTo.mem_nhds (hKT hy))).clm_apply
          ((continuousOn_gradient isOpen_univ (hψ.1.contDiffOn.of_le (by simp))).continuousAt
            univ_mem))
      · have hev : θ₃ =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with y' hy'
          simp [hθ₃, hgψ0 y' hy']
        exact continuousAt_const.congr hev.symm
    have hθ₃K : tsupport θ₃ ⊆ K := tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
      simp [hθ₃, hgψ0 y hy]
    have hsymm : ∀ (y : 𝔼 n) (a : 𝔼 n), ⟪chartA x₀ y a, gradient ψ y⟫ = ⟪a, θ₃ y⟫ := by
      intro y a
      by_cases hy : y ∈ K
      · exact inner_chartA_comm (hKT hy) a _
      · simp [hθ₃, hgψ0 y hy]
    have hmgh : MemLp (gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) 2 (volume.restrict K) :=
      memLp_two_of_continuousOn hK (hghT.mono hKT)
    have hP := isTestFnOn_pullFn x₀ hψ
    have hseq : ∀ k, dirE (n := n) μ h (pullFn x₀ ψ) + dirE (n := n) μ (φ k) (pullFn x₀ ψ) =
        (∫ y, ⟪gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₃ y⟫) +
          ∫ y, ⟪gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₃ y⟫ := by
      intro k
      rw [dirE_pullFn hμ x₀ hh hψ, dirE_pullFn hμ x₀ (hD.1 k).1 hψ]
      simp_rw [hsymm]
    have hlim := (tendsto_integral_inner_of_tsupport hK hmg hmG hθ₃c hθ₃K htg).const_add
      (∫ y, ⟪gradient (h ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₃ y⟫)
    simp_rw [← hseq] at hlim
    have h0 := tendsto_nhds_unique (hD.2.2.2 _ hP) hlim
    simp_rw [hsymm, inner_add_left]
    rw [integral_add (integrable_inner_of_tsupport hK hmgh hθ₃c hθ₃K)
      (integrable_inner_of_tsupport hK hmG hθ₃c hθ₃K)]
    exact h0.symm

/-- With a Poincaré inequality, the variational sequence of `exists_dirichlet_seq` is a
Dirichlet sequence. -/
theorem exists_isDirichletSeq (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {C : ℝ} (hP : DirichletPoincare (n := n) μ U C) (hC : 0 ≤ C)
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) :
    ∃ φ : ℕ → M → ℝ, IsDirichletSeq (n := n) μ U h C φ := by
  obtain ⟨φ, hφ, hE, hEL⟩ := exists_dirichlet_seq hμ hU hUc hh
  refine ⟨φ, hφ, fun N k l hk hl ↦ ?_, fun N k l hk hl ↦ ?_, hEL⟩
  · have h1 := hP _ ((hφ k).sub (hφ l))
    have h2 := hE N k l hk hl
    rw [dirE_self_eq] at h2
    calc ∫ x, (φ k x - φ l x) ^ 2 ∂μ = ∫ x, (φ k - φ l) x ^ 2 ∂μ := rfl
      _ ≤ C * ∫ x, ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2 ∂μ := h1
      _ ≤ C * (1 / 4 : ℝ) ^ N := mul_le_mul_of_nonneg_left h2 hC
  · have h2 := hE N k l hk hl
    rwa [dirE_self_eq] at h2

/-- **Interior regularity in charts.** In every preferred chart, the limit of a Dirichlet sequence
has a representative that is smooth on `φ(U ∩ dom φ)`. -/
theorem IsDirichletSeq.exists_smooth_chart (hμ : IsRiemannianVolume n M μ) {U : Set M}
    (hU : IsOpen U) {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) {C : ℝ}
    {φ : ℕ → M → ℝ} (hD : IsDirichletSeq (n := n) μ U h C φ) (hC : 0 ≤ C) (x₀ : M) :
    ∃ ũ : (𝔼 n) → ℝ, ContDiffOn ℝ ∞ ũ (chartΩ (n := n) x₀ U) ∧
      ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U → ũ y = ((h + limFn φ) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y :=
  exists_contDiffOn_ae_eq_of_isWeakSolutionOn (isOpen_chartΩ x₀ hU)
    ((contDiffOn_chartA x₀).mono inter_subset_left)
    (fun y hy ξ η ↦ inner_chartA_comm hy.1 ξ η)
    (fun K hKΩ hK ↦ exists_elliptic_chartA x₀ hK (hKΩ.trans inter_subset_left))
    (hD.isWeakSolutionOn hμ hU hh hC x₀)

end IntermediateCurvature.PDE
