module

public import IntermediateCurvature.PDE.Poisson
public import IntermediateCurvature.PDE.Poisson2
public import IntermediateCurvature.PDE.Poincare4

/-!
# The Poisson Dirichlet problem `Δv = c`, `v - h ∈ H¹₀(U)`

Route:

1. `IsPoissonSeq.chart_weak`: in every chart, `w = lim φ_k` (Poisson sequence, `Poisson2`) is a
   weak solution of `div (A ∇w̃) = c √det g` with `A = √det g · g^{ij}`.
2. `IsPoissonSeq.exists_smooth_chart`: interior regularity (`exists_contDiffOn_ae_eq_of_poisson`).
3. `IsPoissonSeq.integral_mul_rlap_eq` + `rlap_eq_of_weak`: the glued representative satisfies
   `Δw = c` pointwise; `exists_poisson_interior`: a smooth solution of `Δw = c` on every open `U`
   with compact closure and a Poincaré inequality (no boundary condition).
4. **`exists_poisson_dirichlet`**: solve `Δw = c` on a larger domain `U' ⊇ closure U`, cut off to a
   global smooth `P` with `ΔP = c` on `U`, and add the harmonic solution of
   `exists_harmonic_dirichlet` with data `h - P`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-! ### Chart transfer -/

section Chart

variable {U : Set M} {c C : ℝ} {φ : ℕ → M → ℝ}

/-- `∫_M ψ ∘ φ dμ = ∫ √det g · ψ dy` for a test function `ψ` on the chart image of `U`. -/
theorem integral_pullFn (hμ : IsRiemannianVolume n M μ) (x₀ : M) {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ) :
    ∫ z, pullFn x₀ ψ z ∂μ = ∫ y, √(chartGram x₀ y).det * ψ y := by
  have hP := isTestFnOn_pullFn x₀ hψ
  have hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans inter_subset_left
  have h0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, pullFn x₀ ψ z = 0 := fun z hz ↦
    indicator_of_notMem hz _
  have hR : ∫ y, √(chartGram x₀ y).det * ψ y =
      ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, √(chartGram x₀ y).det * ψ y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hψT h)), mul_zero]).symm
  rw [integral_eq_chart hμ x₀ hP.1.continuous.measurable h0, hR]
  refine setIntegral_congr_fun (isOpen_extChartAt_target x₀).measurableSet fun y hy ↦ ?_
  rw [pullFn_comp_symm x₀ ψ hy]

/-- **Chart transfer**: `lim φ_k ∘ φ⁻¹` is a weak solution of `div (A ∇w̃) = c √det g`. -/
theorem IsPoissonSeq.chart_weak (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    (hD : IsPoissonSeq (n := n) μ U c C φ) (hC : 0 ≤ C) (x₀ : M) :
    HasWeakGradOn (chartΩ (n := n) x₀ U) (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)
        (chartGradLim x₀ φ) ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2 (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2 (chartGradLim x₀ φ) ∧
      ∀ ψ, IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ →
        ∫ y, ⟪chartA x₀ y (chartGradLim x₀ φ y), gradient ψ y⟫ =
          -∫ y, c * √(chartGram x₀ y).det * ψ y := by
  have hΩo : IsOpen (chartΩ (n := n) x₀ U) := isOpen_chartΩ x₀ hU
  have hΩT : chartΩ (n := n) x₀ U ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := inter_subset_left
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hconv : ∀ K, IsCompact K → K ⊆ chartΩ (n := n) x₀ U → _ := fun K hK hKΩ ↦
    hD.chart_conv hμ hC x₀ hK (hKΩ.trans hΩT)
  have hu2 : MemLpLoc (chartΩ (n := n) x₀ U) 2 (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) :=
    fun K hKΩ hK ↦ (hconv K hK hKΩ).2.1
  have hG2 : MemLpLoc (chartΩ (n := n) x₀ U) 2 (chartGradLim x₀ φ) := fun K hKΩ hK ↦
    (hconv K hK hKΩ).2.2.2.2.1
  refine ⟨fun v ↦ ⟨(hu2.mono_exponent (by norm_num)).locallyIntegrableOn hΩo,
    ((hG2.inner_const v).mono_exponent (by norm_num)).locallyIntegrableOn hΩo,
    fun ψ hψ ↦ ?_⟩, hu2, hG2, fun ψ hψ ↦ ?_⟩
  · -- the weak derivative identity
    set K := tsupport ψ with hKdef
    have hK : IsCompact K := hψ.2.1
    have hKΩ : K ⊆ chartΩ (n := n) x₀ U := hψ.2.2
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
    have hL : ∀ u : (𝔼 n) → ℝ, ∫ y, u y * fderiv ℝ ψ y v = ∫ y, ⟪u y, θ₁ y⟫ := fun u ↦ by
      simp_rw [real_inner_eq_mul]
      rfl
    have hR : ∀ G : (𝔼 n) → (𝔼 n), ∫ y, ⟪G y, v⟫ * ψ y = ∫ y, ⟪G y, θ₂ y⟫ := fun G ↦ by
      simp_rw [hθ₂, inner_smul_right, mul_comm]
    have hk : ∀ k, ∫ y, ⟪(φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₁ y⟫ =
        -∫ y, ⟪gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₂ y⟫ := fun k ↦ by
      rw [← hL, ← hR, integral_mul_fderiv_of_contDiffOn hTo
        ((contDiffOn_comp_extChartAt_symm (hD.1 k).1 x₀).of_le (by simp)) (hψ.mono hΩT) v]
      simp_rw [inner_gradient_apply']
    have hlim1 := tendsto_integral_inner_of_tsupport hK hmv hmw hθ₁c hθ₁K htv
    have hlim2 := (tendsto_integral_inner_of_tsupport hK hmg hmG hθ₂c hθ₂K htg).neg
    simp_rw [← hk] at hlim2
    rw [hL, hR]
    exact tendsto_nhds_unique hlim1 hlim2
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
    have hP := isTestFnOn_pullFn x₀ hψ
    have hseq : ∀ k, dirE (n := n) μ (φ k) (pullFn x₀ ψ) =
        ∫ y, ⟪gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₃ y⟫ := fun k ↦ by
      rw [dirE_pullFn hμ x₀ (hD.1 k).1 hψ]
      simp_rw [hsymm]
    have hlim := (tendsto_integral_inner_of_tsupport hK hmg hmG hθ₃c hθ₃K htg).const_add
      (c * ∫ z, pullFn x₀ ψ z ∂μ)
    simp_rw [← hseq] at hlim
    have h0 := tendsto_nhds_unique (hD.2.2.2 _ hP) hlim
    have e1 : ∫ y, c * √(chartGram x₀ y).det * ψ y = c * ∫ z, pullFn x₀ ψ z ∂μ := by
      rw [integral_pullFn hμ x₀ hψ, ← integral_const_mul]
      simp_rw [mul_assoc]
    simp_rw [hsymm]
    rw [e1]
    linarith

/-- **Interior regularity in charts** for the limit of a Poisson sequence. -/
theorem IsPoissonSeq.exists_smooth_chart (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    (hD : IsPoissonSeq (n := n) μ U c C φ) (hC : 0 ≤ C) (x₀ : M) :
    ∃ ũ : (𝔼 n) → ℝ, ContDiffOn ℝ ∞ ũ (chartΩ (n := n) x₀ U) ∧
      ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U → ũ y = (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y := by
  obtain ⟨hG, hu, hG2, heq⟩ := hD.chart_weak hμ hU hC x₀
  exact exists_contDiffOn_ae_eq_of_poisson (isOpen_chartΩ x₀ hU)
    ((contDiffOn_chartA x₀).mono inter_subset_left)
    (fun K hKΩ hK ↦ exists_elliptic_chartA x₀ hK (hKΩ.trans inter_subset_left))
    (f := fun y ↦ c * √(chartGram x₀ y).det)
    ((contDiffOn_const.mul (contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀)).mono
      inter_subset_left) hG hu hG2 heq

end Chart

end IntermediateCurvature.PDE
