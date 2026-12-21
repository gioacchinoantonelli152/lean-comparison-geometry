module

public import RicciGeometry.HeatMinimal.ChartWeakAux2

/-!
# Chart weak form on `H¹₀(U)`

For an open `U ⊆ M` and `w ∈ H¹₀(U)` (the completion of the test functions on `U`), a chart `x₀`,
`Ψ = (extChartAt x₀).symm` and `Ω = chartΩ x₀ U`:

* `hmChart_weak`: any representative `u` of `ι w` has `u ∘ Ψ ∈ L²_loc(Ω)` with weak gradient
  `Gc ∈ L²_loc(Ω)`, and for every chart test function `ψ` on `Ω`
  `∫ ⟪A Gc, ∇ψ⟫ + ∫ √det g · u∘Ψ · ψ = ⟪w, pullTest ψ⟫_{H¹₀}` (`A = chartA x₀ = √det g · g^{-1}`).
  The gradient `Gc = hmChartGrad x₀ w` is the `L²_loc` limit of the chart gradients of a fast
  approximating sequence of test functions (obtained from the chart comparison lemmas of IC);
* `hmChart_bound`: for a compact `K ⊆ chartΩ x₀ U`, `∫_K |Gc|² + ∫_K (u∘Ψ)² ≤ C ‖w‖²` with `C`
  depending only on the chart and `K`, not on `U` and `w`;
* `hmChart_res`: for `u = hmRes f = ι ι† f`, the weak chart equation `Δu = u − f` in the shape of
  `IsWeakTuple`: `∫ ⟪A Gc, ∇ψ⟫ = -∫ √det g · (u − F)∘Ψ · ψ` (for `F` a representative of `f`
  with `F ∘ Ψ ∈ L²_loc(Ω)`).

Sign: `Δ` is the (negative semidefinite) Laplace–Beltrami operator; the weak form of `Δu = h` is
`∫ ⟪A ∇u, ∇ψ⟫ = -∫ √det g · h ψ`.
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

/-- **Chart weak form, explicit gradient.** -/
theorem hmChartGrad_spec (hU : IsOpen U) (x₀ : M) (w : HmH10 hμ U) {u : M → ℝ}
    (hu : u =ᵐ[μ.restrict U] ⇑(hmIota hμ hU w)) :
    HasWeakGradOn (chartΩ (n := n) x₀ U) (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)
        (hmChartGrad x₀ w) ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2 (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2 (hmChartGrad x₀ w) ∧
      ∀ (ψ : (𝔼 n) → ℝ) (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ),
        (∫ y, ⟪chartA x₀ y (hmChartGrad x₀ w y), gradient ψ y⟫) +
            ∫ y, √(chartGram x₀ y).det * u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y =
          ⟪w, ((hmPullTest hμ x₀ hψ : HmTest hμ U) : HmH10 hμ U)⟫ := by
  set φ : ℕ → M → ℝ := fun k ↦ (hmSeq w k : M → ℝ) with hφ
  have hD : HmFastSeq (n := n) μ U φ := hmSeq_fast w
  have hΩo : IsOpen (chartΩ (n := n) x₀ U) := isOpen_chartΩ x₀ hU
  have hΩT : chartΩ (n := n) x₀ U ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := inter_subset_left
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hconv : ∀ K, IsCompact K → K ⊆ chartΩ (n := n) x₀ U → _ := fun K hK hKΩ ↦
    hmChart_conv hμ hD x₀ hK (hKΩ.trans hΩT)
  have hUΩ : ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U →
      (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y = (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y := by
    filter_upwards [hm_ae_chart hμ hU x₀ (hu.trans (hmSeq_ae hU w).symm)] with y hy hyΩ using hy hyΩ
  have hu2 : MemLpLoc (chartΩ (n := n) x₀ U) 2 (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) :=
    fun K hKΩ hK ↦ (hconv K hK hKΩ).2.1
  have hG2 : MemLpLoc (chartΩ (n := n) x₀ U) 2 (hmChartGrad x₀ w) := fun K hKΩ hK ↦
    (hconv K hK hKΩ).2.2.2.2.1
  have hweak : HasWeakGradOn (chartΩ (n := n) x₀ U) (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)
      (hmChartGrad x₀ w) := by
    refine fun v ↦ ⟨(hu2.mono_exponent (by norm_num)).locallyIntegrableOn hΩo,
      ((hG2.inner_const v).mono_exponent (by norm_num)).locallyIntegrableOn hΩo, fun ψ hψ ↦ ?_⟩
    set K := tsupport ψ with hKdef
    have hK : IsCompact K := hψ.2.1
    have hKΩ : K ⊆ chartΩ (n := n) x₀ U := hψ.2.2
    obtain ⟨hmv, hmw, htv, hmg, hmG, htg⟩ := hconv K hK hKΩ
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
  refine ⟨fun v ↦ (hweak v).congr_ae hΩo hUΩ (Eventually.of_forall fun _ _ ↦ rfl),
    hm_memLpLoc_congr hu2 hUΩ, hG2, fun ψ hψ ↦ ?_⟩
  -- the equation
  set K := tsupport ψ with hKdef
  have hK : IsCompact K := hψ.2.1
  have hKΩ : K ⊆ chartΩ (n := n) x₀ U := hψ.2.2
  have hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hKΩ.trans hΩT
  obtain ⟨-, -, -, hmg, hmG, htg⟩ := hconv K hK hKΩ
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
  set P : HmTest hμ U := hmPullTest hμ x₀ hψ with hP
  have hseq : ∀ k, dirE (n := n) μ (hmSeq w k : M → ℝ) (pullFn x₀ ψ) =
      ∫ y, ⟪gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y, θ₃ y⟫ := fun k ↦ by
    rw [dirE_pullFn hμ x₀ (hmFn_contMDiff (hmSeq w k)) hψ]
    simp_rw [hsymm]
    rfl
  have hlim := tendsto_integral_inner_of_tsupport hK hmg hmG hθ₃c hθ₃K htg
  simp_rw [← hseq] at hlim
  have hΛ : Tendsto (fun k ↦ ⟪(hmSeq w k : HmH10 hμ U), (P : HmH10 hμ U)⟫ -
      ⟪hmIota hμ hU (hmSeq w k : HmH10 hμ U), hmIota hμ hU (P : HmH10 hμ U)⟫) atTop
      (𝓝 (⟪w, (P : HmH10 hμ U)⟫ - ⟪hmIota hμ hU w, hmIota hμ hU (P : HmH10 hμ U)⟫)) := by
    have h1 := hmSeq_tendsto w
    have h2 : Tendsto (fun k ↦ hmIota hμ hU (hmSeq w k : HmH10 hμ U)) atTop
        (𝓝 (hmIota hμ hU w)) := ((hmIota hμ hU).continuous.tendsto w).comp h1
    exact (h1.inner tendsto_const_nhds).sub (h2.inner tendsto_const_nhds)
  have hΛ' : ∀ k, ⟪(hmSeq w k : HmH10 hμ U), (P : HmH10 hμ U)⟫ -
      ⟪hmIota hμ hU (hmSeq w k : HmH10 hμ U), hmIota hμ hU (P : HmH10 hμ U)⟫ =
      dirE (n := n) μ (hmSeq w k : M → ℝ) (pullFn x₀ ψ) := fun k ↦ hm_inner_coe_sub hU _ _
  simp_rw [hΛ'] at hΛ
  have h0 := tendsto_nhds_unique hlim hΛ
  have h3 : ⟪hmIota hμ hU w, hmIota hμ hU (P : HmH10 hμ U)⟫ =
      ∫ y, √(chartGram x₀ y).det * u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y := by
    rw [hmIota_apply_coe]
    exact hm_inner_L2_pull hμ hU x₀ _ hu hψ
  rw [h3] at h0
  have h4 : (∫ y, ⟪chartA x₀ y (hmChartGrad x₀ w y), gradient ψ y⟫) =
      ∫ y, ⟪chartGradLim x₀ φ y, θ₃ y⟫ := by
    show (∫ y, ⟪chartA x₀ y (chartGradLim x₀ φ y), gradient ψ y⟫) = _
    simp_rw [hsymm]
  rw [h4]
  linarith

/-- **Chart weak form on `H¹₀(U)`.** -/
theorem hmChart_weak (hU : IsOpen U) (x₀ : M) (w : HmH10 hμ U) :
    ∃ Gc : (𝔼 n) → (𝔼 n), ∀ u : M → ℝ, u =ᵐ[μ.restrict U] ⇑(hmIota hμ hU w) →
      HasWeakGradOn (chartΩ (n := n) x₀ U) (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) Gc ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2 Gc ∧
      ∀ (ψ : (𝔼 n) → ℝ) (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ),
        (∫ y, ⟪chartA x₀ y (Gc y), gradient ψ y⟫) +
            ∫ y, √(chartGram x₀ y).det * u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y =
          ⟪w, ((hmPullTest hμ x₀ hψ : HmTest hμ U) : HmH10 hμ U)⟫ :=
  ⟨hmChartGrad x₀ w, fun _ hu ↦
    ⟨(hmChartGrad_spec hU x₀ w hu).1, (hmChartGrad_spec hU x₀ w hu).2.2.1,
      (hmChartGrad_spec hU x₀ w hu).2.2.2⟩⟩

/-- **U-independent local bound.** For a compact `K ⊆ chartΩ x₀ U` inside the chart target,
`∫_K |Gc|² ≤ C ‖w‖²` and `∫_K (u∘Ψ)² ≤ C ‖w‖²`, with `C` depending only on the chart and `K`. -/
theorem hmChart_bound (hμ : IsRiemannianVolume n M μ) (x₀ : M) {K : Set (𝔼 n)}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set M) (hU : IsOpen U), K ⊆ chartΩ (n := n) x₀ U →
      ∀ (w : HmH10 hμ U) (u : M → ℝ), u =ᵐ[μ.restrict U] ⇑(hmIota hμ hU w) →
        ∫ y in K, ‖hmChartGrad x₀ w y‖ ^ 2 ≤ C * ‖w‖ ^ 2 ∧
        ∫ y in K, (u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) ^ 2 ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨D, hD0, hD⟩ := hmChart_exists_const hμ x₀ hK hKT
  refine ⟨D, hD0, fun U hU hKΩ w u hu ↦ ?_⟩
  set φ : ℕ → M → ℝ := fun k ↦ (hmSeq w k : M → ℝ) with hφ
  have hfast : HmFastSeq (n := n) μ U φ := hmSeq_fast w
  obtain ⟨hmv, hmw, htv, hmg, hmG, htg⟩ := hmChart_conv hμ hfast x₀ hK hKT
  have hnorm : Tendsto (fun k ↦ D * ‖hmSeq w k‖ ^ 2) atTop (𝓝 (D * ‖w‖ ^ 2)) := by
    have h1 : Tendsto (fun k ↦ ‖(hmSeq w k : HmH10 hμ U)‖) atTop (𝓝 ‖w‖) :=
      (continuous_norm.tendsto w).comp (hmSeq_tendsto w)
    simp_rw [UniformSpace.Completion.norm_coe] at h1
    exact (h1.pow 2).const_mul D
  refine ⟨hm_integral_sq_le_of_tendsto (ν := volume.restrict K) hmg hmG htg
    (fun k ↦ (hD U (hmSeq w k)).2) hnorm, ?_⟩
  have h1 := hm_integral_sq_le_of_tendsto (ν := volume.restrict K) hmv hmw htv
    (fun k ↦ (hD U (hmSeq w k)).1) hnorm
  have hUΩ : ∀ᵐ y, y ∈ chartΩ (n := n) x₀ U →
      (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y = (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y := by
    filter_upwards [hm_ae_chart hμ hU x₀ (hu.trans (hmSeq_ae hU w).symm)] with y hy hyΩ using hy hyΩ
  have hae : ∀ᵐ y ∂(volume.restrict K), (u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) ^ 2 =
      ‖(limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 := by
    refine (ae_restrict_iff' hK.measurableSet).2 ?_
    filter_upwards [hUΩ] with y hy hyK
    have h2 := hy (hKΩ hyK)
    simp only [Function.comp] at h2 ⊢
    rw [h2, Real.norm_eq_abs, sq_abs]
  exact (integral_congr_ae hae).trans_le h1

/-- **The resolvent in charts.** For `u = hmRes f = ι ι† f`, `Δu = u − f` weakly in
every chart, in the shape of `IsWeakTuple` (`A = chartA x₀`, `a = √det g`): the weak gradient `Gc`
satisfies `∫ ⟪A Gc, ∇ψ⟫ = -∫ √det g · (u − F)∘Ψ · ψ`.  Here `F` is a representative of `f` with
`F ∘ Ψ ∈ L²_loc(Ω)` (automatic when `f` is the image of an element of `H¹₀(U)`, by `hmChart_weak`). -/
theorem hmChart_res (hU : IsOpen U) (x₀ : M) (f : HmL2 μ U) {u F : M → ℝ}
    (hu : u =ᵐ[μ.restrict U] ⇑(hmRes hμ hU f)) (hF : F =ᵐ[μ.restrict U] ⇑f)
    (hFloc : MemLpLoc (chartΩ (n := n) x₀ U) 2 (F ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) :
    ∃ Gc : (𝔼 n) → (𝔼 n),
      HasWeakGradOn (chartΩ (n := n) x₀ U) (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) Gc ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2 (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2 Gc ∧
      ∀ ψ : (𝔼 n) → ℝ, IsTestFunctionOn (chartΩ (n := n) x₀ U) ψ →
        ∫ y, ⟪chartA x₀ y (Gc y), gradient ψ y⟫ =
          -∫ y, √(chartGram x₀ y).det * (u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) -
            F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) * ψ y := by
  set w : HmH10 hμ U := (hmIota hμ hU).adjoint f with hw
  have hres : hmRes hμ hU f = hmIota hμ hU w := rfl
  rw [hres] at hu
  obtain ⟨h1, h2, h3, h4⟩ := hmChartGrad_spec hU x₀ w hu
  refine ⟨hmChartGrad x₀ w, h1, h2, h3, fun ψ hψ ↦ ?_⟩
  have hΩT : chartΩ (n := n) x₀ U ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := inter_subset_left
  have e := h4 ψ hψ
  have e2 : ⟪w, ((hmPullTest hμ x₀ hψ : HmTest hμ U) : HmH10 hμ U)⟫ =
      ∫ y, √(chartGram x₀ y).det * F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y := by
    rw [hw, ContinuousLinearMap.adjoint_inner_left, hmIota_apply_coe]
    exact hm_inner_L2_pull hμ hU x₀ f hF hψ
  have i1 : Integrable (fun y ↦ √(chartGram x₀ y).det *
      u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y) := hm_integrable_chart x₀ hΩT h2 hψ
  have i2 : Integrable (fun y ↦ √(chartGram x₀ y).det *
      F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y) := hm_integrable_chart x₀ hΩT hFloc hψ
  have e3 : (fun y ↦ √(chartGram x₀ y).det * (u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) -
      F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) * ψ y) =
      fun y ↦ √(chartGram x₀ y).det * u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y -
        √(chartGram x₀ y).det * F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * ψ y :=
    funext fun y ↦ by ring
  rw [e3, integral_sub i1 i2]
  linarith

end RicciGeometry
