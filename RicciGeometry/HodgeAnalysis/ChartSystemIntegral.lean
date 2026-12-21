module

public import RicciGeometry.HodgeAnalysis.ChartSystemWeak

/-!
# Integral identities of the chart weak system

For a smooth `p`-form `β`, an increasing multi-index `J` and `ψ` a test function in the chart target
of `x₀` (`IsTestFunctionOn (chartΩ x₀ univ) ψ`), with `φ = chartTestForm x₀ J ψ`:

* `integral_covInner_chartTestForm`:
  `∫_M ⟨∇β, ∇φ⟩ = ∫ [⟨A ∇b_J, ∇ψ⟩ + ∑_K ⟨B_{JK}, ∇ψ⟩ b_K + ∑_K (⟨C_{JK}, ∇b_K⟩ + c_{JK} b_K) ψ]`;
* `integral_formInner_chartTestForm`: `∫_M ⟨ξ, φ⟩ = ∫ ξ_J ψ √det g`;
* `integral_weitz_chartTestForm`: `∫_M ⟨R_p β, φ⟩ = ∫ (∑_K r_{JK} b_K) ψ √det g`,
  `r_{JK}(y) = (R_p ε_K)(e_J)(Ψ y)` (`chartCoefr`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

open IntermediateCurvature IntermediateCurvature.PDE

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

section Vanishing

variable (x₀ : M) {p : ℕ}

theorem chartTestForm_eventually_zero (J : Set.powersetCard (Fin n) p) {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ (univ : Set M)) ψ) {z : M}
    (hz : z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) :
    ∀ᶠ z' in 𝓝 z, chartTestForm x₀ J ψ z' = (0 : Form (𝔼 n) M p) z' := by
  have hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans inter_subset_left
  have hC : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' tsupport ψ) :=
    hψ.2.1.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hψT)
  have hzC : z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' tsupport ψ := by
    rintro ⟨s, hs, rfl⟩
    exact hz ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target (hψT hs))
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hzC] with z' hz'
  exact chartTestForm_eq_zero x₀ J (fun y hy ↦ image_eq_zero_of_notMem_tsupport hy) hz'

theorem covInner_chartTestForm_eq_zero (β : Form (𝔼 n) M p) (J : Set.powersetCard (Fin n) p)
    {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ (univ : Set M)) ψ) {z : M}
    (hz : z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) :
    covInner β (chartTestForm x₀ J ψ) z = 0 := by
  have h0 : ∀ v, formCov (chartTestForm x₀ J ψ) z v = 0 := fun v ↦
    (formCov_congr z (chartTestForm_eventually_zero x₀ J hψ hz) v).trans (formCov_zero_form z v)
  unfold covInner
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [h0]
  simp [formInner, formToVec_zero]

theorem formInner_chartTestForm_eq_zero {z₀ : M} (α : FormAt (𝔼 n) p z₀)
    (J : Set.powersetCard (Fin n) p) {ψ : (𝔼 n) → ℝ} (hz : z₀ ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) :
    formInner α (chartTestForm x₀ J ψ z₀) = 0 := by
  unfold chartTestForm
  rw [if_neg hz]
  simp [formInner, formToVec_zero]

end Vanishing

section Integrals

variable (x₀ : M) {p : ℕ}

/-- **The chart weak equation for `∫ ⟨∇β, ∇φ⟩`.** -/
theorem integral_covInner_chartTestForm (hμ : IsRiemannianVolume n M μ)
    (J : Set.powersetCard (Fin n) p) (β : Form (𝔼 n) M p) (hβ : IsSmoothForm β)
    {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ (univ : Set M)) ψ) :
    ∫ z, covInner β (chartTestForm x₀ J ψ) z ∂μ =
      ∫ y, (⟪chartA x₀ y (gradient (chartComp x₀ J β) y), gradient ψ y⟫ +
        ∑ K, ⟪chartCoefB x₀ J K y, gradient ψ y⟫ * chartComp x₀ K β y +
        ∑ K, (⟪chartCoefC x₀ J K y, gradient (chartComp x₀ K β) y⟫ +
          chartCoefc x₀ J K y * chartComp x₀ K β y) * ψ y) := by
  have hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans inter_subset_left
  have hφs := isSmoothForm_chartTestForm x₀ J hψ.1 hψ.2.1 hψT
  have hm : Measurable (covInner β (chartTestForm x₀ J ψ)) :=
    (continuous_covInner hβ hφs).measurable
  rw [integral_eq_chart hμ x₀ hm fun z hz ↦ covInner_chartTestForm_eq_zero x₀ β J hψ hz]
  have hR : ∫ y, (⟪chartA x₀ y (gradient (chartComp x₀ J β) y), gradient ψ y⟫ +
        ∑ K, ⟪chartCoefB x₀ J K y, gradient ψ y⟫ * chartComp x₀ K β y +
        ∑ K, (⟪chartCoefC x₀ J K y, gradient (chartComp x₀ K β) y⟫ +
          chartCoefc x₀ J K y * chartComp x₀ K β y) * ψ y) =
      ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, (⟪chartA x₀ y (gradient (chartComp x₀ J β) y),
        gradient ψ y⟫ + ∑ K, ⟪chartCoefB x₀ J K y, gradient ψ y⟫ * chartComp x₀ K β y +
        ∑ K, (⟪chartCoefC x₀ J K y, gradient (chartComp x₀ K β) y⟫ +
          chartCoefc x₀ J K y * chartComp x₀ K β y) * ψ y) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hy' : y ∉ tsupport ψ := fun h ↦ hy (hψT h)
      simp [gradient_support_zero hy', image_eq_zero_of_notMem_tsupport hy']).symm
  rw [hR]
  refine setIntegral_congr_fun (isOpen_extChartAt_target x₀).measurableSet fun y hy ↦ ?_
  exact pointwise_covInner_chart x₀ β hβ J hψ hy

/-- **The chart weak right-hand side**: `∫_M ⟨ξ, φ_{ψ,J}⟩ = ∫ ξ_J ψ √det g`. -/
theorem integral_formInner_chartTestForm (hμ : IsRiemannianVolume n M μ)
    (J : Set.powersetCard (Fin n) p) (ξ : Form (𝔼 n) M p) (hξ : IsSmoothForm ξ)
    {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ (univ : Set M)) ψ) :
    ∫ z, formInner (ξ z) (chartTestForm x₀ J ψ z) ∂μ =
      ∫ y, chartComp x₀ J ξ y * ψ y * √(chartGram x₀ y).det := by
  have hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans inter_subset_left
  have hφs := isSmoothForm_chartTestForm x₀ J hψ.1 hψ.2.1 hψT
  have hm : Measurable fun z ↦ formInner (ξ z) (chartTestForm x₀ J ψ z) :=
    (continuous_formInner hξ hφs).measurable
  rw [integral_eq_chart hμ x₀ hm fun z hz ↦ formInner_chartTestForm_eq_zero x₀ (ξ z) J hz]
  have hR : ∫ y, chartComp x₀ J ξ y * ψ y * √(chartGram x₀ y).det =
      ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target, chartComp x₀ J ξ y * ψ y * √(chartGram x₀ y).det :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hy' : y ∉ tsupport ψ := fun h ↦ hy (hψT h)
      simp [image_eq_zero_of_notMem_tsupport hy']).symm
  rw [hR]
  refine setIntegral_congr_fun (isOpen_extChartAt_target x₀).measurableSet fun y hy ↦ ?_
  have hz := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  show √(chartGram x₀ y).det *
    formInner (ξ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (chartTestForm x₀ J ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) = _
  rw [formInner_eq_sum (chartOrthoBasis x₀ hz)]
  simp only [chartOrthoBasis_apply, chartTestForm_frame x₀ J _ ψ hz,
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy]
  rw [Finset.sum_eq_single J]
  · simp only [if_true, mul_one]
    show _ = chartComp x₀ J ξ y * ψ y * _
    unfold chartComp
    ring
  · intro K _ hK; simp [Ne.symm hK]
  · simp

end Integrals

end RicciGeometry
