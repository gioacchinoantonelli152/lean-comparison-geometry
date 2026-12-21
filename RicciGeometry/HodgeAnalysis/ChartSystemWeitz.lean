module

public import RicciGeometry.HodgeAnalysis.ChartSystemIntegral

/-!
# The Weitzenböck term in the chart weak system

`chartCoefr x₀ J K y = (R_p ε_K)(e_J)` at `Ψ y` (`ε_K` the coframe form `epsForm`), so that
`(R_p β)(e_J)(Ψ y) = ∑_K r_{JK}(y) b_K(y)` (`weitz_apply_frame`), and the integral identity
`integral_weitz_chartTestForm`:
`∫_M ⟨R_p β, φ_{ψ,J}⟩ = ∫ (∑_K r_{JK} b_K) ψ √det g`.

Smoothness of `r_{JK}` is *not* proved here (it needs smoothness of the curvature components in
the orthonormal coordinate frame).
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

section Algebra

variable (x₀ : M) {p : ℕ}

theorem weitz_sum_smul {z : M} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (α : ι → FormAt (𝔼 n) p z) :
    weitz p (∑ i ∈ s, c i • α i) = ∑ i ∈ s, c i • weitz p (α i) := by
  refine formToVec_injective ?_
  rw [formToVec_weitz, formToVec_sum, formToVec_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [formToVec_smul, map_smul, formToVec_smul, formToVec_weitz]

/-- **Reconstruction**: a covector is the sum of its frame components times the coframe forms. -/
theorem eq_sum_epsForm {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source)
    (α : FormAt (𝔼 n) p z) :
    α = ∑ K : Set.powersetCard (Fin n) p,
      α (fun l ↦ orthoFrame x₀ (emb K l) z) • epsForm x₀ K z := by
  have hd : formInner (α - ∑ K : Set.powersetCard (Fin n) p,
        α (fun l ↦ orthoFrame x₀ (emb K l) z) • epsForm x₀ K z)
      (α - ∑ K : Set.powersetCard (Fin n) p,
        α (fun l ↦ orthoFrame x₀ (emb K l) z) • epsForm x₀ K z) = 0 := by
    rw [formInner_eq_sum (chartOrthoBasis x₀ hz)]
    refine Finset.sum_eq_zero fun L _ ↦ ?_
    have : (α - ∑ K : Set.powersetCard (Fin n) p,
        α (fun l ↦ orthoFrame x₀ (emb K l) z) • epsForm x₀ K z)
        (fun i ↦ chartOrthoBasis x₀ hz (emb L i)) = 0 := by
      simp only [chartOrthoBasis_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        epsForm_frame x₀ _ _ hz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, sub_self]
    rw [this, zero_mul]
  exact (sub_eq_zero.mp (formInner_self_eq_zero.mp hd))

/-- The coefficients `r_{JK}(y) = (R_p ε_K)(e_J)(Ψ y)` of the Weitzenböck term. -/
def chartCoefr (J K : Set.powersetCard (Fin n) p) (y : 𝔼 n) : ℝ :=
  weitz p (epsForm x₀ K ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
    (fun l ↦ orthoFrame x₀ (emb J l) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))

/-- `(R_p β)(e_J)(Ψ y) = ∑_K r_{JK}(y) b_K(y)`. -/
theorem weitz_apply_frame (β : Form (𝔼 n) M p) (J : Set.powersetCard (Fin n) p) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    weitz p (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
        (fun l ↦ orthoFrame x₀ (emb J l) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) =
      ∑ K, chartCoefr x₀ J K y * chartComp x₀ K β y := by
  have hz := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  conv_lhs => rw [eq_sum_epsForm x₀ hz (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))]
  rw [weitz_sum_smul]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [mul_comm]
  rfl

end Algebra

section Continuity

variable {p : ℕ}

/-- `covPair_sub_rdiv` (F3) without the measure-theoretic instances. -/
theorem formInner_roughLap_eq (β φ : Form (𝔼 n) M p) (hβ : IsSmoothForm β)
    (hφ : IsSmoothForm φ) (x : M) :
    formInner (roughLap β x) (φ x) =
      covInner β φ x - IntermediateCurvature.rdiv (tenField φ (covTensor β)) x := by
  have h := rdiv_tenField hφ (isSmoothTensor_covTensor hβ) x
  have h2 : formInner (φ x) (nablaStar (covTensor β) x) = formInner (roughLap β x) (φ x) := by
    rw [formInner_comm, roughLap_eq_nablaStar]
  rw [covPair_covTensor_eq, h2] at h
  rw [covInner_comm]
  linarith

/-- `z ↦ ⟨R_p β, φ⟩` is continuous for smooth forms (used only for measurability). -/
theorem continuous_formInner_weitz (β φ : Form (𝔼 n) M p) (hβ : IsSmoothForm β)
    (hφ : IsSmoothForm φ) : Continuous fun z ↦ formInner (weitz p (β z)) (φ z) := by
  cases p with
  | zero =>
    have : (fun z ↦ formInner (weitz 0 (β z)) (φ z)) = fun _ ↦ 0 := by
      funext z
      show formInner (0 : FormAt (𝔼 n) 0 z) (φ z) = 0
      simp [formInner, formToVec_zero]
    rw [this]; exact continuous_const
  | succ p =>
    have hpt : ∀ x, formInner (weitz (p + 1) (β x)) (φ x) =
        (formInner (formD (codiff β) x) (φ x) + formInner (codiff (formD β) x) (φ x)) -
          (covInner β φ x - IntermediateCurvature.rdiv (tenField φ (covTensor β)) x) := by
      intro x
      have h := hodgeLap_eq_roughLap_add_weitz β hβ x
      have h2 : weitz (p + 1) (β x) = hodgeLap (p + 1) β x - roughLap β x := by
        rw [h]; abel
      rw [h2, formInner_sub_left, ← formInner_roughLap_eq β φ hβ hφ x,
        show hodgeLap (p + 1) β x = formD (codiff β) x + codiff (formD β) x from rfl,
        formInner_add_left]
    simp_rw [hpt]
    have hVc : CMDiff 1 (T% (tenField φ (covTensor β))) := fun z ↦
      contMDiffAt_tenField hφ (isSmoothTensor_covTensor hβ) z
    exact (((continuous_formInner (isSmoothForm_formD (isSmoothForm_codiff hβ)) hφ).add
      (continuous_formInner (isSmoothForm_codiff (isSmoothForm_formD hβ)) hφ))).sub
      ((continuous_covInner hβ hφ).sub (IntermediateCurvature.continuous_rdiv hVc))

end Continuity

section Integral

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (x₀ : M) {p : ℕ}

/-- **The chart weak equation for `∫ ⟨R_p β, φ⟩`.** -/
theorem integral_weitz_chartTestForm (hμ : IsRiemannianVolume n M μ)
    (J : Set.powersetCard (Fin n) p) (β : Form (𝔼 n) M p) (hβ : IsSmoothForm β)
    {ψ : (𝔼 n) → ℝ} (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ (univ : Set M)) ψ) :
    ∫ z, formInner (weitz p (β z)) (chartTestForm x₀ J ψ z) ∂μ =
      ∫ y, (∑ K, chartCoefr x₀ J K y * chartComp x₀ K β y) * ψ y * √(chartGram x₀ y).det := by
  have hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans inter_subset_left
  have hφs := isSmoothForm_chartTestForm x₀ J hψ.1 hψ.2.1 hψT
  have hm : Measurable fun z ↦ formInner (weitz p (β z)) (chartTestForm x₀ J ψ z) :=
    (continuous_formInner_weitz β _ hβ hφs).measurable
  rw [integral_eq_chart hμ x₀ hm fun z hz ↦ formInner_chartTestForm_eq_zero x₀ _ J hz]
  have hR : ∫ y, (∑ K, chartCoefr x₀ J K y * chartComp x₀ K β y) * ψ y * √(chartGram x₀ y).det =
      ∫ y in (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
        (∑ K, chartCoefr x₀ J K y * chartComp x₀ K β y) * ψ y * √(chartGram x₀ y).det :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hy' : y ∉ tsupport ψ := fun h ↦ hy (hψT h)
      simp [image_eq_zero_of_notMem_tsupport hy']).symm
  rw [hR]
  refine setIntegral_congr_fun (isOpen_extChartAt_target x₀).measurableSet fun y hy ↦ ?_
  have hz := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  show √(chartGram x₀ y).det *
    formInner (weitz p (β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)))
      (chartTestForm x₀ J ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) = _
  rw [formInner_eq_sum (chartOrthoBasis x₀ hz)]
  simp only [chartOrthoBasis_apply, chartTestForm_frame x₀ J _ ψ hz,
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy]
  rw [Finset.sum_eq_single J]
  · simp only [if_true, mul_one]
    rw [weitz_apply_frame x₀ β J hy]
    ring
  · intro K _ hK; simp [Ne.symm hK]
  · simp

end Integral

end RicciGeometry
