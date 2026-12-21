module

public import RicciGeometry.BV.DualityChartGrad

/-!
# The chart step of the duality formula

Let `P` be compact inside the domain of the
preferred chart `φ = extChartAt x₀`, `ζ` a cutoff (`exists_chartCutoff`) with `ζ = 1` on
`cthickening r (φ P)`, `X^{(j)} = chartMollField x₀ ζ j X`. The pieces of the chart step, all
uniform in the smooth field `X` with `|X| ≤ 1`:

* `isTestFieldOn_chartMollField`: `X^{(j)}` is a test field on `Ω`;
* `integral_chartLift_mollify_mul_rdiv`: `∫ h_j div X = ∫ h div X^{(j)}`;
* `norm_chartMollField_le`: `|X^{(j)}| ≤ 1 + η` for `j ≥ j₀(η)`;
* `exists_gradient_error`: `|∫ f ⟪∇ψ, X^{(j)}⟫ - ∫ f ⟪∇ψ, X⟫| ≤ e_j → 0`;
* `chartLift_mollify_spec`, `tendsto_lintegral_chartLift_mollify_sub`: `h_j` is smooth, supported
  in `φ⁻¹(cthickening (1/(j+1)) φ(P))` and `∫ |h_j - h| dμ → 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

section Convergence

variable {x₀ : M} {P : Set M}

/-- `h_j = chartLift x₀ (ρ_j ⋆ h̃)` is smooth, supported in `φ⁻¹(cthickening (1/(j+1)) φ(P))`, for
`j` large. -/
theorem chartLift_mollify_spec (hμ : IsRiemannianVolume n M μ) (hP : IsCompact P)
    (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) {h : M → ℝ} (hh : Integrable h μ)
    (hhP : ∀ z ∉ P, h z = 0) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → CMDiff ∞ (chartLift x₀ (mollify j (chartPush (n := n) x₀ h))) ∧
      tsupport (chartLift x₀ (mollify j (chartPush (n := n) x₀ h))) ⊆
        (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ''
          cthickening (1 / ((j : ℝ) + 1)) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P) := by
  have hh' := integrable_chartPush hμ hP hPs hh hhP
  have hC := isCompact_chartImage hP hPs
  have hCT := chartImage_subset_target hPs
  obtain ⟨δ, hδ, hsub⟩ := hC.exists_cthickening_subset_open (isOpen_extChartAt_target x₀) hCT
  obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨j₀, fun j hj ↦ ?_⟩
  have hjδ : 1 / ((j : ℝ) + 1) < δ := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (by have := (Nat.cast_le (α := ℝ)).2 hj; linarith)) hj₀
  exact chartLift_contMDiff_of_compact x₀ (contDiff_mollify hh'.locallyIntegrable j) hC.cthickening
    ((cthickening_mono hjδ.le _).trans hsub)
    (fun a ha ↦ mollify_eq_zero (fun y hy ↦ chartPush_eq_zero hhP hy) j ha)

/-- **`L¹` convergence of the lifted mollifications**: `∫_M |h_j - h| dμ → 0`. -/
theorem tendsto_lintegral_chartLift_mollify_sub (hμ : IsRiemannianVolume n M μ) (hP : IsCompact P)
    (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) {h : M → ℝ} (hh : Integrable h μ)
    (hhP : ∀ z ∉ P, h z = 0) :
    Tendsto (fun j : ℕ ↦ ∫⁻ z, ‖chartLift x₀ (mollify j (chartPush (n := n) x₀ h)) z - h z‖ₑ ∂μ) atTop
      (𝓝 0) := by
  have hh' := integrable_chartPush hμ hP hPs hh hhP
  have hh0 : ∀ y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P, chartPush x₀ h y = 0 := fun y hy ↦
    chartPush_eq_zero hhP hy
  have hC := isCompact_chartImage hP hPs
  have hCT := chartImage_subset_target hPs
  obtain ⟨δ, hδ, hsub⟩ := hC.exists_cthickening_subset_open (isOpen_extChartAt_target x₀) hCT
  obtain ⟨D, hD0, hD⟩ := exists_lintegral_chart_le hμ x₀ hC.cthickening hsub
  obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt hδ
  have hub : Tendsto (fun j : ℕ ↦ ENNReal.ofReal D *
      ∫⁻ y, ‖mollify j (chartPush (n := n) x₀ h) y - chartPush (n := n) x₀ h y‖ₑ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (MollifyL1.tendsto_lintegral_enorm_mollify_sub hh')
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun _ ↦ zero_le) (eventually_atTop.2 ⟨j₀, fun j hj ↦ ?_⟩)
  have hjδ : 1 / ((j : ℝ) + 1) < δ := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (by have := (Nat.cast_le (α := ℝ)).2 hj; linarith)) hj₀
  have hGc : ContDiff ℝ ∞ (mollify j (chartPush x₀ h)) := contDiff_mollify hh'.locallyIntegrable j
  obtain ⟨hlc, -⟩ := chartLift_contMDiff_of_compact x₀ hGc hC.cthickening
    ((cthickening_mono hjδ.le _).trans hsub) fun a ha ↦ mollify_eq_zero hh0 j ha
  refine hD (H := fun z ↦ ‖chartLift x₀ (mollify j (chartPush x₀ h)) z - h z‖ₑ)
    (F := fun y ↦ ‖mollify j (chartPush x₀ h) y - chartPush x₀ h y‖ₑ)
    ((hlc.continuous.aestronglyMeasurable.sub hh.aestronglyMeasurable).enorm) ?_ ?_
  · intro z hz
    by_cases hzs : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source
    · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
          (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y = z :=
        ⟨_, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hzs,
          (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hzs⟩
      have hyC : y ∉ cthickening δ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P) := fun hm ↦ hz ⟨y, hm, rfl⟩
      have h1 : mollify j (chartPush x₀ h) y = 0 :=
        mollify_eq_zero hh0 j fun hm ↦ hyC (cthickening_mono hjδ.le _ hm)
      have h2 : chartPush x₀ h y = 0 := hh0 y fun hm ↦ hyC (self_subset_cthickening _ hm)
      rw [chartLift_symm _ hy, h1, ← chartPush_of_mem h hy, h2]
      simp
    · have : h z = 0 := hhP z fun hzP ↦ hzs (by rw [extChartAt_source]; exact hPs hzP)
      rw [chartLift_of_notMem_source _ hzs, this]
      simp
  · intro y hy
    have hyT := hsub hy
    show ‖chartLift x₀ (mollify j (chartPush x₀ h)) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) -
      h ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)‖ₑ ≤ _
    rw [chartLift_symm _ hyT, ← chartPush_of_mem h hyT]

end Convergence

section Gradient

variable {x₀ : M} {P Ω : Set M} {ζ : (𝔼 n) → ℝ} {r : ℝ}

/-- A bound for `|ζ √det g X̂_i|`, uniform in smooth fields with `|X| ≤ 1`. -/
theorem exists_abs_chartVecComp_le (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (hζ01 : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z, CMDiff ∞ (T% X) →
      (∀ z, ‖X z‖ ≤ 1) → ∀ (i : Fin n) (y : 𝔼 n), |chartVecComp x₀ ζ X i y| ≤ B := by
  have hK : IsCompact (tsupport ζ) := hζ.2.1
  have hKT : tsupport ζ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hζ.2.2.trans inter_subset_left
  obtain ⟨c, hc, hell⟩ := exists_elliptic_of_continuousOn hK (B := chartMetricOp x₀)
    ((contDiffOn_chartMetricOp x₀).continuousOn.mono hKT)
    (fun y hy ξ hξ ↦ by
      rw [inner_chartMetricOp]; exact chartMetric_self_pos (E := 𝔼 n) (hKT hy) hξ)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).continuousOn.mono hKT)
  refine ⟨|D| * (1 + c⁻¹), by positivity, fun X hX hX1 i y ↦ ?_⟩
  by_cases hy : y ∈ tsupport ζ
  swap
  · rw [chartVecComp_of_notMem_tsupport hy, abs_zero]; positivity
  have hyT := hKT hy
  have hz' : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hyT
  have h2 : chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (coordVF x₀ X y) =
      X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
    have := chartFrame_coordVF (x₀ := x₀) X hz'
    rwa [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hyT] at this
  have h3 := hell y hy (coordVF x₀ X y)
  rw [← norm_chartVec_sq, h2] at h3
  have h4 : ‖X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)‖ ^ 2 ≤ 1 := by
    have := norm_nonneg (X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
    nlinarith [hX1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)]
  have hXhat : ‖coordVF x₀ X y‖ ^ 2 ≤ c⁻¹ := by
    calc ‖coordVF x₀ X y‖ ^ 2 = c⁻¹ * (c * ‖coordVF x₀ X y‖ ^ 2) := by field_simp
      _ ≤ c⁻¹ * 1 := by gcongr; linarith
      _ = c⁻¹ := mul_one _
  have hnorm : ‖coordVF x₀ X y‖ ≤ 1 + c⁻¹ := by
    nlinarith [norm_nonneg (coordVF x₀ X y), sq_nonneg (‖coordVF x₀ X y‖ - 1)]
  have hcomp : |coordVF x₀ X y i| ≤ 1 + c⁻¹ :=
    (by simpa using PiLp.norm_apply_le (coordVF x₀ X y) i : |coordVF x₀ X y i| ≤ _).trans hnorm
  have hsq : √(chartGram (n := n) x₀ y).det ≤ |D| := by
    have := hD y hy
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this |>.trans (le_abs_self D)
  rw [chartVecComp, abs_mul, abs_mul, abs_of_nonneg (hζ01 y).1,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc ζ y * (√(chartGram (n := n) x₀ y).det * |coordVF x₀ X y i|)
      ≤ 1 * (|D| * (1 + c⁻¹)) := by
        gcongr
        · exact (hζ01 y).2
  _ = |D| * (1 + c⁻¹) := one_mul _

theorem chartMollField_apply_symm {ζ : (𝔼 n) → ℝ}
    {X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z} (j : ℕ) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    chartMollField x₀ ζ j X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      ∑ k, (chartMollVT x₀ ζ X j k y / √(chartGram (n := n) x₀ y).det) •
        chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (stdVec k) := by
  simp only [chartMollField, chartTestField_apply hy]

/-- **The gradient term is uniform in `X`.** For `ψ` smooth with `tsupport ψ ⊆ P` and `f` locally
integrable there are `e_j → 0` with
`|∫ f ⟪∇ψ, X^{(j)}⟫ - ∫ f ⟪∇ψ, X⟫| ≤ e_j` for all `j` with `1/(j+1) < r` and all smooth `X`
with `|X| ≤ 1`. -/
theorem exists_gradient_error (hμ : IsRiemannianVolume n M μ) (hP : IsCompact P)
    (hPs : P ⊆ (chartAt (𝔼 n) x₀).source) (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (hζ01 : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) (hr : 0 < r)
    (hζ1 : ∀ y ∈ cthickening r ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' P), ζ y = 1)
    {f : M → ℝ} (hf : LocallyIntegrable f μ) {ψ : M → ℝ} (hψ : CMDiff ∞ ψ)
    (hψP : tsupport ψ ⊆ P) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ j : ℕ, 1 / ((j : ℝ) + 1) < r →
      ∀ X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z, CMDiff ∞ (T% X) → (∀ z, ‖X z‖ ≤ 1) →
        |∫ z, f z * ⟪rgrad (E := 𝔼 n) ψ z, chartMollField x₀ ζ j X z⟫ ∂μ -
            ∫ z, f z * ⟪rgrad (E := 𝔼 n) ψ z, X z⟫ ∂μ| ≤ e j := by
  classical
  have hf₁ : Integrable (P.indicator f) μ :=
    (hf.integrableOn_isCompact hP).integrable_indicator hP.measurableSet
  have hfP : ∀ z ∉ P, P.indicator f z = 0 := fun z hz ↦ indicator_of_notMem hz _
  have hswap : ∀ (Z : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z) (z : M),
      f z * ⟪rgrad (E := 𝔼 n) ψ z, Z z⟫ = P.indicator f z * ⟪rgrad (E := 𝔼 n) ψ z, Z z⟫ := by
    intro Z z
    by_cases hz : z ∈ P
    · rw [indicator_of_mem hz]
    · rw [IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport (fun h ↦ hz (hψP h))]
      simp
  obtain ⟨B, hB0, hB⟩ := exists_abs_chartVecComp_le (x₀ := x₀) hζ hζ01
  have hFi : ∀ k : Fin n, Integrable (chartGradPiece x₀ (P.indicator f) ψ k) :=
    fun k ↦ integrable_chartGradPiece hμ hP hPs hf₁ hfP hψ hψP k
  refine ⟨fun j ↦ B * ∑ k : Fin n, ∫ y, ‖mollify j (chartGradPiece x₀ (P.indicator f) ψ k) y -
    chartGradPiece x₀ (P.indicator f) ψ k y‖, ?_, ?_⟩
  · have hk : ∀ k : Fin n, Tendsto (fun j : ℕ ↦ ∫ y, ‖mollify j (chartGradPiece x₀ (P.indicator f) ψ k) y -
        chartGradPiece x₀ (P.indicator f) ψ k y‖) atTop (𝓝 0) := fun k ↦ by
      have hm : ∀ j : ℕ, AEStronglyMeasurable (fun y ↦
          mollify j (chartGradPiece x₀ (P.indicator f) ψ k) y -
            chartGradPiece x₀ (P.indicator f) ψ k y) (volume : Measure (𝔼 n)) := fun j ↦
        ((contDiff_mollify (hFi k).locallyIntegrable j).continuous.aestronglyMeasurable).sub
          (hFi k).aestronglyMeasurable
      simp_rw [integral_norm_eq_lintegral_enorm (hm _)]
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (MollifyL1.tendsto_lintegral_enorm_mollify_sub (hFi k))
      simpa [Function.comp_def] using this
    simpa using (tendsto_const_nhds (x := B)).mul (tendsto_finsetSum _ fun k _ ↦ hk k)
  · intro j hj X hX hX1
    beta_reduce
    have hXj := (isTestFieldOn_chartMollField hζ hX j).1
    have hVc : ∀ k : Fin n, Continuous (chartVecComp x₀ ζ X k) := fun k ↦
      (contDiff_chartVecComp hζ hX k).continuous
    have hMc : ∀ k : Fin n, Continuous (mollify j (chartVecComp x₀ ζ X k)) := fun k ↦
      (contDiff_mollify (hVc k).locallyIntegrable j).continuous
    have hMs : ∀ k : Fin n, HasCompactSupport (mollify j (chartVecComp x₀ ζ X k)) := fun k ↦
      hasCompactSupport_mollify hζ.2.1 (fun y hy ↦ chartVecComp_of_notMem_tsupport hy k) j
    have hVb : ∀ (k : Fin n) y, ‖chartVecComp x₀ ζ X k y‖ ≤ B := fun k y ↦ by
      rw [Real.norm_eq_abs]; exact hB X hX hX1 k y
    -- the two chart expressions
    have e1 : ∫ z, f z * ⟪rgrad (E := 𝔼 n) ψ z, X z⟫ ∂μ =
        ∑ k : Fin n, ∫ y, chartGradPiece x₀ (P.indicator f) ψ k y * chartVecComp x₀ ζ X k y := by
      refine (integral_congr_ae (Eventually.of_forall (hswap X))).trans ?_
      refine integral_mul_inner_rgrad hμ hP hPs hf₁ hfP hψ hψP hX (chartVecComp x₀ ζ X)
        (fun y hy ↦ ?_) fun k ↦ (hFi k).mul_bdd (hVc k).aestronglyMeasurable
          (Eventually.of_forall (hVb k))
      have hyT := chartImage_subset_target hPs hy
      have hζy : ζ y = 1 := hζ1 y (self_subset_cthickening _ hy)
      have hz' : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source := by
        rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]
        exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hyT
      have hs : √(chartGram (n := n) x₀ y).det ≠ 0 :=
        (Real.sqrt_pos.2 (det_chartGram_pos hyT)).ne'
      have h2 : chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (coordVF x₀ X y) =
          X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := by
        have := chartFrame_coordVF (x₀ := x₀) X hz'
        rwa [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hyT] at this
      refine h2.symm.trans ?_
      rw [chartVec_eq_sum _ (coordVF x₀ X y)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [chartVecComp, hζy]
      field_simp
    have e2 : ∫ z, f z * ⟪rgrad (E := 𝔼 n) ψ z, chartMollField x₀ ζ j X z⟫ ∂μ =
        ∑ k : Fin n, ∫ y, chartGradPiece x₀ (P.indicator f) ψ k y *
          mollify j (chartVecComp x₀ ζ X k) y := by
      refine (integral_congr_ae (Eventually.of_forall (hswap _))).trans ?_
      refine integral_mul_inner_rgrad hμ hP hPs hf₁ hfP hψ hψP hXj
        (fun k ↦ mollify j (chartVecComp x₀ ζ X k)) (fun y hy ↦ ?_) fun k ↦ ?_
      · have hyT := chartImage_subset_target hPs hy
        have hζy : ζ y = 1 := hζ1 y (self_subset_cthickening _ hy)
        rw [chartMollField_apply_symm j hyT]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        simp only [chartMollVT, hζy, one_mul]
      · obtain ⟨C, hC⟩ := (hMc k).bounded_above_of_compact_support (hMs k)
        exact (hFi k).mul_bdd (hMc k).aestronglyMeasurable (Eventually.of_forall hC)
    rw [e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have adj := (MollifyL1.integral_mollify_mul_eq (hFi k) (hVc k).aestronglyMeasurable
      ⟨B, fun y ↦ by simpa using hVb k y⟩ j).symm
    have i1 : Integrable (fun y ↦ mollify j (chartGradPiece x₀ (P.indicator f) ψ k) y *
        chartVecComp x₀ ζ X k y) :=
      (MollifyL1.integrable_mollify (hFi k) j).mul_bdd (hVc k).aestronglyMeasurable
        (Eventually.of_forall (hVb k))
    have i2 : Integrable (fun y ↦ chartGradPiece x₀ (P.indicator f) ψ k y *
        chartVecComp x₀ ζ X k y) :=
      (hFi k).mul_bdd (hVc k).aestronglyMeasurable (Eventually.of_forall (hVb k))
    have hi : Integrable (fun y ↦ mollify j (chartGradPiece x₀ (P.indicator f) ψ k) y -
        chartGradPiece x₀ (P.indicator f) ψ k y) :=
      (MollifyL1.integrable_mollify (hFi k) j).sub (hFi k)
    rw [adj, ← integral_sub i1 i2, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.const_mul B) (Eventually.of_forall fun y ↦ ?_)
    rw [← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hVb k y) (norm_nonneg _)

end Gradient

end RicciGeometry
