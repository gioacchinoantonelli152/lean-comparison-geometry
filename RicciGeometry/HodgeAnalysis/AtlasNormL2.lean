module

public import RicciGeometry.HodgeAnalysis.AtlasRecon
public import RicciGeometry.Forms.AdjointSmooth
public import IntermediateCurvature.PDE.ChartTransfer2

/-!
# `L²` norm equivalence for the Euclidean components of a form

For a chart-ball atlas `P : ChartPOU n M` on a closed
manifold with Riemannian volume `μ`, there are constants `0 < c, C` such that for every smooth
`p`-form `β`

`c ∫_M ⟪β, β⟫ dμ ≤ ∑_{i, I} ∫_{𝔼 n} (atlasComp P i I β y)² dy ≤ C ∫_M ⟪β, β⟫ dμ`
(`exists_atlas_L2_equiv`).  The upper bound uses `χ_i² ≤ 1` and `√det g ≥ d > 0` on the compact
closed balls; the lower bound uses `∑_i χ_i² ≥ 1 / N` (Cauchy-Schwarz) and `√det g ≤ C₀`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

open IntermediateCurvature (IsRiemannianVolume chartGram)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

namespace ChartPOU

variable (P : ChartPOU n M)

theorem chi_le_one (i : Fin P.N) (z : M) : P.chi i z ≤ 1 := by
  rw [← P.sum_chi z]
  exact Finset.single_le_sum (f := fun j ↦ P.chi j z) (fun j _ ↦ P.chi_nonneg j z)
    (Finset.mem_univ i)

theorem one_le_card_mul_sum_sq (z : M) : 1 ≤ (P.N : ℝ) * ∑ i, P.chi i z ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ P.chi i z)
  rw [P.sum_chi z] at h
  simpa using h

theorem chi_symm_eq_zero_of_notMem (i : Fin P.N) {y : 𝔼 n} (hy : y ∉ closedBall (P.ctr i) (P.rad i))
    (hyT : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target) :
    P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y) = 0 := by
  by_contra h
  obtain ⟨y', hy', hyy⟩ := P.tsupport_chi i (subset_tsupport _ h)
  have := (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm.injOn (P.ball_subset i hy') hyT hyy
  exact hy (this ▸ ball_subset_closedBall hy')

end ChartPOU

section Comp

variable (P : ChartPOU n M) {p : ℕ} (β : Form (𝔼 n) M p)

/-- The sum of squared components, on the chart target: `χ(Ψ y)² ⟪β, β⟫(Ψ y)`. -/
theorem atlasComp_sq_sum_target (i : Fin P.N) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target) :
    ∑ I : Set.powersetCard (Fin n) p, (atlasComp P i I β y) ^ 2 =
      P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y) ^ 2 *
        formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y))
          (β ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y)) := by
  have h := atlasComp_sq_sum P i β ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).map_target hy)
  rwa [(extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).right_inv hy] at h

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem continuous_chi (i : Fin P.N) : Continuous (P.chi i) := (P.contMDiff_chi i).continuous

/-- `∑_I ∫ (comp_I)² = ∫_{closedBall} χ² ⟪β, β⟫ ∘ Ψ`. -/
theorem sum_integral_atlasComp_sq (hβ : IsSmoothForm β) (i : Fin P.N) :
    ∑ I : Set.powersetCard (Fin n) p, ∫ y, (atlasComp P i I β y) ^ 2 =
      ∫ y in closedBall (P.ctr i) (P.rad i),
        P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y) ^ 2 *
          formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y))
            (β ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y)) := by
  have hint : ∀ I : Set.powersetCard (Fin n) p, Integrable (fun y ↦ (atlasComp P i I β y) ^ 2) := by
    intro I
    have hc : Continuous fun y ↦ (atlasComp P i I β y) ^ 2 :=
      (contDiff_atlasComp P i I β hβ).continuous.pow 2
    exact hc.integrable_of_hasCompactSupport
      ((hasCompactSupport_atlasComp P i I β).comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
  rw [← integral_finsetSum _ (fun I _ ↦ hint I)]
  have h0 : ∀ y, y ∉ closedBall (P.ctr i) (P.rad i) →
      ∑ I : Set.powersetCard (Fin n) p, (atlasComp P i I β y) ^ 2 = 0 := fun y hy ↦
    Finset.sum_eq_zero fun I _ ↦ by rw [atlasComp_eq_zero_of_notMem P i I β hy]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun y hy ↦ ?_
  exact atlasComp_sq_sum_target P β i (P.closedBall_subset i hy)

variable [CompactSpace M]

theorem integrable_of_continuous_compact (hμ : IsRiemannianVolume n M μ) {F : M → ℝ}
    (hF : Continuous F) : Integrable F μ := by
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Upper bound in one chart**: `∑_I ∫ (comp_I)² ≤ C ∫_M ⟪β, β⟫ dμ`. -/
theorem exists_sum_integral_comp_sq_le (hμ : IsRiemannianVolume n M μ) (i : Fin P.N) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Form (𝔼 n) M p, IsSmoothForm β →
      ∑ I : Set.powersetCard (Fin n) p, ∫ y, (atlasComp P i I β y) ^ 2 ≤
        C * ∫ z, formInner (β z) (β z) ∂μ := by
  set x := P.pt i with hx
  have hK := isCompact_closedBall (P.ctr i) (P.rad i)
  obtain ⟨d, hd, hdK⟩ := IntermediateCurvature.PDE.exists_sqrt_det_lower x hK (P.closedBall_subset i)
  refine ⟨1 / d, by positivity, fun β hβ ↦ ?_⟩
  have hF : Continuous fun z ↦ formInner (β z) (β z) := continuous_formInner hβ hβ
  have hFi := integrable_of_continuous_compact hμ hF
  have h1 := IntermediateCurvature.PDE.chart_integral_le hμ x hK (P.closedBall_subset i) hdK hF
    (fun z ↦ formInner_self_nonneg _) hFi
  have hΨ : ContinuousOn (extChartAt 𝓘(ℝ, 𝔼 n) x).symm (closedBall (P.ctr i) (P.rad i)) :=
    (continuousOn_extChartAt_symm x).mono (P.closedBall_subset i)
  rw [sum_integral_atlasComp_sq P β hβ i]
  have h2 : ∫ y in closedBall (P.ctr i) (P.rad i), P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) ^ 2 *
        formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)) (β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)) ≤
      ∫ y in closedBall (P.ctr i) (P.rad i),
        formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)) (β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)) := by
    refine setIntegral_mono_on ?_ ?_ isClosed_closedBall.measurableSet fun y hy ↦ ?_
    · exact (((continuous_chi P i).comp_continuousOn hΨ).pow 2 |>.mul
        (hF.comp_continuousOn hΨ)).integrableOn_compact hK
    · exact (hF.comp_continuousOn hΨ).integrableOn_compact hK
    · have h3 : P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) ^ 2 ≤ 1 := by
        have := P.chi_le_one i ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)
        have h0 := P.chi_nonneg i ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)
        nlinarith
      exact mul_le_of_le_one_left (formInner_self_nonneg _) h3
  calc _ ≤ _ := h2
    _ ≤ 1 / d * ∫ z, formInner (β z) (β z) ∂μ := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd]
      linarith

/-- **Lower bound in one chart**: `∫_M χ_i² ⟪β, β⟫ dμ ≤ C ∑_I ∫ (comp_I)²`. -/
theorem exists_integral_chi_sq_le (hμ : IsRiemannianVolume n M μ) (i : Fin P.N) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Form (𝔼 n) M p, IsSmoothForm β →
      ∫ z, P.chi i z ^ 2 * formInner (β z) (β z) ∂μ ≤
        C * ∑ I : Set.powersetCard (Fin n) p, ∫ y, (atlasComp P i I β y) ^ 2 := by
  set x := P.pt i with hx
  have hK := isCompact_closedBall (P.ctr i) (P.rad i)
  have hKT := P.closedBall_subset i
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn
    ((IntermediateCurvature.contDiffOn_sqrt_det_chartGram (M := M) x).continuousOn.mono hKT)
  refine ⟨max C₀ 1, lt_max_of_lt_right one_pos, fun β hβ ↦ ?_⟩
  have hF : Continuous fun z ↦ formInner (β z) (β z) := continuous_formInner hβ hβ
  have hh : Continuous fun z ↦ P.chi i z ^ 2 * formInner (β z) (β z) :=
    ((continuous_chi P i).pow 2).mul hF
  have h0 : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x).source,
      P.chi i z ^ 2 * formInner (β z) (β z) = 0 := fun z hz ↦ by
    rw [P.chi_eq_zero_of_notMem_source hz]; simp
  have hΨ : ContinuousOn (extChartAt 𝓘(ℝ, 𝔼 n) x).symm (closedBall (P.ctr i) (P.rad i)) :=
    (continuousOn_extChartAt_symm x).mono hKT
  have hdens : ContinuousOn (fun y ↦ √(chartGram x y).det) (closedBall (P.ctr i) (P.rad i)) :=
    (IntermediateCurvature.contDiffOn_sqrt_det_chartGram (M := M) x).continuousOn.mono hKT
  rw [IntermediateCurvature.integral_eq_chart hμ x hh.measurable h0,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_extChartAt_target x).measurableSet hKT
      (fun y hy ↦ ?_), sum_integral_atlasComp_sq P β hβ i]
  · rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ isClosed_closedBall.measurableSet fun y hy ↦ ?_
    · exact (hdens.mul (hh.comp_continuousOn hΨ)).integrableOn_compact hK
    · exact (continuousOn_const.mul (hh.comp_continuousOn hΨ)).integrableOn_compact hK
    · have h1 : √(chartGram x y).det ≤ max C₀ 1 :=
        (le_abs_self _).trans ((by simpa using hC₀ y hy : |√(chartGram x y).det| ≤ C₀).trans
          (le_max_left _ _))
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg _) (formInner_self_nonneg _))
  · rw [P.chi_symm_eq_zero_of_notMem i hy.2 hy.1]; simp

/-- **`L²` equivalence of the Euclidean components.** There are constants `0 < c, C` such that for
every smooth `p`-form `β`,
`c ∫_M ⟪β, β⟫ dμ ≤ ∑_{i, I} ∫ (comp_{i,I} β)² dy ≤ C ∫_M ⟪β, β⟫ dμ`. -/
theorem exists_atlas_L2_equiv (hμ : IsRiemannianVolume n M μ) (p : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β : Form (𝔼 n) M p, IsSmoothForm β →
      c * ∫ z, formInner (β z) (β z) ∂μ ≤
          ∑ i : Fin P.N, ∑ I : Set.powersetCard (Fin n) p, ∫ y, (atlasComp P i I β y) ^ 2 ∧
        ∑ i : Fin P.N, ∑ I : Set.powersetCard (Fin n) p, ∫ y, (atlasComp P i I β y) ^ 2 ≤
          C * ∫ z, formInner (β z) (β z) ∂μ := by
  choose Cu hCu0 hCu using fun i ↦ exists_sum_integral_comp_sq_le (p := p) P hμ i
  choose Cl hCl0 hCl using fun i ↦ exists_integral_chi_sq_le (p := p) P hμ i
  set Cu' : ℝ := ∑ i, Cu i + 1 with hCu'
  set Cl' : ℝ := ∑ i, Cl i + 1 with hCl'
  have hCu'0 : 0 < Cu' := by
    have : 0 ≤ ∑ i, Cu i := Finset.sum_nonneg fun i _ ↦ (hCu0 i).le
    linarith
  have hCl'0 : 0 < Cl' := by
    have : 0 ≤ ∑ i, Cl i := Finset.sum_nonneg fun i _ ↦ (hCl0 i).le
    linarith
  refine ⟨1 / (((P.N : ℝ) + 1) * Cl'), Cu', by positivity, hCu'0, fun β hβ ↦ ⟨?_, ?_⟩⟩
  · have hF : Continuous fun z ↦ formInner (β z) (β z) := continuous_formInner hβ hβ
    have hFnn : 0 ≤ ∫ z, formInner (β z) (β z) ∂μ :=
      integral_nonneg fun z ↦ formInner_self_nonneg _
    set S := ∑ i : Fin P.N, ∑ I : Set.powersetCard (Fin n) p, ∫ y, (atlasComp P i I β y) ^ 2
      with hS
    have hSnn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun I _ ↦
      integral_nonneg fun y ↦ sq_nonneg _
    have hpt : ∀ z, formInner (β z) (β z) ≤
        (P.N : ℝ) * ∑ i, P.chi i z ^ 2 * formInner (β z) (β z) := fun z ↦ by
      rw [← Finset.sum_mul, ← mul_assoc]
      exact le_mul_of_one_le_left (formInner_self_nonneg _) (P.one_le_card_mul_sum_sq z)
    have hi : ∀ i, Integrable (fun z ↦ P.chi i z ^ 2 * formInner (β z) (β z)) μ := fun i ↦
      integrable_of_continuous_compact hμ (((continuous_chi P i).pow 2).mul hF)
    have h1 : ∫ z, formInner (β z) (β z) ∂μ ≤
        (P.N : ℝ) * ∑ i, ∫ z, P.chi i z ^ 2 * formInner (β z) (β z) ∂μ := by
      rw [← integral_finsetSum _ (fun i _ ↦ hi i), ← integral_const_mul]
      exact integral_mono (integrable_of_continuous_compact hμ hF)
        ((integrable_finsetSum _ fun i _ ↦ hi i).const_mul _) hpt
    have h2 : ∑ i, ∫ z, P.chi i z ^ 2 * formInner (β z) (β z) ∂μ ≤ Cl' * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ (hCl i β hβ).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun I _ ↦
        integral_nonneg fun y ↦ sq_nonneg _)
      have : Cl i ≤ ∑ j, Cl j := Finset.single_le_sum (f := Cl) (fun j _ ↦ (hCl0 j).le)
        (Finset.mem_univ i)
      linarith
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have hN : (0 : ℝ) ≤ P.N := Nat.cast_nonneg _
    calc ∫ z, formInner (β z) (β z) ∂μ ≤ (P.N : ℝ) * (Cl' * S) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hN)
      _ ≤ S * (((P.N : ℝ) + 1) * Cl') := by nlinarith [mul_nonneg hSnn hCl'0.le]
  · calc _ ≤ ∑ i : Fin P.N, Cu i * ∫ z, formInner (β z) (β z) ∂μ :=
          Finset.sum_le_sum fun i _ ↦ hCu i β hβ
      _ = (∑ i, Cu i) * ∫ z, formInner (β z) (β z) ∂μ := by rw [Finset.sum_mul]
      _ ≤ Cu' * ∫ z, formInner (β z) (β z) ∂μ := by
        refine mul_le_mul_of_nonneg_right (by rw [hCu']; linarith)
          (integral_nonneg fun z ↦ formInner_self_nonneg _)

end Comp

end RicciGeometry
