module

public import RicciGeometry.Analysis.WeylLemmaAux2
public import RicciGeometry.Analysis.WeakSobolevChart7
public import RicciGeometry.Analysis.MeyersSerrinChart
public import RicciGeometry.Analysis.StrongMaxBarrierAux2

/-!
# Strong maximum principle: chart transfer of a `W^{1,2}` very weak supersolution

Lecture notes, Theorem 12.13.

* `integral_inner_pullFn_eq_chartA`: the Riemannian pairing of a section `W` with `∇(ψ ∘ φ_p)`
  equals `∫ ⟪A ·(W)_φ, ∇ψ⟫ dy` in the chart at `p`.
* `integral_mul_rlap_eq_neg_integral_inner_of_hasWeakGradOn`: very weak form `∫ u Δφ` equals
  `-∫ ⟪V, ∇φ⟫` for `u` with weak gradient `V`.
* `exists_chart_weak_supersolution`: a locally `W^{1,2}` very weak supersolution is, in a chart
  ball, a Euclidean `H¹` weak supersolution of `div (A ∇·)`, `A = chartA z`.

No completeness, connectedness or σ-compactness of `M` is used.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The pairing of a section with `∇(ψ ∘ φ_p)` in the chart at `p`.** For `ψ` a test function in
the chart image `chartΩ p U` and `W` a section with `⟪W, ∇(ψ ∘ φ_p)⟫` a.e. strongly measurable,
`∫_M ⟪W, ∇(pullFn p ψ)⟫ dμ = ∫ ⟪A (chartCoGrad p W), ∇ψ⟫ dy`. -/
theorem integral_inner_pullFn_eq_chartA (hμ : IsRiemannianVolume n M μ) (p : M) {U : Set M}
    {W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn (chartΩ (n := n) p U) ψ)
    (hmeas : AEStronglyMeasurable (fun z ↦ ⟪W z, rgrad (E := 𝔼 n) (pullFn p ψ) z⟫) μ) :
    ∫ z, ⟪W z, rgrad (E := 𝔼 n) (pullFn p ψ) z⟫ ∂μ =
      ∫ y, ⟪chartA p y (chartCoGrad p W y), gradient ψ y⟫ := by
  set Ψ := extChartAt 𝓘(ℝ, 𝔼 n) p with hΨ
  have hP := isTestFnOn_pullFn p hψ
  have hψT : tsupport ψ ⊆ Ψ.target := hψ.2.2.trans inter_subset_left
  have hsub := tsupport_pullFn_subset p hψ.2.1 hψT
  have hsrc : Ψ.symm '' tsupport ψ ⊆ Ψ.source := by
    rintro _ ⟨y, hy, rfl⟩; exact Ψ.map_target (hψT hy)
  have h0 : ∀ z ∉ Ψ.source, ⟪W z, rgrad (E := 𝔼 n) (pullFn p ψ) z⟫ = 0 := by
    intro z hz
    rw [IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n)
      (fun h ↦ hz (hsrc (hsub h))), inner_zero_right]
  have hR : ∫ y, ⟪chartA p y (chartCoGrad p W y), gradient ψ y⟫ =
      ∫ y in Ψ.target, ⟪chartA p y (chartCoGrad p W y), gradient ψ y⟫ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    rw [chartCoGrad_of_notMem W hy, map_zero, inner_zero_left]
  rw [integral_eq_chart_ae hμ p hmeas h0, hR]
  refine setIntegral_congr_fun (isOpen_extChartAt_target p).measurableSet fun y hy ↦ ?_
  have hφm : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (pullFn p ψ) (Ψ.symm y) :=
    hP.1.mdifferentiableAt (by simp)
  have e1 := inner_eq_chartQ (x₀ := p) W (rgrad (E := 𝔼 n) (pullFn p ψ)) hy
  rw [chartCoGrad_rgrad hy hφm, gradient_pullFn_comp p ψ hy] at e1
  show √(chartGram p y).det * _ = _
  rw [e1, chartA, smul_apply, real_inner_smul_left]

/-- **Very weak ⇔ gradient form for `W^{1,2}` functions**. -/
theorem integral_mul_rlap_eq_neg_integral_inner_of_hasWeakGradOn (hμ : IsRiemannianVolume n M μ)
    {Ω' : Set M} {u : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hV : RicciGeometry.HasWeakGradOn μ Ω' u V) {φ : M → ℝ} (hφ : CMDiff ∞ φ)
    (hc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω') :
    ∫ x, u x * rlap (𝔼 n) φ x ∂μ = -∫ x, ⟪V x, rgrad (E := 𝔼 n) φ x⟫ ∂μ :=
  (hV _ (isTestFieldOn_rgrad hφ hc hφΩ)).2

/-- **Chart transfer of a `W^{1,2}_loc` very weak supersolution** (Theorem 12.13, step 1). At
`z ∈ Ω` there is a chart ball `B = ball (φ_z z) r` with `closedBall ⊆ target`, `φ_z⁻¹(closedBall) ⊆ Ω`,
and Euclidean `v ∈ H¹_loc(B)`, equal to `u ∘ φ_z⁻¹` on `B`, with `∫ ⟪A ∇v, ∇ϑ⟫ ≥ 0` for
`ϑ ≥ 0` a test function in `B` (`A = chartA z`). -/
theorem exists_chart_weak_supersolution (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {u : M → ℝ}
    (hW : ∀ Ω' : Set M, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω →
      MemW12On (n := n) μ Ω' u)
    (hsuper : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ x, u x * rlap (𝔼 n) φ x ∂μ ≤ 0) {z : M} (hz : z ∈ Ω) :
    ∃ r > (0 : ℝ), closedBall (extChartAt 𝓘(ℝ, 𝔼 n) z z) r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) z).target ∧
      (∀ y ∈ closedBall (extChartAt 𝓘(ℝ, 𝔼 n) z z) r, (extChartAt 𝓘(ℝ, 𝔼 n) z).symm y ∈ Ω) ∧
      ∃ v : (𝔼 n) → ℝ, ∃ G : (𝔼 n) → 𝔼 n,
        (∀ y ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) z z) r, v y = u ((extChartAt 𝓘(ℝ, 𝔼 n) z).symm y)) ∧
        PDE.HasWeakGradOn (ball (extChartAt 𝓘(ℝ, 𝔼 n) z z) r) v G ∧
        MemLpLoc (ball (extChartAt 𝓘(ℝ, 𝔼 n) z z) r) 2 v ∧
        MemLpLoc (ball (extChartAt 𝓘(ℝ, 𝔼 n) z z) r) 2 G ∧
        ∀ ϑ, IsTestFunctionOn (ball (extChartAt 𝓘(ℝ, 𝔼 n) z z) r) ϑ → (∀ y, 0 ≤ ϑ y) →
          0 ≤ ∫ y, ⟪chartA z y (G y), gradient ϑ y⟫ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set Ψ := extChartAt 𝓘(ℝ, 𝔼 n) z with hΨ
  set ζ := Ψ z with hζ
  have hzs : z ∈ Ψ.source := mem_extChartAt_source z
  have hΨz : Ψ.symm ζ = z := Ψ.left_inv hzs
  have hT : IsOpen Ψ.target := isOpen_extChartAt_target z
  have hζT : ζ ∈ Ψ.target := mem_extChartAt_target z
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hT.mem_nhds hζT) ((continuousAt_extChartAt_symm z).preimage_mem_nhds
      (show Ω ∈ 𝓝 (Ψ.symm ζ) by rw [hΨz]; exact hΩ.mem_nhds hz)))
  set r := ε / 4 with hr
  have hr0 : 0 < r := by positivity
  have hK : closedBall ζ (3 * r) ⊆ ball ζ ε := closedBall_subset_ball (by rw [hr]; linarith)
  have hKT : ∀ ξ ∈ closedBall ζ (3 * r), ξ ∈ Ψ.target := fun ξ hξ ↦ (hball (hK hξ)).1
  have hKΩ : ∀ ξ ∈ closedBall ζ (3 * r), Ψ.symm ξ ∈ Ω := fun ξ hξ ↦ (hball (hK hξ)).2
  have hcb : ∀ s, s ≤ 3 * r → closedBall ζ s ⊆ closedBall ζ (3 * r) := fun s hs ↦
    closedBall_subset_closedBall hs
  have h2T : closedBall ζ (2 * r) ⊆ Ψ.target := fun ξ hξ ↦ hKT ξ (hcb _ (by linarith) hξ)
  -- the open set `Ω'`
  set Ω' : Set M := chartBall z ζ (2 * r) with hΩ'
  have hΩ'o : IsOpen Ω' := isOpen_chartBall z ζ (2 * r)
  have hΩ'Ω : Ω' ⊆ Ω := fun x hx ↦ by
    have := chartBall_subset_image hx
    obtain ⟨y, hy, rfl⟩ := this
    exact hKΩ y (hcb _ (by linarith) hy)
  have hclΩ : closure Ω' ⊆ Ω := (closure_chartBall_subset h2T).trans (by
    rintro _ ⟨y, hy, rfl⟩; exact hKΩ y (hcb _ (by linarith) hy))
  obtain ⟨hu2, V, hV, hV2⟩ := hW Ω' hΩ'o (isCompact_closure_chartBall h2T) hclΩ
  -- the cutoff
  obtain ⟨η, hη, O, hO, hCO, hη1⟩ := exists_cutoff_near (n := n) (C := closedBall ζ r)
    (U := ball ζ (2 * r)) isOpen_ball (isCompact_closedBall ζ r)
    (closedBall_subset_ball (by linarith))
  have hηT : tsupport η ⊆ Ψ.target := fun ξ hξ ↦ h2T (ball_subset_closedBall (hη.2.2 hξ))
  have hηz : ∀ a ∉ tsupport η, η a = 0 := fun a ha ↦ image_eq_zero_of_notMem_tsupport ha
  obtain ⟨hψ, hψsub⟩ := chartLift_contMDiff_of_compact z hη.1 hη.2.1 hηT hηz
  have hSc : IsCompact (Ψ.symm '' tsupport η) :=
    hη.2.1.image_of_continuousOn ((continuousOn_extChartAt_symm z).mono hηT)
  have hψc : HasCompactSupport (chartLift z η) := hSc.of_isClosed_subset (isClosed_tsupport _) hψsub
  have hψΩ' : tsupport (chartLift z η) ⊆ Ω' := hψsub.trans (by
    rintro _ ⟨y, hy, rfl⟩
    exact symm_mem_chartBall (hηT hy) (hη.2.2 hy))
  have hψs : tsupport (chartLift z η) ⊆ (chartAt (𝔼 n) z).source := hψsub.trans (by
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact Ψ.map_target (hηT hy))
  have hψ1 : ∀ y ∈ O, ∀ y' ∈ Ψ.target, y' = y → chartLift z η (Ψ.symm y') = 1 := by
    intro y hy y' hy' e
    rw [chartLift_of_mem η (by rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact Ψ.map_target hy'),
      Ψ.right_inv hy']
    exact hη1 _ (e ▸ hy)
  -- product rule and chart transfer
  obtain ⟨hψu2, hψVw, hψV2⟩ := memW12_smooth_mul hμ hΩ'o hu2 hV hV2 hψ hψc hψΩ'
  set Vψ : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x :=
    fun x ↦ chartLift z η x • V x + u x • rgrad (E := 𝔼 n) (chartLift z η) x with hVψ
  have hψ0 : ∀ x ∉ tsupport (chartLift z η), chartLift z η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport hx
  obtain ⟨hGw, hv2, hG2⟩ := chart_transfer (x₀ := z) hμ hΩ'o hψu2 hψVw hψV2 hψc hψΩ' hψs
    (fun x hx ↦ by simp [hψ0 x hx]) (fun x hx ↦ by
      show chartLift z η x • V x + u x • rgrad (E := 𝔼 n) (chartLift z η) x = 0
      simp [hψ0 x hx, IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) hx])
  have hballT : ball ζ r ⊆ Ψ.target := fun ξ hξ ↦ h2T (ball_subset_closedBall
    (ball_subset_ball (by linarith) hξ))
  have hballO : ∀ ξ ∈ ball ζ r, ξ ∈ O := fun ξ hξ ↦ hCO (ball_subset_closedBall hξ)
  have hbΩ' : ∀ a ∈ ball ζ r, Ψ.symm a ∈ Ω' := fun a ha ↦
    symm_mem_chartBall (hballT ha) (ball_subset_ball (by linarith) ha)
  refine ⟨r, hr0, fun ξ hξ ↦ hKT ξ (hcb _ (by linarith) hξ),
    fun ξ hξ ↦ hKΩ ξ (hcb _ (by linarith) hξ), chartPush z (fun x ↦ chartLift z η x * u x),
    chartCoGrad z Vψ, fun y hy ↦ ?_, fun v ↦ (hGw v).mono (subset_univ _),
    fun K _ _ ↦ hv2.mono_measure Measure.restrict_le_self,
    fun K _ _ ↦ hG2.mono_measure Measure.restrict_le_self, fun ϑ hϑ hϑ0 ↦ ?_⟩
  · rw [chartPush_of_mem _ (hballT hy), hψ1 y (hballO y hy) y (hballT hy) rfl, one_mul]
  · have hP := isTestFnOn_pullFn_of_ball (n := n) z (Ω := Ω') hballT hbΩ' hϑ
    have hPΩ := isTestFnOn_pullFn_of_ball (n := n) z (Ω := Ω) hballT
      (fun a ha ↦ hΩ'Ω (hbΩ' a ha)) hϑ
    have hPnn : ∀ x, 0 ≤ pullFn z ϑ x := fun x ↦ by
      unfold pullFn
      exact indicator_nonneg (fun a _ ↦ hϑ0 _) x
    have hS := hsuper _ hP.1 hP.2.1 hPΩ.2.2 hPnn
    have hts : ∀ x ∈ tsupport (pullFn z ϑ), chartLift z η x = 1 := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := tsupport_pullFn_subset z hϑ.2.1
        (hϑ.2.2.trans hballT) hx
      exact hψ1 y (hballO y (hϑ.2.2 hy)) y (hballT (hϑ.2.2 hy)) rfl
    have e1 : ∫ x, u x * rlap (𝔼 n) (pullFn z ϑ) x ∂μ =
        ∫ x, chartLift z η x * u x * rlap (𝔼 n) (pullFn z ϑ) x ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ tsupport (pullFn z ϑ)
      · simp only [hts x hx, one_mul]
      · simp [PDE.rlap_eq_zero_of_notMem_tsupport hx]
    have e2 := integral_mul_rlap_eq_neg_integral_inner_of_hasWeakGradOn hμ hψVw hP.1 hP.2.1 hP.2.2
    have hmeas : AEStronglyMeasurable
        (fun x ↦ ⟪Vψ x, rgrad (E := 𝔼 n) (pullFn z ϑ) x⟫) μ :=
      (hψVw _ (isTestFieldOn_rgrad hP.1 hP.2.1 hP.2.2)).1.aestronglyMeasurable
    have hBU : ball ζ r ⊆ chartΩ (n := n) z Ω' := fun y hy ↦ ⟨hballT hy, hbΩ' y hy⟩
    have e3 := integral_inner_pullFn_eq_chartA hμ z (U := Ω') (W := Vψ) (hϑ.mono hBU) hmeas
    rw [e1, e2, e3] at hS
    linarith

end RicciGeometry
