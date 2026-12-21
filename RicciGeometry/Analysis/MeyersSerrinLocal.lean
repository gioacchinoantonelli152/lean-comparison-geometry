module

public import RicciGeometry.Analysis.MeyersSerrinChart

/-!
# Local Meyers-Serrin: approximation of a `W^{1,2}` function supported in a chart

**`exists_smooth_approx_of_chart`**: if `f ∈ L²(Ω)` has weak gradient `W ∈ L²(Ω)` and both vanish off
a compact `K ⊆ Ω ∩ dom φ`, then for every `δ > 0` there is a smooth, compactly supported `w` with
`tsupport w ⊆ Ω`, `∫⁻ ‖w - f‖² ≤ δ` and `∫⁻ ‖∇w - W‖² ≤ δ`.

Proof: read `f, W` in the chart (`chart_transfer`), mollify (`euclid_mollify_tendsto`), lift the
mollification back (`chartLift_contMDiff_of_compact`) and compare the Riemannian and Euclidean
integrals (`exists_lintegral_chart_le`, ellipticity bound of `Q = g^{ij}`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem ofReal_mul_le_ofReal {D δ R ε : ℝ} (hD : D ≤ R) (hD0 : 0 ≤ D) (hR : 0 < R) (hδ : 0 < δ)
    (hε : ε = δ / R) : ENNReal.ofReal D * ENNReal.ofReal ε ≤ ENNReal.ofReal δ := by
  rw [← ENNReal.ofReal_mul hD0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hε, ← mul_div_assoc, div_le_iff₀ hR]
  nlinarith

theorem const_mul_le_ofReal {D Λ δ : ℝ} (hD : 0 ≤ D) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) :
    ENNReal.ofReal D * (ENNReal.ofReal Λ * ENNReal.ofReal (δ / ((D + 1) * (Λ + 1)))) ≤
      ENNReal.ofReal δ := by
  rw [← ENNReal.ofReal_mul hΛ, ← ENNReal.ofReal_mul hD]
  refine ENNReal.ofReal_le_ofReal ?_
  have hR : 0 < (D + 1) * (Λ + 1) := by positivity
  rw [← mul_assoc, ← mul_div_assoc, mul_assoc, div_le_iff₀ hR]
  nlinarith [mul_nonneg hD hΛ]

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

variable {μ : Measure M} {x₀ : M} {Ω : Set M} {K : Set M} {f : M → ℝ}
  {W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

/-- **Approximation of a `W^{1,2}` function supported in a chart by smooth functions.** -/
theorem exists_smooth_approx_of_chart (hμ : IsRiemannianVolume n M μ) (hΩ : IsOpen Ω)
    (hf : MemLp f 2 (μ.restrict Ω)) (hW : RicciGeometry.HasWeakGradOn μ Ω f W)
    (hW2 : Integrable (fun x ↦ ‖W x‖ ^ 2) (μ.restrict Ω)) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hKs : K ⊆ (chartAt (𝔼 n) x₀).source) (hfK : ∀ z ∉ K, f z = 0) (hWK : ∀ z ∉ K, W z = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : M → ℝ, CMDiff ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      ∫⁻ x, ‖w x - f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal δ ∧
      ∫⁻ x, ‖rgrad (E := 𝔼 n) w x - W x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal δ ∧
      AEMeasurable (fun x ↦ ‖w x - f x‖ₑ ^ 2) μ ∧
      AEMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) w x - W x‖ₑ ^ 2) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hT : IsOpen (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := isOpen_extChartAt_target x₀
  have hKs' : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by rwa [extChartAt_source]
  have hKi : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKs')
  obtain ⟨hwg, hf2, hG2⟩ := chart_transfer hμ hΩ hf hW hW2 hK hKΩ hKs hfK hWK
  obtain ⟨T1, T2⟩ := euclid_mollify_tendsto hKi hf2 hG2 (fun y hy ↦ chartPush_eq_zero hfK hy)
    (fun y hy ↦ chartCoGrad_eq_zero hWK hy) hwg
  have hO : IsOpen ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∩
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ⁻¹' Ω) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hT hΩ
  have hKO : (extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∩
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ⁻¹' Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source (hKs' hz), by
      rw [mem_preimage, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv (hKs' hz)]; exact hKΩ hz⟩
  obtain ⟨δ₀, hδ₀, hδ₀O⟩ := hKi.exists_cthickening_subset_open hO hKO
  have hC : IsCompact (cthickening δ₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K)) := hKi.cthickening
  have hCT : cthickening δ₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K) ⊆
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun y hy ↦ (hδ₀O hy).1
  have hCΩ : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' cthickening δ₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K) ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩; exact (hδ₀O hy).2
  obtain ⟨D, hD0, hD⟩ := exists_lintegral_chart_le hμ x₀ hC hCT
  obtain ⟨Λ, hΛ⟩ := hC.exists_bound_of_continuousOn
    ((contDiffOn_chartQ (n := n) (M := M) x₀).continuousOn.mono hCT)
  set Λ' : ℝ := max Λ 0 with hΛ'
  have hΛ'0 : 0 ≤ Λ' := le_max_right _ _
  set ε : ℝ := δ / ((D + 1) * (Λ' + 1)) with hε
  have hR : 0 < (D + 1) * (Λ' + 1) := by positivity
  have hε0 : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 (by positivity)
  have hev1 : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) ≤ δ₀ :=
    ((tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 δ₀ hδ₀).mono fun j hj ↦ hj.le
  obtain ⟨j, hj1, hj2, hj3⟩ := (hev1.and (((tendsto_order.1 T1).2 _ hε0).and
    ((tendsto_order.1 T2).2 _ hε0))).exists
  set g := mollify j (chartPush (n := n) x₀ f) with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_mollify (hf2.locallyIntegrable one_le_two) j
  have hgz : ∀ a ∉ cthickening δ₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K), g a = 0 := fun a ha ↦
    mollify_eq_zero (fun y hy ↦ chartPush_eq_zero hfK hy) j fun h ↦ ha (cthickening_mono hj1 _ h)
  obtain ⟨hws, hwt⟩ := chartLift_contMDiff_of_compact x₀ hgs hC hCT hgz
  have hSc : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ''
      cthickening δ₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K)) :=
    hC.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hCT)
  have hwc : HasCompactSupport (chartLift x₀ g) := hSc.of_isClosed_subset (isClosed_tsupport _) hwt
  have hwΩ : tsupport (chartLift x₀ g) ⊆ Ω := hwt.trans hCΩ
  have hwv : ∀ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
      chartLift x₀ g ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = g y := fun y hy ↦ by
    have hz : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
    rw [chartLift_of_mem _ hz, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy]
  have hfK' : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ''
      cthickening δ₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀) '' K) := fun z hz ↦
    ⟨_, self_subset_cthickening _ (mem_image_of_mem _ hz),
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv (hKs' hz)⟩
  have hfm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_vanishing_open hΩ hf.aestronglyMeasurable hKΩ hfK
  have hm1 : AEMeasurable (fun x ↦ ‖chartLift x₀ g x - f x‖ₑ ^ 2) μ :=
    ((hws.continuous.aestronglyMeasurable.sub hfm).enorm).pow_const 2
  have hgr : CMDiff 1 (T% (rgrad (E := 𝔼 n) (chartLift x₀ g))) :=
    (cmdiff_infty_rgrad hws).of_le (by simp)
  have hn2 : Continuous fun x ↦ ‖rgrad (E := 𝔼 n) (chartLift x₀ g) x‖ ^ 2 :=
    (continuous_inner_sections hgr hgr).congr fun z ↦ real_inner_self_eq_norm_sq _
  have hpair : AEStronglyMeasurable (fun x ↦ ⟪rgrad (E := 𝔼 n) (chartLift x₀ g) x, W x⟫) μ :=
    ((hW _ (isTestFieldOn_rgrad hws hwc hwΩ)).1.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hWn : AEStronglyMeasurable (fun x ↦ ‖W x‖ ^ 2) μ :=
    aestronglyMeasurable_of_vanishing_open hΩ hW2.1 hKΩ (fun z hz ↦ by simp [hWK z hz])
  have hm : AEStronglyMeasurable
      (fun x ↦ ‖rgrad (E := 𝔼 n) (chartLift x₀ g) x - W x‖ ^ 2) μ := by
    have e : (fun x ↦ ‖rgrad (E := 𝔼 n) (chartLift x₀ g) x - W x‖ ^ 2) = fun x ↦
        ‖rgrad (E := 𝔼 n) (chartLift x₀ g) x‖ ^ 2 -
          2 * ⟪rgrad (E := 𝔼 n) (chartLift x₀ g) x, W x⟫ + ‖W x‖ ^ 2 := by
      funext x; exact norm_sub_sq_real _ _
    rw [e]
    exact (hn2.aestronglyMeasurable.sub (hpair.const_mul 2)).add hWn
  have hHm : AEMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) (chartLift x₀ g) x - W x‖ₑ ^ 2) μ := by
    simp_rw [enorm_sq_eq_ofReal]; exact hm.aemeasurable.ennreal_ofReal
  refine ⟨chartLift x₀ g, hws, hwc, hwΩ, ?_, ?_, hm1, hHm⟩
  · -- values
    calc ∫⁻ x, ‖chartLift x₀ g x - f x‖ₑ ^ 2 ∂μ
        ≤ ENNReal.ofReal D * ∫⁻ y, ‖g y - chartPush x₀ f y‖ₑ ^ 2 :=
          hD (H := fun x ↦ ‖chartLift x₀ g x - f x‖ₑ ^ 2)
            (F := fun y ↦ ‖g y - chartPush x₀ f y‖ₑ ^ 2)
            hm1
            (fun z hz ↦ by
              rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hwt h)),
                hfK z fun h ↦ hz (hfK' h)]
              simp)
            (fun y hy ↦ le_of_eq (by
              simp only [hwv y (hCT hy), chartPush_of_mem f (hCT hy)]))
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal ε := by gcongr
      _ ≤ ENNReal.ofReal δ := ofReal_mul_le_ofReal (by nlinarith [mul_nonneg hD0 hΛ'0, hD0, hΛ'0])
          hD0 hR hδ hε
  · calc ∫⁻ x, ‖rgrad (E := 𝔼 n) (chartLift x₀ g) x - W x‖ₑ ^ 2 ∂μ
        ≤ ENNReal.ofReal D * ∫⁻ y, ENNReal.ofReal Λ' * ‖gradient g y - chartCoGrad x₀ W y‖ₑ ^ 2 :=
          hD (H := fun x ↦ ‖rgrad (E := 𝔼 n) (chartLift x₀ g) x - W x‖ₑ ^ 2)
            (F := fun y ↦ ENNReal.ofReal Λ' * ‖gradient g y - chartCoGrad x₀ W y‖ₑ ^ 2) hHm
            (fun z hz ↦ by
              rw [PDE.rgrad_eq_zero_of_notMem_tsupport (fun h ↦ hz (hwt h)),
                hWK z fun h ↦ hz (hfK' h)]
              simp)
            (fun y hy ↦ by
              have hy' := hCT hy
              have e1 : chartCoGrad x₀ (fun x ↦ rgrad (E := 𝔼 n) (chartLift x₀ g) x - W x) y =
                  gradient g y - chartCoGrad x₀ W y := by
                rw [chartCoGrad_sub, chartCoGrad_rgrad hy' ((hws _).mdifferentiableAt (by simp))]
                congr 1
                have hev : (chartLift x₀ g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) =ᶠ[𝓝 y] g := by
                  filter_upwards [hT.mem_nhds hy'] with y' hy'' using hwv y' hy''
                simp only [gradient, hev.fderiv_eq]
              have e2 := inner_eq_chartQ (x₀ := x₀)
                (fun x ↦ rgrad (E := 𝔼 n) (chartLift x₀ g) x - W x)
                (fun x ↦ rgrad (E := 𝔼 n) (chartLift x₀ g) x - W x) hy'
              rw [real_inner_self_eq_norm_sq, e1] at e2
              have hle : ⟪chartQ x₀ y (gradient g y - chartCoGrad x₀ W y),
                  gradient g y - chartCoGrad x₀ W y⟫ ≤
                    Λ' * ‖gradient g y - chartCoGrad x₀ W y‖ ^ 2 := by
                refine (real_inner_le_norm _ _).trans ?_
                calc ‖chartQ x₀ y (gradient g y - chartCoGrad x₀ W y)‖ *
                      ‖gradient g y - chartCoGrad x₀ W y‖
                    ≤ (Λ' * ‖gradient g y - chartCoGrad x₀ W y‖) *
                        ‖gradient g y - chartCoGrad x₀ W y‖ := by
                      gcongr
                      exact ((chartQ x₀ y).le_opNorm _).trans
                        (mul_le_mul_of_nonneg_right ((hΛ y hy).trans (le_max_left _ _))
                          (norm_nonneg _))
                  _ = _ := by ring
              have h3 : ‖rgrad (E := 𝔼 n) (chartLift x₀ g) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) -
                  W ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)‖ₑ ^ 2 ≤
                    ENNReal.ofReal Λ' * ‖gradient g y - chartCoGrad x₀ W y‖ₑ ^ 2 := by
                rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul hΛ'0]
                exact ENNReal.ofReal_le_ofReal (e2.trans_le hle)
              exact h3)
      _ = ENNReal.ofReal D * (ENNReal.ofReal Λ' *
            ∫⁻ y, ‖gradient g y - chartCoGrad x₀ W y‖ₑ ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal Λ' * ENNReal.ofReal ε) := by gcongr
      _ ≤ ENNReal.ofReal δ := const_mul_le_ofReal hD0 hΛ'0 hδ

end RicciGeometry
