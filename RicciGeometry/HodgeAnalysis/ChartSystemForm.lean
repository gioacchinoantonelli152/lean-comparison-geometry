module

public import RicciGeometry.HodgeAnalysis.ChartSystemFrame

/-!
# The test forms `φ_{ψ,J} = (ψ ∘ φ) · e^J`

For `x₀`, an increasing multi-index `J` and `ψ : 𝔼 n → ℝ` with compact support in the chart target
`T`, the form `chartTestForm x₀ J ψ` is `ψ(φ z) · e^J(z)` on the chart domain and `0` elsewhere,
where `e^J = θ^{J_1} ∧ … ∧ θ^{J_p}` is the dual coframe of the orthonormal frame `e = orthoFrame x₀`
(written in coordinates as a Gram determinant, `epsHat`).  It is smooth and compactly supported
(`isSmoothForm_chartTestForm`, `hasCompactSupportForm_chartTestForm`) and has components
`chartComp K (φ_{ψ,J}) = δ_{JK} ψ` on `T` (`chartComp_chartTestForm`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

open IntermediateCurvature (chartMetric chartFrame)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-! ### A smoothness criterion for forms supported in one chart -/

/-- A form that vanishes off the chart image `Ψ(S)` of a compact `S ⊆ T` and whose representative
in the chart at `x₀` is smooth on `T` is smooth. -/
theorem isSmoothForm_of_chart_support {p : ℕ} (om : Form (𝔼 n) M p) (x₀ : M) {S : Set (𝔼 n)}
    (hS : IsCompact S) (hST : S ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (h0 : ∀ z : M, z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' S → om z = 0)
    (h : ContDiffOn ℝ ∞ (chartRep om x₀) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    IsSmoothForm om := by
  intro x' y' hy'
  refine ContDiffAt.contDiffWithinAt ?_
  have hC : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' S) :=
    hS.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hST)
  by_cases hz : (extChartAt 𝓘(ℝ, 𝔼 n) x').symm y' ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' S
  · have hsrc : (extChartAt 𝓘(ℝ, 𝔼 n) x').symm y' ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by
      obtain ⟨s, hs, hs'⟩ := hz
      rw [← hs']
      exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target (hST hs)
    set N : Set (𝔼 n) := (extChartAt 𝓘(ℝ, 𝔼 n) x').target ∩
      (extChartAt 𝓘(ℝ, 𝔼 n) x').symm ⁻¹' (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source with hN
    have hNo : IsOpen N :=
      (continuousOn_extChartAt_symm x').isOpen_inter_preimage (isOpen_extChartAt_target x')
        (isOpen_extChartAt_source x₀)
    have hyN : y' ∈ N := ⟨hy', hsrc⟩
    have hτ : ∀ y ∈ N, ContDiffAt ℝ ∞
        (extChartAt 𝓘(ℝ, 𝔼 n) x₀ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x').symm) y := fun y hy ↦
      contDiffAt_chartTrans x' x₀ hy.1 hy.2
    have hF : ContDiffOn ℝ ∞ (fun y ↦ chartRep om x₀
        (extChartAt 𝓘(ℝ, 𝔼 n) x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x').symm y))) N := fun y hy ↦
      (((h.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
        ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hy.2))).comp (g := chartRep om x₀) y (hτ y hy))).contDiffWithinAt
    have hG : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ ∘
        (extChartAt 𝓘(ℝ, 𝔼 n) x').symm) y) N := fun y hy ↦
      ((hτ y hy).fderiv_right (by simp)).contDiffWithinAt
    have hon := contDiffOn_compCLM hF hG
    refine (hon.contDiffAt (hNo.mem_nhds hyN)).congr_of_eventuallyEq ?_
    filter_upwards [hNo.mem_nhds hyN] with y hy
    exact chartRep_transition om x' x₀ hy.1 hy.2
  · set N : Set (𝔼 n) := (extChartAt 𝓘(ℝ, 𝔼 n) x').target ∩
      (extChartAt 𝓘(ℝ, 𝔼 n) x').symm ⁻¹' ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' S)ᶜ with hN
    have hNo : IsOpen N :=
      (continuousOn_extChartAt_symm x').isOpen_inter_preimage (isOpen_extChartAt_target x')
        hC.isClosed.isOpen_compl
    have hyN : y' ∈ N := ⟨hy', hz⟩
    have : chartRep om x' =ᶠ[𝓝 y'] fun _ ↦ (0 : (𝔼 n) [⋀^Fin p]→L[ℝ] ℝ) := by
      filter_upwards [hNo.mem_nhds hyN] with y hy
      unfold chartRep
      rw [h0 _ hy.2]
      ext m
      rfl
    exact contDiffAt_const.congr_of_eventuallyEq this

/-! ### The dual coframe in coordinates -/

variable (x₀ : M) {p : ℕ}

/-- `u ↦ (g_y(a_{J_a}(y), u))_a`. -/
def thetaCLM (J : Set.powersetCard (Fin n) p) (y : 𝔼 n) : (𝔼 n) →L[ℝ] (Fin p → ℝ) :=
  ContinuousLinearMap.pi fun a ↦ chartMetric x₀ y (coordFrame x₀ (emb J a) y)

/-- The coordinate expression `θ^{J_1} ∧ … ∧ θ^{J_p}` of the dual coframe, `θ^k = g(a_k, ·)`:
`(u_1, …, u_p) ↦ det (g_y(a_{J_a}(y), u_b))_{b,a}`. -/
def epsHat (J : Set.powersetCard (Fin n) p) (y : 𝔼 n) : (𝔼 n) [⋀^Fin p]→L[ℝ] ℝ :=
  (detCAM p).compContinuousLinearMap (thetaCLM x₀ J y)

theorem contDiffOn_epsHat (J : Set.powersetCard (Fin n) p) :
    ContDiffOn ℝ ∞ (epsHat x₀ J) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
  have hθ : ContDiffOn ℝ ∞ (thetaCLM x₀ J) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
    rw [contDiffOn_clm_apply]
    intro u
    refine contDiffOn_pi.2 fun a ↦ ?_
    exact ((IntermediateCurvature.contDiffOn_chartMetric x₀).clm_apply
      (contDiffOn_coordFrame x₀ (emb J a))).clm_apply contDiffOn_const
  exact contDiffOn_compCLM contDiffOn_const hθ

theorem epsHat_frame {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (J K : Set.powersetCard (Fin n) p) :
    epsHat x₀ J y (frameTuple x₀ K y) = if J = K then 1 else 0 := by
  rw [← det_frame_delta J K]
  show detCAM p (fun b ↦ thetaCLM x₀ J y (frameTuple x₀ K y b)) = _
  rw [detCAM_apply]
  congr 1
  ext b a
  simp only [Matrix.of_apply, thetaCLM, ContinuousLinearMap.pi_apply, frameTuple]
  rw [chartMetric_coordFrame x₀ hy]

/-! ### The test form -/

/-- The coordinate coframe form `e^J` at `z`, pulled back through the chart. -/
def epsForm (J : Set.powersetCard (Fin n) p) (z : M) : FormAt (𝔼 n) p z :=
  (epsHat x₀ J (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀) z :
      TangentSpace 𝓘(ℝ, 𝔼 n) z →L[ℝ] 𝔼 n)

open Classical in
/-- **The test form** `φ_{ψ,J} = (ψ ∘ φ) · e^J` on the chart domain, `0` elsewhere. -/
def chartTestForm (J : Set.powersetCard (Fin n) p) (ψ : (𝔼 n) → ℝ) : Form (𝔼 n) M p := fun z ↦
  if z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source then ψ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z) • epsForm x₀ J z
  else 0

theorem mfderiv_ext_chartFrame {z : M} (hz : z ∈ (chartAt (𝔼 n) x₀).source) (u : 𝔼 n) :
    (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀) z :
      TangentSpace 𝓘(ℝ, 𝔼 n) z →L[ℝ] 𝔼 n) (chartFrame (E := 𝔼 n) x₀ z u) = u := by
  rw [mfderiv_extChartAt_eq_tcc hz]
  exact IntermediateCurvature.tangentCoordChange_chartFrame hz u

theorem epsForm_frame (J K : Set.powersetCard (Fin n) p) {z : M}
    (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) :
    epsForm x₀ J z (fun l ↦ orthoFrame x₀ (emb K l) z) = if J = K then 1 else 0 := by
  have hz' : z ∈ (chartAt (𝔼 n) x₀).source := by rwa [extChartAt_source] at hz
  have hy := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hz
  rw [← epsHat_frame x₀ hy J K]
  show epsHat x₀ J _ (fun l ↦ mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀) z
    (orthoFrame x₀ (emb K l) z)) = _
  congr 1
  funext l
  exact mfderiv_ext_chartFrame x₀ hz' _

theorem chartTestForm_frame (J K : Set.powersetCard (Fin n) p) (ψ : (𝔼 n) → ℝ) {z : M}
    (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) :
    chartTestForm x₀ J ψ z (fun l ↦ orthoFrame x₀ (emb K l) z) =
      ψ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z) * (if J = K then 1 else 0) := by
  unfold chartTestForm
  rw [if_pos hz, ContinuousAlternatingMap.smul_apply, smul_eq_mul, epsForm_frame x₀ J K hz]

theorem chartComp_chartTestForm (J K : Set.powersetCard (Fin n) p) (ψ : (𝔼 n) → ℝ) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    chartComp x₀ K (chartTestForm x₀ J ψ) y = ψ y * (if J = K then 1 else 0) := by
  unfold chartComp
  rw [chartTestForm_frame x₀ J K ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy),
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy]

theorem chartRep_chartTestForm (J : Set.powersetCard (Fin n) p) (ψ : (𝔼 n) → ℝ) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    chartRep (chartTestForm x₀ J ψ) x₀ y = ψ y • epsHat x₀ J y := by
  have hz := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  have hz' : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source :=
    IntermediateCurvature.symm_mem_chart_source hy
  have hφ := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy
  have e1 : epsHat x₀ J (extChartAt 𝓘(ℝ, 𝔼 n) x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) =
      epsHat x₀ J y := by rw [hφ]
  ext m
  have e2 : epsForm x₀ J ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
      (fun l ↦ mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y (m l)) =
      epsHat x₀ J y m := by
    show epsHat x₀ J (extChartAt 𝓘(ℝ, 𝔼 n) x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (fun l ↦ mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀)
        ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y (m l))) = _
    rw [e1]
    congr 1
    funext l
    rw [mfderiv_symm_eq_chartFrame_of_target hy]
    exact mfderiv_ext_chartFrame x₀ hz' _
  show chartTestForm x₀ J ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
    (fun l ↦ mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y (m l)) = _
  unfold chartTestForm
  rw [if_pos hz, ContinuousAlternatingMap.smul_apply, e2, hφ]
  rfl

theorem chartTestForm_eq_zero (J : Set.powersetCard (Fin n) p) {ψ : (𝔼 n) → ℝ}
    (hψ : ∀ y, y ∉ tsupport ψ → ψ y = 0) {z : M}
    (hz : z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' tsupport ψ) : chartTestForm x₀ J ψ z = 0 := by
  unfold chartTestForm
  split_ifs with hs
  · have : ψ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z) = 0 := by
      refine hψ _ fun h ↦ hz ⟨_, h, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hs⟩
    rw [this, zero_smul]
  · rfl

/-- **The test form is smooth.** -/
theorem isSmoothForm_chartTestForm (J : Set.powersetCard (Fin n) p) {ψ : (𝔼 n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    IsSmoothForm (chartTestForm x₀ J ψ) := by
  refine isSmoothForm_of_chart_support _ x₀ hc hT
    (fun z hz ↦ chartTestForm_eq_zero x₀ J (fun y hy ↦ image_eq_zero_of_notMem_tsupport hy) hz) ?_
  exact ((hψ.contDiffOn).smul (contDiffOn_epsHat x₀ J)).congr fun y hy ↦
    chartRep_chartTestForm x₀ J ψ hy

/-- **The test form has compact support.** -/
theorem hasCompactSupportForm_chartTestForm (J : Set.powersetCard (Fin n) p) {ψ : (𝔼 n) → ℝ}
    (hc : HasCompactSupport ψ) (hT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    HasCompactSupportForm (chartTestForm x₀ J ψ) :=
  ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' tsupport ψ,
    hc.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hT),
    fun z hz ↦ chartTestForm_eq_zero x₀ J (fun y hy ↦ image_eq_zero_of_notMem_tsupport hy) hz⟩

end RicciGeometry
