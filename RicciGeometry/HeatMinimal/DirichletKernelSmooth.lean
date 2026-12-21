module

public import RicciGeometry.HeatMinimal.DirichletKernelHeat
public import RicciGeometry.HeatMinimal.KernelVectorEval

/-!
# The Dirichlet heat kernel: smoothness and initial values

* `hmSGRep_smooth`, `hmHeatKerE_smooth`: `(x,t) ↦ (P_t g)~(x)` is smooth on `U × (0,∞)` and the
  kernel is smooth on `(U × U) × (0,∞)` (composition of the smooth kernel vectors, the smooth
  operator semigroup and the inner product);
* `hmSGRep_initial`: for a test function `φ` on `U`, `(P_t φ)~ → φ` locally uniformly on `U` as
  `t → 0⁺` (`P_t φ - φ = G^N (P_t - 1)(1-Δ)^N φ` and the evaluation bound `hmEval_bound_pointwise`);
* `hmHeatKerE_initial`: `∫ p(x,y,t) φ(x) dμ(x) → φ(y)` for `y ∈ U`.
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
  {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}

/-! ### Joint smoothness -/

/-- `q ↦ ⟪f₁ q, T q (f₂ q)⟫` is smooth when `f₁, f₂` (Hilbert valued) and `T` (operator valued)
are. -/
theorem hm_contMDiffOn_inner_apply {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N] {IN : ModelWithCorners ℝ EN HN}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : Set N} {f₁ f₂ : N → H}
    {T : N → H →L[ℝ] H} (h₁ : ContMDiffOn IN 𝓘(ℝ, H) ∞ f₁ s)
    (hT : ContMDiffOn IN 𝓘(ℝ, H →L[ℝ] H) ∞ T s) (h₂ : ContMDiffOn IN 𝓘(ℝ, H) ∞ f₂ s) :
    ContMDiffOn IN 𝓘(ℝ) ∞ (fun q ↦ ⟪f₁ q, T q (f₂ q)⟫) s := by
  have hF : ContDiff ℝ ∞ (fun z : H × ((H →L[ℝ] H) × H) ↦ ⟪z.1, z.2.1 z.2.2⟫) :=
    contDiff_fst.inner ℝ (contDiff_snd.fst.clm_apply contDiff_snd.snd)
  exact hF.contMDiff.comp_contMDiffOn (h₁.prodMk_space (hT.prodMk_space h₂))

/-- The shifted semigroup `τ ↦ P_{τ - c}` is smooth on `(c, ∞)`. -/
theorem hmSG_shift_contDiffOn (E : HmEig hμ hU) (c : ℝ) :
    ContDiffOn ℝ ∞ (fun τ : ℝ ↦ hmSG E.b E.hl (τ - c)) (Ioi c) :=
  (hmSG_contDiffOn E.b E.hl).comp (contDiff_id.sub contDiff_const).contDiffOn
    fun τ hτ ↦ by simp only [mem_Ioi] at hτ ⊢; linarith

section Smooth

variable [SigmaCompactSpace M]

/-- **`(P_s g)~(x)` is jointly smooth on `U × (0,∞)`.** -/
theorem hmSGRep_smooth (E : HmEig hμ hU) (g : HmL2 μ U) :
    ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ hmSGRep E q.2 g q.1)
      (U ×ˢ Ioi 0) := by
  intro q hq
  have hq2 : 0 < q.2 := hq.2
  set a := q.2 / 2 with ha_def
  have ha : 0 < a := by linarith
  set W : Set (M × ℝ) := U ×ˢ Ioi a
  have hWo : IsOpen W := hU.prod isOpen_Ioi
  have hqW : q ∈ W := ⟨hq.1, by show a < q.2; linarith⟩
  have hsm : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ ↦ ⟪hmKer E a p.1, hmSG E.b E.hl (p.2 - a) g⟫) W := by
    refine hm_contMDiffOn_inner_apply (f₂ := fun _ ↦ g) ?_ ?_ contMDiffOn_const
    · exact (hmKer_contMDiffOn E ha).comp contMDiff_fst.contMDiffOn fun p hp ↦ hp.1
    · exact (hmSG_shift_contDiffOn E a).contMDiffOn.comp contMDiff_snd.contMDiffOn
        fun p hp ↦ hp.2
  refine ((hsm.contMDiffAt (hWo.mem_nhds hqW)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hWo.mem_nhds hqW] with p hp
  have hp2 : a < p.2 := hp.2
  show hmSGRep E p.2 g p.1 = _
  rw [hmKer_inner E ha hp.1, ← hmSGRep_add_time E ha (by linarith) g hp.1,
    show a + (p.2 - a) = p.2 by ring]

/-- **Joint smoothness of the Dirichlet kernel** on `(U × U) × (0,∞)`. -/
theorem hmHeatKerE_smooth (E : HmEig hμ hU) :
    ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ hmHeatKerE E q.1.1 q.1.2 q.2) ((U ×ˢ U) ×ˢ Ioi 0) := by
  intro q hq
  have hq2 : 0 < q.2 := hq.2
  set a := q.2 / 4 with ha_def
  have ha : 0 < a := by linarith
  set W : Set ((M × M) × ℝ) := (U ×ˢ U) ×ˢ Ioi (2 * a)
  have hWo : IsOpen W := (hU.prod hU).prod isOpen_Ioi
  have hqW : q ∈ W := ⟨hq.1, by show 2 * a < q.2; linarith⟩
  have hsm : ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : (M × M) × ℝ ↦
        ⟪hmKer E a p.1.1, hmSG E.b E.hl (p.2 - 2 * a) (hmKer E a p.1.2)⟫) W := by
    refine hm_contMDiffOn_inner_apply ?_ ?_ ?_
    · exact (hmKer_contMDiffOn E ha).comp (contMDiff_fst.comp contMDiff_fst).contMDiffOn
        fun p hp ↦ hp.1.1
    · exact (hmSG_shift_contDiffOn E (2 * a)).contMDiffOn.comp contMDiff_snd.contMDiffOn
        fun p hp ↦ hp.2
    · exact (hmKer_contMDiffOn E ha).comp (contMDiff_snd.comp contMDiff_fst).contMDiffOn
        fun p hp ↦ hp.1.2
  refine ((hsm.contMDiffAt (hWo.mem_nhds hqW)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hWo.mem_nhds hqW] with p hp
  exact hmHeatKerE_eq_inner_sg E ha hp.2 _ _

end Smooth

/-! ### Initial values -/

/-- `(1 - Δ)^N φ` as a test function. -/
def hmOneSubLap (N : ℕ) (φ : HmTest hμ U) : HmTest hμ U :=
  (fun ψ ↦ ψ - hmLapTest ψ)^[N] φ

theorem hmRes_pow_oneSubLap [SigmaCompactSpace M] (hU : IsOpen U) (N : ℕ) (φ : HmTest hμ U) :
    ((hmRes hμ hU) ^ N) (hmToL2 hμ U (hmOneSubLap N φ)) = hmToL2 hμ U φ := by
  induction N with
  | zero => simp [hmOneSubLap]
  | succ N ih =>
    rw [hmOneSubLap, Function.iterate_succ_apply', pow_succ, mul_apply_eq_comp,
      hmRes_lapTest hU]
    exact ih

/-- The semigroup commutes with the resolvent. -/
theorem hmSG_commute_res (E : HmEig hμ hU) (t : ℝ) :
    Commute (hmSG E.b E.hl t) (hmRes hμ hU) := by
  rw [E.hmRes_eq_diag]
  refine ContinuousLinearMap.ext fun v ↦ E.b.repr.injective (lp.ext (funext fun i ↦ ?_))
  simp only [mul_apply_eq_comp, hmSG, hmDiag_repr]
  ring

section Initial

variable [SigmaCompactSpace M]

/-- `P_t φ - φ = G^N (P_t - 1) (1 - Δ)^N φ`. -/
theorem hmSG_sub_test (E : HmEig hμ hU) (t : ℝ) (N : ℕ) (φ : HmTest hμ U) :
    hmSG E.b E.hl t (hmToL2 hμ U φ) - hmToL2 hμ U φ =
      ((hmRes hμ hU) ^ N) (hmSG E.b E.hl t (hmToL2 hμ U (hmOneSubLap N φ)) -
        hmToL2 hμ U (hmOneSubLap N φ)) := by
  have hc := (hmSG_commute_res E t).pow_right N
  rw [map_sub, ← hmRes_pow_oneSubLap hU N φ]
  congr 1
  exact (congrArg (fun T : HmL2 μ U →L[ℝ] HmL2 μ U ↦ T (hmToL2 hμ U (hmOneSubLap N φ))) hc)

/-- **Initial value of `(P_t φ)~` for a test function `φ`**: locally uniform convergence to `φ`
on `U` as `t → 0⁺`. -/
theorem hmSGRep_initial (E : HmEig hμ hU) (φ : HmTest hμ U) :
    TendstoLocallyUniformlyOn (fun t x ↦ hmSGRep E t (hmToL2 hμ U φ) x) (φ : M → ℝ)
      (𝓝[>] 0) U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨r, hr, hrΩ⟩ := hm_exists_ball (n := n) hU hx
  have hKT : closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target :=
    hrΩ.trans inter_subset_left
  obtain ⟨N, C, hC0, hC⟩ := hmEval_bound_pointwise hμ x (half_pos hr) (half_lt_self hr) hKT
  set h := hmToL2 hμ U (hmOneSubLap N φ)
  set T : Set M := (extChartAt 𝓘(ℝ, 𝔼 n) x).source ∩
    (extChartAt 𝓘(ℝ, 𝔼 n) x) ⁻¹' ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) (r / 2)
  have hT : T ∈ 𝓝 x := inter_mem (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) x).preimage_mem_nhds
      (ball_mem_nhds _ (half_pos hr)))
  refine ⟨T, mem_nhdsWithin_of_mem_nhds hT, ?_⟩
  have hlim : Tendsto (fun t ↦ C * ‖hmSG E.b E.hl t h - h‖) (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 (hmSG_tendsto_id E.b E.hl h)).const_mul C)
    simpa using this
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hlim).2 ε hε] with t ht htε
  intro z hz
  have ht' : 0 < t := ht
  obtain ⟨hs, hae⟩ := hmSGRep_spec E ht' (hmToL2 hμ U φ)
  set v : M → ℝ := fun z ↦ hmSGRep E t (hmToL2 hμ U φ) z - (φ : M → ℝ) z
  have hv : v =ᵐ[μ.restrict U] ⇑(((hmRes hμ hU) ^ N) (hmSG E.b E.hl t h - h)) := by
    rw [← hmSG_sub_test E t N φ]
    filter_upwards [hae, hmToL2_ae φ, Lp.coeFn_sub (hmSG E.b E.hl t (hmToL2 hμ U φ))
      (hmToL2 hμ U φ)] with w h1 h2 h3
    rw [h3, Pi.sub_apply, ← h1, h2]
  have hvc : ContinuousOn v U := hs.continuousOn.sub (hmFn_continuous φ).continuousOn
  have hBU : ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) (r / 2) ⊆ chartΩ (n := n) x U :=
    (ball_subset_ball (half_lt_self hr).le).trans (ball_subset_closedBall.trans hrΩ)
  have hcont : ContinuousOn (fun y ↦ v ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y))
      (ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) (r / 2)) :=
    hvc.comp ((continuousOn_extChartAt_symm x).mono (hBU.trans inter_subset_left))
      fun y hy ↦ (hBU hy).2
  have hb := hC U hU hrΩ N le_rfl _ v hv hcont _ hz.2
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x).left_inv hz.1] at hb
  rw [Real.dist_eq, abs_sub_comm]
  exact hb.trans_lt htε

/-- **Initial condition of the Dirichlet kernel** against test functions on `U`. -/
theorem hmHeatKerE_initial (E : HmEig hμ hU) {y : M} (hy : y ∈ U) {φ : M → ℝ}
    (hφ : IsTestFnOn (𝔼 n) U φ) :
    Tendsto (fun t ↦ ∫ x, hmHeatKerE E x y t * φ x ∂μ) (𝓝[>] 0) (𝓝 (φ y)) := by
  set ψ : HmTest hμ U := (⟨φ, hφ⟩ : mTestSubmodule (𝔼 n) U)
  have hlim := (hmSGRep_initial E ψ).tendsto_at hy
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have e1 : ∫ x, hmHeatKerE E x y t * φ x ∂μ =
      ∫ x in U, hmHeatKerE E x y t * (ψ : M → ℝ) x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hφ.2.2 h'), mul_zero]).symm
  rw [e1, ← hm_inner_toL2_eq _ (hmHeatKerE_ae E ht' y) ψ, hmKer_inner E ht' hy]

end Initial

end RicciGeometry
