module

public import IntermediateCurvature.Geometry.ChristoffelLC
public import IntermediateCurvature.Geometry.NormalNbhd

/-!
# The Gauss lemma (G6)

Let `M` be a Hausdorff Riemannian manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional),
`p : M`, and write `dExp p u = mfderiv (exp_p) u : T_pM → T_{exp_p u}M` for the derivative of the
exponential map at `u ∈ T_pM ≅ E`.

Main results:
* `contMDiffOn_expMap_smul`: **joint smoothness** of `(q, t) ↦ exp(t • q)` on the open set
  `{(q, t) | t ∈ dom γ_q} ⊆ TM × ℝ`; `contDiffAt_chart_expMap_comp` (chart form for smooth families);
* `inner_eq_chartMetric`: the Riemannian inner product at `z` in the chart at `x₀`;
* `inner_dExp_smul_self`: **conservation of energy** along radial geodesics,
  `g(D exp_p(t u)[u], D exp_p(t u)[u]) = g_p(u, u)`;
* `inner_dExp_gauss` (**Gauss lemma**): for `(p, v)` in the domain of `exp` and every `w`,
  `g(D exp_p(v)[v], D exp_p(v)[w]) = g_p(v, w)`;
* `norm_dExp_self`: `‖D exp_p(v)[v]‖ = ‖v‖` (Riemannian norms).

Proof of the Gauss lemma (coordinate route): for `f(s, t) = exp_p(t (v + s w))`, written in a chart
around `f(0, t₀)`, the function `Q(t) = g(∂_s f, ∂_t f)(0, t)` satisfies
`Q'(t) = g(D_t ∂_s f, ∂_t f) = g(D_s ∂_t f, ∂_t f) = ½ ∂_s g(∂_t f, ∂_t f) = g_p(v, w)` (symmetry of
second derivatives, symmetry and metric compatibility of the Christoffel form
`chartMetric_christoffelBilin_compat`, the geodesic equation, and conservation of energy). Hence
`Q(t) = t g_p(v, w)` on the whole (connected) domain, and `Q(1) = g(D exp_p(v)[v], D exp_p(v)[w])`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- Instance shortcuts for nested continuous-linear-map spaces (as in `Geometry/Christoffel`).
local instance instNACGBilinG : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinG : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGTrilinG : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSTrilinG : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### Chart dictionary -/

section Dictionary

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The Riemannian inner product at `z`, written in the preferred chart at `x₀`. -/
lemma inner_eq_chartMetric {x₀ z : M} (hz : z ∈ (chartAt E x₀).source) (X Y : E) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) z) _ X Y =
      chartMetric x₀ (extChartAt 𝓘(ℝ, E) x₀ z) (tangentCoordChange 𝓘(ℝ, E) z x₀ z X)
        (tangentCoordChange 𝓘(ℝ, E) z x₀ z Y) := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have hs : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ z) = z :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv hz'
  rw [chartMetric_apply, hs]
  have hc : ∀ U : E, chartFrame (E := E) x₀ z (tangentCoordChange 𝓘(ℝ, E) z x₀ z U) = U := by
    intro U
    rw [chartFrame, tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source z, hz'⟩, mem_extChartAt_source z⟩,
      tangentCoordChange_self (mem_extChartAt_source z)]
  rw [hc, hc]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The inner product of `T_pM` is the chart metric at the centre of the chart at `p`. -/
lemma inner_eq_chartMetric_self (p : M) (X Y : E) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ X Y = chartMetric p (extChartAt 𝓘(ℝ, E) p p) X Y := by
  rw [inner_eq_chartMetric (mem_chart_source E p),
    tangentCoordChange_self (mem_extChartAt_source p),
    tangentCoordChange_self (mem_extChartAt_source p)]

/-- The velocity of a curve, read in an arbitrary chart `x₀` containing its position. -/
lemma hasDerivAt_chartCurve_of_hasMFDerivAt' {γ : ℝ → M} {t : ℝ} {x₀ : M} {X : E}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (hx : γ t ∈ (chartAt E x₀).source) :
    HasDerivAt (chartCurve E x₀ γ) (tangentCoordChange 𝓘(ℝ, E) (γ t) x₀ (γ t) X) t :=
  hasDerivAt_chartCurve_change h.continuousAt (mem_chart_source E (γ t)) hx
    (hasDerivAt_chartCurve_of_hasMFDerivAt h)

/-- The velocity of a curve in an arbitrary chart, with the position given explicitly. -/
lemma hasDerivAt_chartCurve_of_hasMFDerivAt'' {γ : ℝ → M} {t : ℝ} {x₀ z : M} {X : E}
    (hz : γ t = z) (h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (hx : z ∈ (chartAt E x₀).source) :
    HasDerivAt (chartCurve E x₀ γ) (tangentCoordChange 𝓘(ℝ, E) z x₀ z X) t := by
  subst hz
  exact hasDerivAt_chartCurve_of_hasMFDerivAt' h hx

/-- Derivative of the chart metric along a curve, applied to two curves of vectors. -/
lemma hasDerivAt_chartMetric_curve {x₀ : M} {c X Y : ℝ → E} {c' X' Y' : E} {τ : ℝ}
    (hy : c τ ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (hc : HasDerivAt c c' τ)
    (hX : HasDerivAt X X' τ) (hY : HasDerivAt Y Y' τ) :
    HasDerivAt (fun τ ↦ chartMetric x₀ (c τ) (X τ) (Y τ))
      (chartMetricDeriv x₀ (c τ) c' (X τ) (Y τ) + chartMetric x₀ (c τ) X' (Y τ) +
        chartMetric x₀ (c τ) (X τ) Y') τ := by
  have hG : HasFDerivAt (chartMetric x₀) (chartMetricDeriv x₀ (c τ)) (c τ) :=
    ((contDiffAt_chartMetric hy).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun τ ↦ chartMetric x₀ (c τ)) (chartMetricDeriv x₀ (c τ) c') τ :=
    hG.comp_hasDerivAt τ hc
  have h2 := (h1.clm_apply hX).clm_apply hY
  convert h2 using 1

end Dictionary

/-! ### The derivative of the exponential map -/

section DExp

variable [T2Space M]

/-- The derivative of `exp_p` at `u ∈ T_pM ≅ E`. -/
abbrev dExp (p : M) (u : E) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E ↦ expMap (E := E) p v) u

lemma contMDiffAt_expMap_fiber {p : M} {u : E}
    (hu : (⟨p, u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun v : E ↦ expMap (E := E) p v) u :=
  (contMDiffOn_expMap_fiber p).contMDiffAt ((isOpen_expDomain_fiber p).mem_nhds hu)

lemma hasMFDerivAt_expMap_fiber {p : M} {u : E}
    (hu : (⟨p, u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E ↦ expMap (E := E) p v) u (dExp p u) :=
  ((contMDiffAt_expMap_fiber hu).mdifferentiableAt (by simp)).hasMFDerivAt

/-- Chain rule for a curve `c` in `T_pM` composed with `exp_p`. -/
lemma hasMFDerivAt_expMap_comp {p : M} {c : ℝ → E} {c' u : E} {τ : ℝ}
    (hu : (⟨p, u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M) (hcu : c τ = u)
    (hc : HasDerivAt c c' τ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun τ ↦ expMap (E := E) p (c τ)) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (dExp p u c')) := by
  subst hcu
  have hc' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c τ ((1 : ℝ →L[ℝ] ℝ).smulRight c') :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hc.hasFDerivAt
  have h := (hasMFDerivAt_expMap_fiber hu).comp τ hc'
  refine h.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_)
  change dExp p (c τ) (r • c') = r • dExp p (c τ) c'
  exact map_smul _ r c'

/-- The radial curve `t ↦ exp_p(t u)` is a geodesic on the maximal domain of `γ_{p,u}`. -/
theorem isGeodesicOn_expMap_smul (p : M) (u : E) :
    IsGeodesicOn E (fun t : ℝ ↦ expMap (E := E) p (t • u : E)) (geodesicDomain p u) := by
  intro t ht x₀ hx₀
  have heq : geodesic p u =ᶠ[𝓝 t] fun t : ℝ ↦ expMap (E := E) p (t • u : E) :=
    Filter.eventually_of_mem ((isOpen_geodesicDomain p u).mem_nhds ht)
      fun s hs ↦ (expMap_smul hs).symm
  have hx : geodesic p u t ∈ (chartAt E x₀).source := by rwa [heq.self_of_nhds]
  exact (isGeodesicOn_geodesic p u t ht x₀ hx).congr_of_eventuallyEq heq

/-- Velocity of the radial curve `t ↦ exp_p(t u)`: `D exp_p(t u)[u]`. -/
lemma hasMFDerivAt_expMap_smul {p : M} {u : E} {t : ℝ} (ht : t ∈ geodesicDomain p u) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ expMap (E := E) p (t • u : E)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (dExp p (t • u) u)) :=
  hasMFDerivAt_expMap_comp (smul_mem_expDomain_iff.mpr ht) rfl
    ((hasDerivAt_id t).smul_const u |>.congr_deriv (one_smul ℝ u))

/-! ### Conservation of energy -/

/-- **Conservation of energy along radial geodesics**:
`g(D exp_p(t u)[u], D exp_p(t u)[u]) = g_p(u, u)` for `t` in the maximal domain of `γ_{p,u}`. -/
theorem inner_dExp_smul_self {p : M} {u : E} {t : ℝ} (ht : t ∈ geodesicDomain p u) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • u : E))) _
        (dExp p (t • u) u) (dExp p (t • u) u) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ u u := by
  set D := geodesicDomain p u with hD
  set k : ℝ → ℝ := fun t ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • u : E))) _
    (dExp p (t • u) u) (dExp p (t • u) u) with hk
  set γ : ℝ → M := fun t ↦ expMap (E := E) p (t • u : E) with hγ
  have hderiv : ∀ t₀ ∈ D, HasDerivAt k 0 t₀ := by
    intro t₀ ht₀
    set x₀ := γ t₀ with hx₀
    have hsrc : γ t₀ ∈ (chartAt E x₀).source := mem_chart_source E x₀
    have g := isGeodesicOn_expMap_smul p u t₀ ht₀ x₀ hsrc
    set c := chartCurve E x₀ γ with hc
    -- the chart velocity of `γ` is the coordinate expression of `D exp_p(t u)[u]`
    have hvel : ∀ᶠ t in 𝓝 t₀, γ t ∈ (chartAt E x₀).source ∧ t ∈ D ∧
        deriv c t = tangentCoordChange 𝓘(ℝ, E) (γ t) x₀ (γ t) (dExp p (t • u) u) := by
      filter_upwards [g.1, (isOpen_geodesicDomain p u).mem_nhds ht₀] with t h1 h2
      exact ⟨h1.1, h2, (hasDerivAt_chartCurve_of_hasMFDerivAt'
        (hasMFDerivAt_expMap_smul h2) h1.1).deriv⟩
    have hkK : k =ᶠ[𝓝 t₀] fun t ↦ chartMetric x₀ (c t) (deriv c t) (deriv c t) := by
      filter_upwards [hvel] with t ht
      rw [ht.2.2]
      exact inner_eq_chartMetric ht.1 _ _
    have hK := hasDerivAt_chartMetric_curve (x₀ := x₀) g.chartCurve_mem_target g.hasDerivAt g.2 g.2
    refine (hK.congr_deriv ?_).congr_of_eventuallyEq hkK
    have hy := g.chartCurve_mem_target
    rw [← chartMetric_christoffelBilin_compat hy, ← christoffelBilin_self hy]
    simp only [map_neg, neg_apply]
    rw [chartMetric_symm x₀ (c t₀) (deriv c t₀)]
    ring
  have hk0 : k 0 = @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ u u := by
    simp only [hk]
    rw [zero_smul]
    have h1 : dExp p (0 : E) = ContinuousLinearMap.id ℝ E := mfderiv_expMap_zero p
    rw [h1]
    exact inner_tangentSpace_eq_of_eq (expMap_zero p) u u
  rw [← hk0]
  exact (isOpen_geodesicDomain p u).is_const_of_deriv_eq_zero
    (isGeodesicFrom_geodesic p u).isPreconnected
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) ht (zero_mem_geodesicDomain p u)

/-! ### The Gauss lemma -/

/-- Local form of the Gauss lemma: `t ↦ g(D exp_p(t v)[t w], D exp_p(t v)[v])` has derivative
`g_p(v, w)` on the maximal domain of `γ_{p,v}`. -/
theorem hasDerivAt_inner_dExp_gauss {p : M} {v w : E} {t₀ : ℝ} (ht₀ : t₀ ∈ geodesicDomain p v) :
    HasDerivAt (fun t : ℝ ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • v : E))) _
        (dExp p (t • v) (t • w : E)) (dExp p (t • v) v))
      (@inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ v w) t₀ := by
  set x₀ := expMap (E := E) p (t₀ • v : E) with hx₀
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set L : ℝ × ℝ → E := fun q ↦ q.2 • (v + q.1 • w) with hL
  set F : ℝ × ℝ → E := fun q ↦ φ (expMap (E := E) p (L q)) with hF
  set Ω : Set E := {u : E | (⟨p, u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M} ∩
    (fun u : E ↦ expMap (E := E) p u) ⁻¹' (chartAt E x₀).source with hΩ
  have hΩo : IsOpen Ω := (contMDiffOn_expMap_fiber p).continuousOn.isOpen_inter_preimage
    (isOpen_expDomain_fiber p) (chartAt E x₀).open_source
  have hLs : ContDiff ℝ ∞ L :=
    contDiff_snd.smul (contDiff_const.add (contDiff_fst.smul contDiff_const))
  set U : Set (ℝ × ℝ) := L ⁻¹' Ω with hU
  have hUo : IsOpen U := hΩo.preimage hLs.continuous
  have hL0 : ∀ t : ℝ, L (0, t) = t • v := fun t ↦ by simp [hL]
  have hmem0 : ((0 : ℝ), t₀) ∈ U := by
    show L (0, t₀) ∈ Ω
    rw [hL0]
    exact ⟨smul_mem_expDomain_iff.mpr ht₀, mem_chart_source E x₀⟩
  have hFs : ∀ q ∈ U, ContDiffAt ℝ ∞ F q := by
    intro q hq
    have h1 := contMDiffAt_expMap_fiber hq.1
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (expMap (E := E) p (L q)) :=
      contMDiffAt_extChartAt' hq.2
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ L q :=
      contMDiffAt_iff_contDiffAt.mpr hLs.contDiffAt
    exact contMDiffAt_iff_contDiffAt.mp ((h2.comp _ h1).comp q h3)
  have hFd : ∀ q ∈ U, HasFDerivAt F (fderiv ℝ F q) q := fun q hq ↦
    ((hFs q hq).differentiableAt (by simp)).hasFDerivAt
  set e₁ : ℝ × ℝ := (1, 0) with he₁
  set e₂ : ℝ × ℝ := (0, 1) with he₂
  have hline1 : ∀ s t : ℝ, HasDerivAt (fun s : ℝ ↦ ((s, t) : ℝ × ℝ)) e₁ s := fun s t ↦
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hline2 : ∀ s t : ℝ, HasDerivAt (fun t : ℝ ↦ ((s, t) : ℝ × ℝ)) e₂ t := fun s t ↦
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hF0 := hFs _ hmem0
  set D2 := fderiv ℝ (fderiv ℝ F) ((0 : ℝ), t₀) with hD2
  have hDF : HasFDerivAt (fderiv ℝ F) D2 ((0 : ℝ), t₀) :=
    ((hF0.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsym : D2 e₁ e₂ = D2 e₂ e₁ :=
    hF0.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) e₁ e₂
  -- abbreviations at the base point
  set A := fderiv ℝ F ((0 : ℝ), t₀) e₁ with hA
  set B := fderiv ℝ F ((0 : ℝ), t₀) e₂ with hB
  set y := F ((0 : ℝ), t₀) with hy
  have hyt : y ∈ φ.target := φ.map_source (by rw [extChartAt_source]; exact hmem0.2)
  -- derivatives along `t ↦ (0, t)`
  have hcF : HasDerivAt (fun t ↦ F ((0 : ℝ), t)) B t₀ := by
    have := (hFd _ hmem0).comp_hasDerivAt t₀ (hline2 0 t₀)
    exact this
  have hAt : HasDerivAt (fun t ↦ fderiv ℝ F ((0 : ℝ), t) e₁) (D2 e₂ e₁) t₀ := by
    have := (hDF.comp_hasDerivAt t₀ (hline2 0 t₀)).clm_apply (hasDerivAt_const t₀ e₁)
    simpa using this
  have hBt : HasDerivAt (fun t ↦ fderiv ℝ F ((0 : ℝ), t) e₂) (D2 e₂ e₂) t₀ := by
    have := (hDF.comp_hasDerivAt t₀ (hline2 0 t₀)).clm_apply (hasDerivAt_const t₀ e₂)
    simpa using this
  -- derivatives along `s ↦ (s, t₀)`
  have hcF1 : HasDerivAt (fun s ↦ F (s, t₀)) A 0 := by
    have := (hFd _ hmem0).comp_hasDerivAt (0 : ℝ) (hline1 0 t₀)
    exact this
  have hBs : HasDerivAt (fun s ↦ fderiv ℝ F (s, t₀) e₂) (D2 e₁ e₂) 0 := by
    have := (hDF.comp_hasDerivAt (0 : ℝ) (hline1 0 t₀)).clm_apply (hasDerivAt_const (0 : ℝ) e₂)
    simpa using this
  -- the radial geodesic in the chart
  set γ : ℝ → M := fun t ↦ expMap (E := E) p (t • v : E) with hγ
  have hcc : chartCurve E x₀ γ = fun t ↦ F ((0 : ℝ), t) := by
    funext t
    show extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p (t • v : E)) =
      extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p (t • (v + (0 : ℝ) • w) : E))
    rw [zero_smul, add_zero]
  have hev0 : ∀ᶠ t in 𝓝 t₀, ((0 : ℝ), t) ∈ U :=
    (hline2 0 t₀).continuousAt.preimage_mem_nhds (hUo.mem_nhds hmem0)
  -- the geodesic equation: `∂_t² F = -Γ(∂_t F, ∂_t F)`
  have hgeod : D2 e₂ e₂ = -christoffel x₀ y B := by
    have g := isGeodesicOn_expMap_smul p v t₀ ht₀ x₀ (mem_chart_source E x₀)
    have g2 := g.2
    rw [hcc] at g2
    have hd : deriv (fun t ↦ F ((0 : ℝ), t)) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ F ((0 : ℝ), t) e₂ := by
      filter_upwards [hev0] with t ht
      exact ((hFd _ ht).comp_hasDerivAt t (hline2 0 t)).deriv
    rw [hd.self_of_nhds] at g2
    exact hBt.unique (g2.congr_of_eventuallyEq hd.symm)
  -- conservation of energy: `G(F)(∂_t F, ∂_t F)(s, t₀) = g_p(v + s w, v + s w)` near `s = 0`
  have hev1 : ∀ᶠ s in 𝓝 (0 : ℝ), (s, t₀) ∈ U :=
    (hline1 0 t₀).continuousAt.preimage_mem_nhds (hUo.mem_nhds hmem0)
  have henergy : (fun s ↦ chartMetric x₀ (F (s, t₀)) (fderiv ℝ F (s, t₀) e₂)
      (fderiv ℝ F (s, t₀) e₂)) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (v + s • w) (v + s • w) := by
    filter_upwards [hev1] with s hs
    have hdom : t₀ ∈ geodesicDomain p (v + s • w) := smul_mem_expDomain_iff.mp hs.1
    have hs2 : expMap (E := E) p (t₀ • (v + s • w) : E) ∈ (chartAt E x₀).source := hs.2
    have h1 := hasDerivAt_chartCurve_of_hasMFDerivAt' (x₀ := x₀) (hasMFDerivAt_expMap_smul hdom)
      hs2
    have h2 : HasDerivAt (fun t ↦ F (s, t)) (fderiv ℝ F (s, t₀) e₂) t₀ := by
      have := (hFd _ hs).comp_hasDerivAt t₀ (hline2 s t₀)
      exact this
    have h3 : fderiv ℝ F (s, t₀) e₂ = _ := h2.unique h1
    rw [h3]
    exact (inner_eq_chartMetric hs2 _ _).symm.trans (inner_dExp_smul_self hdom)
  have hpoly : HasDerivAt
      (fun s : ℝ ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (v + s • w) (v + s • w))
      (2 * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ v w) 0 := by
    set g₀ := chartMetric p (extChartAt 𝓘(ℝ, E) p p) with hg₀
    have hexp : (fun s : ℝ ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (v + s • w) (v + s • w)) =
        fun s ↦ g₀ v v + s * (2 * g₀ v w) + s ^ 2 * g₀ w w := by
      funext s
      rw [inner_eq_chartMetric_self]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [chartMetric_symm _ _ w v]
      ring
    rw [hexp]
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (2 * g₀ v w)).const_add (g₀ v v)).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (g₀ w w))
    convert h using 1
    rw [inner_eq_chartMetric_self, hg₀]
    norm_num
  have hEs := hasDerivAt_chartMetric_curve (x₀ := x₀) hyt hcF1 hBs hBs
  have hE : chartMetricDeriv x₀ y A B B + chartMetric x₀ y (D2 e₁ e₂) B +
      chartMetric x₀ y B (D2 e₁ e₂) = 2 * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ v w :=
    hEs.unique (hpoly.congr_of_eventuallyEq henergy)
  -- the derivative of `Q(t) = G(F)(∂_s F, ∂_t F)(0, t)`
  have hQ := hasDerivAt_chartMetric_curve (x₀ := x₀) hyt hcF hAt hBt
  have hval : chartMetricDeriv x₀ y B A B + chartMetric x₀ y (D2 e₂ e₁) B +
      chartMetric x₀ y A (D2 e₂ e₂) = @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ v w := by
    have c1 := chartMetric_christoffelBilin_compat hyt B A B
    have c2 := chartMetric_christoffelBilin_compat hyt A B B
    rw [christoffelBilin_comm hyt B A, christoffelBilin_self hyt] at c1
    rw [chartMetric_symm x₀ y B (christoffelBilin x₀ y A B)] at c2
    rw [chartMetric_symm x₀ y B (D2 e₁ e₂)] at hE
    rw [hgeod, ← hsym, map_neg]
    linarith
  -- identification of `Q` with the intrinsic quantity near `t₀`
  have hloc : (fun t : ℝ ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • v : E))) _
        (dExp p (t • v) (t • w : E)) (dExp p (t • v) v)) =ᶠ[𝓝 t₀]
      fun t ↦ chartMetric x₀ (F ((0 : ℝ), t)) (fderiv ℝ F ((0 : ℝ), t) e₁)
        (fderiv ℝ F ((0 : ℝ), t) e₂) := by
    filter_upwards [hev0] with t ht
    have ht' : L ((0 : ℝ), t) ∈ Ω := ht
    rw [hL0] at ht'
    have hdom : t ∈ geodesicDomain p v := smul_mem_expDomain_iff.mp ht'.1
    -- `∂_s F (0, t)`
    have hz : expMap (E := E) p (t • v : E) ∈ (chartAt E x₀).source := ht'.2
    have hcs1 : HasDerivAt (fun s : ℝ ↦ v + s • w) w 0 :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v).congr_deriv (one_smul ℝ w)
    have hcs : HasDerivAt (fun s : ℝ ↦ t • (v + s • w)) (t • w) 0 := hcs1.const_smul t
    have hA1 : HasDerivAt (fun s ↦ F (s, t)) (tangentCoordChange 𝓘(ℝ, E)
        (expMap (E := E) p (t • v : E)) x₀ (expMap (E := E) p (t • v : E)) (dExp p (t • v) (t • w : E))) 0 :=
      hasDerivAt_chartCurve_of_hasMFDerivAt'' (x₀ := x₀)
        (show expMap (E := E) p (t • (v + (0 : ℝ) • w) : E) = expMap (E := E) p (t • v : E) by
          rw [zero_smul, add_zero])
        (hasMFDerivAt_expMap_comp ht'.1
          (show t • (v + (0 : ℝ) • w) = t • v by rw [zero_smul, add_zero]) hcs) hz
    have hA2 : HasDerivAt (fun s ↦ F (s, t)) (fderiv ℝ F ((0 : ℝ), t) e₁) 0 := by
      have := (hFd _ ht).comp_hasDerivAt (0 : ℝ) (hline1 0 t)
      exact this
    have hAeq := hA2.unique hA1
    -- `∂_t F (0, t)`
    have hB1 := hasDerivAt_chartCurve_of_hasMFDerivAt' (x₀ := x₀) (hasMFDerivAt_expMap_smul hdom)
      hz
    rw [hcc] at hB1
    have hB2 : HasDerivAt (fun t ↦ F ((0 : ℝ), t)) (fderiv ℝ F ((0 : ℝ), t) e₂) t := by
      have := (hFd _ ht).comp_hasDerivAt t (hline2 0 t)
      exact this
    have hBeq := hB2.unique hB1
    have hFt : F ((0 : ℝ), t) = extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p (t • v : E)) := by
      show extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p (t • (v + (0 : ℝ) • w) : E)) = _
      rw [zero_smul, add_zero]
    rw [hAeq, hBeq, hFt]
    exact inner_eq_chartMetric hz _ _
  refine (hQ.congr_deriv hval).congr_of_eventuallyEq hloc

/-- **The Gauss lemma**: for `(p, v)` in the domain of the exponential map and every `w ∈ T_pM`,
`g(D exp_p(v)[v], D exp_p(v)[w]) = g_p(v, w)`. -/
theorem inner_dExp_gauss {p : M} {v : E}
    (hv : (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M) (w : E) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p v)) _ (dExp p v v) (dExp p v w) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ v w := by
  set c := @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ v w with hc
  set h : ℝ → ℝ := fun t ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • v : E))) _
      (dExp p (t • v) (t • w : E)) (dExp p (t • v) v) - t * c with hh
  have hd : ∀ t ∈ geodesicDomain p v, HasDerivAt h 0 t := fun t ht ↦ by
    have := (hasDerivAt_inner_dExp_gauss (w := w) ht).sub ((hasDerivAt_id' t).mul_const c)
    exact this.congr_deriv (by simp [hc])
  have h1 : (1 : ℝ) ∈ geodesicDomain p v := hv
  have hconst := (isOpen_geodesicDomain p v).is_const_of_deriv_eq_zero
    (isGeodesicFrom_geodesic p v).isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) h1 (zero_mem_geodesicDomain p v)
  have h0 : h 0 = 0 := by
    simp only [hh, zero_mul, sub_zero]
    have e : dExp p ((0 : ℝ) • v) ((0 : ℝ) • w : E) = 0 :=
      ((dExp p ((0 : ℝ) • v)).map_smul (0 : ℝ) w).trans (zero_smul ℝ _)
    rw [e]
    exact inner_zero_left _
  have h1' : h 1 = @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p v)) _ (dExp p v w)
      (dExp p v v) - c := by
    simp only [hh, one_mul]
    rw [one_smul, one_smul]
  rw [h0, h1'] at hconst
  rw [real_inner_comm]
  linarith

/-- `‖D exp_p(v)[v]‖ = ‖v‖` (Riemannian norms of `T_{exp_p v}M` and `T_pM`). -/
theorem norm_dExp_self {p : M} {v : E}
    (hv : (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M) :
    @norm (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p v)) _ (dExp p v v) =
      @norm (TangentSpace 𝓘(ℝ, E) p) _ v := by
  have h := inner_dExp_gauss hv v
  have e1 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p v)) _ _
    (dExp p v v)
  have e2 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) p) _ _ v
  replace h := e1.symm.trans (h.trans e2)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end DExp

/-! ### Joint smoothness of `(q, t) ↦ exp(t • q)` -/

section Joint

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Fibrewise scalar multiplication `(q, t) ↦ (q.1, t • q.2)` is smooth on `TM × ℝ`. -/
theorem contMDiff_tangent_smul :
    ContMDiff (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E).tangent ∞
      (fun x : TangentBundle 𝓘(ℝ, E) M × ℝ ↦
        (⟨x.1.1, x.2 • x.1.2⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  intro x₀
  rw [contMDiffAt_totalSpace_iff]
  have hp : ContMDiff (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun x : TangentBundle 𝓘(ℝ, E) M × ℝ ↦ x.1.proj) :=
    (contMDiff_proj (TangentSpace 𝓘(ℝ, E) : M → Type _)).comp contMDiff_fst
  refine ⟨hp x₀, ?_⟩
  have hid : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun q : TangentBundle 𝓘(ℝ, E) M ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀.1.1 q).2)
      x₀.1 :=
    (contMDiffAt_totalSpace_iff.mp contMDiffAt_id).2
  have hs : ContMDiffAt (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle 𝓘(ℝ, E) M × ℝ ↦ x.2) x₀ := contMDiffAt_snd
  have hf : ContMDiffAt (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun x : TangentBundle 𝓘(ℝ, E) M × ℝ ↦
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀.1.1 x.1).2) x₀ :=
    hid.comp x₀ contMDiffAt_fst
  have h1 := hs.smul hf
  refine h1.congr_of_eventuallyEq ?_
  have hcont : Continuous fun x : TangentBundle 𝓘(ℝ, E) M × ℝ ↦ x.1.1 :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).comp continuous_fst
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀.1.1).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x₀.1.1))] with x hx
  exact ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀.1.1).linear ℝ hx).map_smul x.2 x.1.2

variable [T2Space M]

/-- The domain `{(q, t) | t ∈ dom γ_q}` of `(q, t) ↦ exp(t • q)` is open in `TM × ℝ`. -/
theorem isOpen_setOf_mem_geodesicDomain_prod :
    IsOpen {x : TangentBundle 𝓘(ℝ, E) M × ℝ | x.2 ∈ geodesicDomain x.1.1 x.1.2} := by
  have h := (isOpen_expDomain (E := E) (M := M)).preimage
    (contMDiff_tangent_smul (E := E) (M := M)).continuous
  have he : {x : TangentBundle 𝓘(ℝ, E) M × ℝ | x.2 ∈ geodesicDomain x.1.1 x.1.2} =
      (fun x : TangentBundle 𝓘(ℝ, E) M × ℝ ↦ (⟨x.1.1, x.2 • x.1.2⟩ : TangentBundle 𝓘(ℝ, E) M)) ⁻¹'
        expDomain E M :=
    Set.ext fun _ ↦ smul_mem_expDomain_iff.symm
  rw [he]
  exact h

/-- **Joint smoothness of the exponential map along rays**: `(q, t) ↦ exp(t • q)` is `C^∞` on the
open set `{(q, t) | t ∈ dom γ_q} ⊆ TM × ℝ` (there it equals `γ_q(t)`, `expMap_smul`). -/
theorem contMDiffOn_expMap_smul :
    ContMDiffOn (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun x : TangentBundle 𝓘(ℝ, E) M × ℝ ↦ expMap x.1.1 (x.2 • x.1.2))
      {x : TangentBundle 𝓘(ℝ, E) M × ℝ | x.2 ∈ geodesicDomain x.1.1 x.1.2} :=
  (contMDiffOn_expMap (E := E) (M := M)).comp contMDiff_tangent_smul.contMDiffOn
    fun _ hx ↦ smul_mem_expDomain_iff.mpr hx

/-- The radial curve `t ↦ exp_p(t v)` is `C^∞` on the maximal domain of `γ_{p,v}`. -/
theorem contMDiffOn_expMap_smul_curve (p : M) (v : E) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ ↦ expMap (E := E) p (t • v : E))
      (geodesicDomain p v) := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ ↦ (t • v : E)) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  exact (contMDiffOn_expMap_fiber p).comp hc.contMDiffOn
    fun _ ht ↦ smul_mem_expDomain_iff.mpr ht

end Joint

end IntermediateCurvature
