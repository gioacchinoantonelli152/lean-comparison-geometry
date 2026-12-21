module

public import IntermediateCurvature.Geometry.MaximalGeodesic
public import IntermediateCurvature.Geometry.ODEFlowSmooth

/-!
# The exponential map: definition, open domain, smoothness, `D(exp_p)(0) = id`

Let `M` be a Hausdorff Riemannian manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional).

* `expDomain : Set (TangentBundle 𝓘(ℝ, E) M)`: the vectors `(p, v)` whose maximal geodesic
  `geodesic p v` is defined at time `1`.
* `expMap p v := geodesic p v 1`. Its value is meaningful only on `expDomain` (outside it is the
  junk value `p`, inherited from `geodesic`); every result below carries the domain hypothesis.

Main results:
* `expMap_smul`, `smul_mem_expDomain_iff`: **characterization** —
  `(p, t v) ∈ expDomain ↔ t ∈ geodesicDomain p v` and then `expMap p (t • v) = γ_{p,v}(t)`;
  `zero_mem_expDomain`, `expMap_zero`;
* `isOpen_expDomain`: the domain is **open in `TM`**;
* `contMDiffOn_expMap`: `(p, v) ↦ expMap p v` is **`C^∞` on `expDomain`** (as a map `TM → M`);
  `contMDiffOn_geodesicFlow` gives the same for the geodesic flow `TM → TM` at any fixed time;
* `isOpen_expDomain_fiber`, `contMDiffOn_expMap_fiber`: the same for `exp_p` on `T_pM ≅ E`;
* `hasMFDerivAt_expMap_zero`, `mfderiv_expMap_zero`: **`D(exp_p)(0) = id`**.

Proof of smoothness. Near any `q₁ ∈ TM`, in the chart of `TM` at `q₁`, the geodesic flow is the
flow of the first-order system `(y, w)' = (w, -Γ(y)(w, w))`, which is `C^∞` by
`exists_contDiffOn_flow` (`ODEFlowSmooth`) — `exists_local_geodesicFlow`. The flow property
(`geodesicFlow_geodesicFlow`) then propagates smoothness along the whole maximal domain by a
connectedness argument in the time variable (`eventually_contMDiffAt_of_localFlow`, an abstract
statement about local flows on charted spaces).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

/-! ### Abstract propagation of smoothness along a flow -/

section Abstract

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  {n : WithTop ℕ∞}

/-- **Propagation of smoothness along a flow.** Let `Φ : X → ℝ → X` be a flow with maximal
domains `D q ∋ 0` (preconnected) satisfying the flow property, and assume that near every point
`q₁` there are a neighbourhood `W` and `ε > 0` such that `Φ q r` is defined and `Cⁿ` in `q ∈ W`
for `|r| < ε`, and `Φ q₁ r ∈ W` for small `r`. Then for every `t ∈ D q₀`, `t ∈ D q` and
`q ↦ Φ q t` is `Cⁿ` at `q` for all `q` near `q₀`. -/
theorem eventually_contMDiffAt_of_localFlow {D : X → Set ℝ} {Φ : X → ℝ → X}
    (hD : ∀ q, IsPreconnected (D q))
    (hsg : ∀ q s t, s ∈ D q → t ∈ D (Φ q s) → s + t ∈ D q ∧ Φ (Φ q s) t = Φ q (s + t))
    (hloc : ∀ q₁, ∃ W, IsOpen W ∧ q₁ ∈ W ∧ ∃ ε > (0 : ℝ), (∀ q ∈ W, Ioo (-ε) ε ⊆ D q) ∧
      (∀ r ∈ Ioo (-ε) ε, ContMDiffOn I I n (fun q ↦ Φ q r) W) ∧ ∀ᶠ r in 𝓝 0, Φ q₁ r ∈ W)
    (q₀ : X) {t : ℝ} (ht : t ∈ D q₀) :
    ∀ᶠ q in 𝓝 q₀, t ∈ D q ∧ ContMDiffAt I I n (fun q ↦ Φ q t) q := by
  set S : Set ℝ := {t | ∀ᶠ q in 𝓝 q₀, t ∈ D q ∧ ContMDiffAt I I n (fun q ↦ Φ q t) q} with hS
  have step : ∀ s ∈ S, ∀ W : Set X, IsOpen W → Φ q₀ s ∈ W → ∀ ε : ℝ,
      (∀ q ∈ W, Ioo (-ε) ε ⊆ D q) → (∀ r ∈ Ioo (-ε) ε, ContMDiffOn I I n (fun q ↦ Φ q r) W) →
      ∀ t', t' - s ∈ Ioo (-ε) ε → t' ∈ S := by
    intro s hs W hW hsW ε hWD hWc t' ht'
    have hs' : ∀ᶠ q in 𝓝 q₀, s ∈ D q ∧ ContMDiffAt I I n (fun q ↦ Φ q s) q := hs
    have hcont : ∀ᶠ q in 𝓝 q₀, Φ q s ∈ W :=
      hs'.self_of_nhds.2.continuousAt.preimage_mem_nhds (hW.mem_nhds hsW)
    have hD' : ∀ {q'}, s ∈ D q' → Φ q' s ∈ W → t' ∈ D q' ∧ Φ q' t' = Φ (Φ q' s) (t' - s) := by
      intro q' h1 h2
      have := hsg q' s (t' - s) h1 (hWD _ h2 ht')
      rw [show s + (t' - s) = t' by ring] at this
      exact ⟨this.1, this.2.symm⟩
    filter_upwards [(hs'.and hcont).eventually_nhds] with q hq
    obtain ⟨⟨hsq, hsc⟩, hsW'⟩ := hq.self_of_nhds
    refine ⟨(hD' hsq hsW').1, ?_⟩
    have hc : ContMDiffAt I I n ((fun q' ↦ Φ q' (t' - s)) ∘ fun q' ↦ Φ q' s) q :=
      ((hWc _ ht').contMDiffAt (hW.mem_nhds hsW')).comp q hsc
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hq] with q' hq'
    exact (hD' hq'.1.1 hq'.2).2
  obtain ⟨W₀, hW₀, hq₀W, ε₀, hε₀, hWD₀, hWc₀, -⟩ := hloc q₀
  have h00 : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, hε₀⟩
  have h0S : (0 : ℝ) ∈ S := by
    filter_upwards [hW₀.mem_nhds hq₀W] with q hq
    exact ⟨hWD₀ q hq h00, (hWc₀ 0 h00).contMDiffAt (hW₀.mem_nhds hq)⟩
  have hSopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun s hs ↦ ?_
    obtain ⟨W, hW, hW1, ε, hε, hWD, hWc, -⟩ := hloc (Φ q₀ s)
    filter_upwards [Ioo_mem_nhds (show s - ε < s by linarith) (show s < s + ε by linarith)]
      with t' ht'
    exact step s hs W hW hW1 ε hWD hWc t' ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hclosed : closure S ∩ D q₀ ⊆ S := by
    rintro t ⟨htS, ht⟩
    obtain ⟨W, hW, hW1, ε, hε, hWD, hWc, hev⟩ := hloc (Φ q₀ t)
    have hte : Tendsto (fun s ↦ s - t) (𝓝 t) (𝓝 0) := by
      have : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 (t - t)) := (continuous_sub_right t).tendsto t
      rwa [sub_self] at this
    have hev' : ∀ᶠ s in 𝓝 t, Φ (Φ q₀ t) (s - t) ∈ W ∧ s - t ∈ Ioo (-ε) ε :=
      hte.eventually (hev.and (Ioo_mem_nhds (by linarith) hε))
    obtain ⟨s, ⟨hsW, hsε⟩, hsS⟩ :=
      (hev'.and_frequently (mem_closure_iff_frequently.mp htS)).exists
    have hs₀ := hsg q₀ t (s - t) ht (hWD _ hW1 hsε)
    rw [show t + (s - t) = s by ring] at hs₀
    exact step s hsS W hW (hs₀.2 ▸ hsW) ε hWD hWc t
      ⟨by linarith [hsε.2], by linarith [hsε.1]⟩
  exact (hD q₀).subset_of_closure_inter_subset hSopen ⟨0, hWD₀ q₀ hq₀W h00, h0S⟩ hclosed ht

end Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-! ### Charts of the tangent bundle and change of chart for velocities -/

section Charts

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The chart of `TM` at `q₁`: `(z, u) ↦ (φ z, D(φ ∘ φ_z⁻¹) u)` with `φ` the chart at `q₁.1`. -/
lemma extChartAt_tangent_apply (q₁ q : TangentBundle 𝓘(ℝ, E) M) :
    extChartAt 𝓘(ℝ, E).tangent q₁ q =
      (extChartAt 𝓘(ℝ, E) q₁.1 q.1, tangentCoordChange 𝓘(ℝ, E) q.1 q₁.1 q.1 q.2) := by
  change extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) q₁ q = _
  rw [FiberBundle.extChartAt]
  rfl

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma mem_extChartAt_tangent_source_iff (q₁ q : TangentBundle 𝓘(ℝ, E) M) :
    q ∈ (extChartAt 𝓘(ℝ, E).tangent q₁).source ↔ q.1 ∈ (chartAt E q₁.1).source := by
  rw [extChartAt_source]
  exact TangentBundle.mem_chart_source_iff q q₁

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma extChartAt_tangent_target (q₁ : TangentBundle 𝓘(ℝ, E) M) :
    (extChartAt 𝓘(ℝ, E).tangent q₁).target =
      (extChartAt 𝓘(ℝ, E) q₁.1).target ×ˢ (univ : Set E) := by
  change (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) q₁).target = _
  rw [FiberBundle.extChartAt_target]
  congr 1
  refine inter_eq_left.mpr fun y hy ↦ ?_
  have := (extChartAt 𝓘(ℝ, E) q₁.1).map_target hy
  rw [extChartAt_source] at this
  exact this

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Change of chart for the velocity of a curve**: the chart velocities in two charts differ by
the tangent coordinate change. -/
theorem hasDerivAt_chartCurve_change {γ : ℝ → M} {t : ℝ} {x₀ x₁ : M} {u : E}
    (hc : ContinuousAt γ t) (h₀ : γ t ∈ (chartAt E x₀).source)
    (h₁ : γ t ∈ (chartAt E x₁).source) (h : HasDerivAt (chartCurve E x₀ γ) u t) :
    HasDerivAt (chartCurve E x₁ γ) (tangentCoordChange 𝓘(ℝ, E) x₀ x₁ (γ t) u) t := by
  have hs₀ : γ t ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have hy₀ : chartCurve E x₀ γ t ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (extChartAt 𝓘(ℝ, E) x₀).map_source hs₀
  have hsymm : (extChartAt 𝓘(ℝ, E) x₀).symm (chartCurve E x₀ γ t) = γ t :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv hs₀
  have hmem : chartCurve E x₀ γ t ∈ chartTransSource (E := E) x₀ x₁ :=
    mem_chartTransSource_iff.mpr ⟨hy₀, by rw [hsymm]; exact h₁⟩
  have hτ : HasFDerivAt (chartTrans (E := E) x₀ x₁)
      (fderiv ℝ (chartTrans (E := E) x₀ x₁) (chartCurve E x₀ γ t)) (chartCurve E x₀ γ t) :=
    ((contDiffAt_chartTrans hmem).differentiableAt (by simp)).hasFDerivAt
  have heq : chartCurve E x₁ γ =ᶠ[𝓝 t] chartTrans (E := E) x₀ x₁ ∘ chartCurve E x₀ γ := by
    filter_upwards [hc.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds h₀)] with s hs
    have hs' : γ s ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rw [extChartAt_source]; exact hs
    simp only [chartCurve, chartTrans, Function.comp_apply]
    rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hs']
  have := (hτ.comp_hasDerivAt t h).congr_of_eventuallyEq heq
  rwa [fderiv_chartTrans hy₀, hsymm] at this

end Charts

/-! ### Chart solutions are maximal geodesics -/

section ChartSolution

variable [T2Space M]

/-- A solution `(y, w)` on `(-ε, ε)` of the geodesic system `y' = w`, `w' = -Γ(y)(w, w)` in the
chart at `x₁`, with initial data the chart image of `q ∈ TM`, is the chart image of the geodesic
flow: `t ∈ dom γ_q`, `φ(γ_q t) = y t` and the chart velocity of `γ_q` at `t` is `w t`. -/
theorem geodesicFlow_of_chartSolution {x₁ : M} {ε : ℝ} {y w : ℝ → E} (hε : 0 < ε)
    (hyw : ∀ t ∈ Ioo (-ε) ε, y t ∈ (extChartAt 𝓘(ℝ, E) x₁).target ∧ HasDerivAt y (w t) t ∧
      HasDerivAt w (-christoffel x₁ (y t) (w t)) t)
    {q : TangentBundle 𝓘(ℝ, E) M} (hq : q.1 ∈ (chartAt E x₁).source)
    (hy0 : y 0 = extChartAt 𝓘(ℝ, E) x₁ q.1)
    (hw0 : w 0 = tangentCoordChange 𝓘(ℝ, E) q.1 x₁ q.1 q.2) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    t ∈ geodesicDomain q.1 q.2 ∧ geodesic q.1 q.2 t ∈ (chartAt E x₁).source ∧
      extChartAt 𝓘(ℝ, E) x₁ (geodesic q.1 q.2 t) = y t ∧
      tangentCoordChange 𝓘(ℝ, E) (geodesic q.1 q.2 t) x₁ (geodesic q.1 q.2 t)
        (curveVel E (geodesic q.1 q.2) t) = w t := by
  set φ := extChartAt 𝓘(ℝ, E) x₁ with hφ
  set γ : ℝ → M := fun s ↦ φ.symm (y s) with hγ
  have hopen : IsOpen (Ioo (-ε) ε) := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hcurve : ∀ s ∈ Ioo (-ε) ε, chartCurve E x₁ γ s = y s := fun s hs ↦
    φ.right_inv (hyw s hs).1
  have hcurve_ev : ∀ s ∈ Ioo (-ε) ε, chartCurve E x₁ γ =ᶠ[𝓝 s] y := fun s hs ↦
    Filter.eventually_of_mem (hopen.mem_nhds hs) hcurve
  have hderiv_ev : ∀ s ∈ Ioo (-ε) ε, deriv (chartCurve E x₁ γ) =ᶠ[𝓝 s] w := by
    intro s hs
    filter_upwards [hopen.mem_nhds hs] with s' hs'
    rw [(hcurve_ev s' hs').deriv_eq]
    exact (hyw s' hs').2.1.deriv
  have hgeod : ∀ s ∈ Ioo (-ε) ε, IsChartGeodesicAt E x₁ γ s := by
    intro s hs
    refine ⟨?_, ?_⟩
    · filter_upwards [hopen.mem_nhds hs] with s' hs'
      refine ⟨?_, ?_⟩
      · have := φ.map_target (hyw s' hs').1
        rwa [extChartAt_source] at this
      · rw [(hderiv_ev s' hs').self_of_nhds]
        exact (hyw s' hs').2.1.congr_of_eventuallyEq (hcurve_ev s' hs')
    · rw [hcurve s hs, (hderiv_ev s hs).self_of_nhds]
      exact (hyw s hs).2.2.congr_of_eventuallyEq (hderiv_ev s hs)
  have hG : IsGeodesicOn E γ (Ioo (-ε) ε) := fun s hs _ hx ↦ (hgeod s hs).of_chart hx
  have hqs : q.1 ∈ φ.source := by rw [hφ, extChartAt_source]; exact hq
  have hγ0 : γ 0 = q.1 := by
    simp only [hγ, hy0]
    exact φ.left_inv hqs
  have hv : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight q.2) := by
    have h1 : HasDerivAt (chartCurve E x₁ γ) (w 0) 0 :=
      (hyw 0 h0).2.1.congr_of_eventuallyEq (hcurve_ev 0 h0)
    have h2 := hasDerivAt_chartCurve_change (hgeod 0 h0).continuousAt (hgeod 0 h0).mem_source
      (mem_chart_source E (γ 0)) h1
    have hcc : tangentCoordChange 𝓘(ℝ, E) x₁ q.1 q.1
        (tangentCoordChange 𝓘(ℝ, E) q.1 x₁ q.1 q.2) = q.2 :=
      (tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source q.1, hqs⟩, mem_extChartAt_source q.1⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source q.1))
    rw [hγ0, hw0] at h2
    exact hasMFDerivAt_of_hasDerivAt_chartCurve (hgeod 0 h0).continuousAt
      (by rw [hγ0]; exact h2.congr_deriv hcc)
  have hfrom : IsGeodesicFrom q.1 q.2 (Ioo (-ε) ε) γ :=
    ⟨hopen, isPreconnected_Ioo, h0, hG, hγ0, hv⟩
  have htD := hfrom.subset_geodesicDomain ht
  have hpt : geodesic q.1 q.2 t = γ t := hfrom.geodesic_eq ht
  have hsrc : geodesic q.1 q.2 t ∈ (chartAt E x₁).source := hpt ▸ (hgeod t ht).mem_source
  refine ⟨htD, hsrc, by rw [hpt]; exact hcurve t ht, ?_⟩
  -- velocities
  have heq : geodesic q.1 q.2 =ᶠ[𝓝 t] γ := hfrom.eventuallyEq_geodesic ht
  have g := isGeodesicOn_geodesic q.1 q.2 t htD (geodesic q.1 q.2 t) (mem_chart_source E _)
  have hA := hasDerivAt_chartCurve_change g.continuousAt (mem_chart_source E _) hsrc g.hasDerivAt
  have hB : HasDerivAt (chartCurve E x₁ (geodesic q.1 q.2)) (w t) t :=
    (hyw t ht).2.1.congr_of_eventuallyEq ((heq.fun_comp φ).trans (hcurve_ev t ht))
  exact hA.unique hB

/-- **Local smooth geodesic flow on `TM`.** Every `q₁ ∈ TM` has an open neighbourhood `W` and
an `ε > 0` such that for `q ∈ W` the maximal geodesic `γ_q` is defined on `(-ε, ε)`, the time-`r`
geodesic flow is `C^∞` on `W` for `|r| < ε`, and the flow line of `q₁` stays in `W` for small
times. -/
theorem exists_local_geodesicFlow (q₁ : TangentBundle 𝓘(ℝ, E) M) :
    ∃ W : Set (TangentBundle 𝓘(ℝ, E) M), IsOpen W ∧ q₁ ∈ W ∧ ∃ ε > (0 : ℝ),
      (∀ q ∈ W, Ioo (-ε) ε ⊆ geodesicDomain q.1 q.2) ∧
      (∀ r ∈ Ioo (-ε) ε, ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (fun q ↦ geodesicFlow q r) W) ∧
      ∀ᶠ r in 𝓝 0, geodesicFlow q₁ r ∈ W := by
  set x₁ := q₁.1 with hx₁
  set φ := extChartAt 𝓘(ℝ, E) x₁ with hφ
  set Φc := extChartAt 𝓘(ℝ, E).tangent q₁ with hΦc
  set G : E × E → E := fun p ↦ -christoffel x₁ p.1 p.2 with hG
  set U : Set (E × E) := φ.target ×ˢ (univ : Set E) with hU
  have hUo : IsOpen U := (isOpen_extChartAt_target x₁).prod isOpen_univ
  have hFc : ContDiffOn ℝ ∞ (secondOrderField G) U := by
    rintro ⟨y, w⟩ ⟨hy, -⟩
    exact (contDiffAt_snd.prodMk (contDiffAt_christoffel hy w).neg).contDiffWithinAt
  have hq₁U : Φc q₁ ∈ U := by
    rw [hΦc, extChartAt_tangent_apply]
    exact ⟨mem_extChartAt_target x₁, trivial⟩
  obtain ⟨ε, hε, ρ, hρ, ψ, hψc, hψ⟩ :=
    exists_contDiffOn_flow (n := ⊤) hUo (hFc.of_le (by simp)) hq₁U 0
  simp only [zero_sub, zero_add] at hψc hψ
  set W := Φc.source ∩ Φc ⁻¹' ball (Φc q₁) ρ with hW
  have hWo : IsOpen W :=
    (continuousOn_extChartAt q₁).isOpen_inter_preimage (isOpen_extChartAt_source q₁) isOpen_ball
  have hq₁W : q₁ ∈ W := ⟨mem_extChartAt_source q₁, mem_ball_self hρ⟩
  -- the key identification
  have hkey : ∀ q ∈ W, ∀ t ∈ Ioo (-ε) ε, t ∈ geodesicDomain q.1 q.2 ∧
      geodesicFlow q t ∈ Φc.source ∧ Φc (geodesicFlow q t) = ψ (Φc q) t := by
    intro q hq t ht
    obtain ⟨hψ0, hψt⟩ := hψ (Φc q) hq.2
    have hq1 : q.1 ∈ (chartAt E x₁).source := (mem_extChartAt_tangent_source_iff q₁ q).mp hq.1
    have hyw : ∀ s ∈ Ioo (-ε) ε, (ψ (Φc q) s).1 ∈ φ.target ∧
        HasDerivAt (fun s ↦ (ψ (Φc q) s).1) (ψ (Φc q) s).2 s ∧
        HasDerivAt (fun s ↦ (ψ (Φc q) s).2)
          (-christoffel x₁ (ψ (Φc q) s).1 (ψ (Φc q) s).2) s := fun s hs ↦
      ⟨(hψt s hs).1.1, hasDerivAt_fst_snd_of_secondOrderField (hψt s hs).2⟩
    have hΦq : Φc q = (φ q.1, tangentCoordChange 𝓘(ℝ, E) q.1 x₁ q.1 q.2) :=
      extChartAt_tangent_apply q₁ q
    obtain ⟨hD, hsrc, h1, h2⟩ := geodesicFlow_of_chartSolution (x₁ := x₁)
      (y := fun s ↦ (ψ (Φc q) s).1) (w := fun s ↦ (ψ (Φc q) s).2) hε hyw hq1
      (show (ψ (Φc q) 0).1 = _ by rw [hψ0, hΦq])
      (show (ψ (Φc q) 0).2 = _ by rw [hψ0, hΦq]) ht
    refine ⟨hD, (mem_extChartAt_tangent_source_iff q₁ _).mpr hsrc, ?_⟩
    rw [hΦc, extChartAt_tangent_apply]
    exact Prod.ext h1 h2
  refine ⟨W, hWo, hq₁W, ε, hε, fun q hq t ht ↦ (hkey q hq t ht).1, fun r hr ↦ ?_, ?_⟩
  · have hψr : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) ∞ (fun z ↦ ψ z r) (ball (Φc q₁) ρ) :=
      contMDiffOn_iff_contDiffOn.mpr (hψc.comp (contDiffOn_id.prodMk contDiffOn_const)
        fun z hz ↦ ⟨hz, hr⟩)
    have hsrc : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E × E) ∞ Φc W :=
      (contMDiffOn_extChartAt (x := q₁)).mono (by
        rw [← extChartAt_source (I := 𝓘(ℝ, E).tangent)]
        exact inter_subset_left)
    have hcomp : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (fun q ↦ Φc.symm (ψ (Φc q) r)) W :=
      (contMDiffOn_extChartAt_symm q₁).comp (hψr.comp hsrc fun q hq ↦ hq.2) fun q hq ↦ by
        rw [hΦc, extChartAt_tangent_target]
        exact (hψ (Φc q) hq.2).2 r hr |>.1
    refine hcomp.congr fun q hq ↦ ?_
    obtain ⟨-, hsrc, heq⟩ := hkey q hq r hr
    rw [← heq, Φc.left_inv hsrc]
  · have hcont : ContinuousAt (ψ (Φc q₁)) 0 :=
      ((hψ _ (mem_ball_self hρ)).2 0 ⟨by linarith, hε⟩).2.continuousAt
    have hball : ∀ᶠ r in 𝓝 0, ψ (Φc q₁) r ∈ ball (Φc q₁) ρ :=
      hcont.preimage_mem_nhds (by
        rw [(hψ _ (mem_ball_self hρ)).1]
        exact isOpen_ball.mem_nhds (mem_ball_self hρ))
    filter_upwards [hball, Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with r hr hr'
    obtain ⟨-, hsrc, heq⟩ := hkey q₁ hq₁W r hr'
    exact ⟨hsrc, show Φc (geodesicFlow q₁ r) ∈ ball (Φc q₁) ρ by rw [heq]; exact hr⟩

/-! ### Smoothness of the geodesic flow and of the exponential map -/

/-- **Smoothness of the geodesic flow on its maximal domain**: if `t ∈ dom γ_{q₀}`, then for all
`q` near `q₀`, `t ∈ dom γ_q` and `q ↦ geodesicFlow q t` is `C^∞` at `q`. -/
theorem eventually_geodesicFlow {q₀ : TangentBundle 𝓘(ℝ, E) M} {t : ℝ}
    (ht : t ∈ geodesicDomain q₀.1 q₀.2) :
    ∀ᶠ q in 𝓝 q₀, t ∈ geodesicDomain q.1 q.2 ∧
      ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞ (fun q ↦ geodesicFlow q t) q :=
  eventually_contMDiffAt_of_localFlow (D := fun q ↦ geodesicDomain q.1 q.2) (Φ := geodesicFlow)
    (fun q ↦ (isGeodesicFrom_geodesic q.1 q.2).isPreconnected)
    (fun _ _ _ hs hτ ↦ ⟨(mem_geodesicDomain_geodesicFlow_iff hs).1 hτ,
      geodesicFlow_geodesicFlow hs ((mem_geodesicDomain_geodesicFlow_iff hs).1 hτ)⟩)
    exists_local_geodesicFlow q₀ ht

/-- For each time `t`, the set `{q | t ∈ dom γ_q}` is open in `TM`. -/
theorem isOpen_setOf_mem_geodesicDomain (t : ℝ) :
    IsOpen {q : TangentBundle 𝓘(ℝ, E) M | t ∈ geodesicDomain q.1 q.2} :=
  isOpen_iff_mem_nhds.mpr fun _ hq ↦ (eventually_geodesicFlow hq).mono fun _ h ↦ h.1

/-- The time-`t` geodesic flow is `C^∞` on its (open) domain in `TM`. -/
theorem contMDiffOn_geodesicFlow (t : ℝ) :
    ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞ (fun q ↦ geodesicFlow q t)
      {q : TangentBundle 𝓘(ℝ, E) M | t ∈ geodesicDomain q.1 q.2} :=
  fun _ hq ↦ (eventually_geodesicFlow hq).self_of_nhds.2.contMDiffWithinAt

end ChartSolution

/-! ### The exponential map -/

variable (E M) in
/-- The **domain of the exponential map**: the tangent vectors `(p, v)` whose maximal geodesic
is defined at time `1`. -/
def expDomain : Set (TangentBundle 𝓘(ℝ, E) M) :=
  {q | (1 : ℝ) ∈ geodesicDomain q.1 q.2}

/-- The **exponential map** `exp_p v = γ_{p,v}(1)`. It is meaningful for
`⟨p, v⟩ ∈ expDomain E M`; outside the domain it takes the junk value `p` (from `geodesic`), and
every result about it carries the domain hypothesis. -/
def expMap (p : M) (v : TangentSpace 𝓘(ℝ, E) p) : M :=
  geodesic p v 1

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma mem_expDomain_iff {p : M} {v : TangentSpace 𝓘(ℝ, E) p} :
    (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M ↔ (1 : ℝ) ∈ geodesicDomain p v :=
  Iff.rfl

section Exp

variable [T2Space M]

/-- **Characterization of the domain**: `(p, t v) ∈ expDomain ↔ t ∈ dom γ_{p,v}`. -/
theorem smul_mem_expDomain_iff {p : M} {v : TangentSpace 𝓘(ℝ, E) p} {t : ℝ} :
    (⟨p, t • v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M ↔ t ∈ geodesicDomain p v := by
  rw [mem_expDomain_iff, mem_geodesicDomain_smul_iff, mul_one]

/-- **Characterization of the exponential map**: `exp_p (t v) = γ_{p,v}(t)` for
`t ∈ dom γ_{p,v}`; in particular `exp_p v = γ_{p,v}(1)` is the time-one point of the maximal
geodesic. -/
theorem expMap_smul {p : M} {v : TangentSpace 𝓘(ℝ, E) p} {t : ℝ}
    (ht : t ∈ geodesicDomain p v) : expMap p (t • v) = geodesic p v t := by
  rw [expMap, geodesic_smul (by rwa [mul_one]), mul_one]

theorem zero_mem_expDomain (p : M) :
    (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M := by
  have := smul_mem_expDomain_iff (p := p) (v := (0 : TangentSpace 𝓘(ℝ, E) p)) (t := 0) |>.mpr
    (zero_mem_geodesicDomain p (0 : TangentSpace 𝓘(ℝ, E) p))
  rwa [zero_smul] at this

theorem expMap_zero (p : M) : expMap p (0 : TangentSpace 𝓘(ℝ, E) p) = p := by
  have := expMap_smul (p := p) (v := (0 : TangentSpace 𝓘(ℝ, E) p))
    (zero_mem_geodesicDomain p (0 : TangentSpace 𝓘(ℝ, E) p))
  rwa [zero_smul, geodesic_zero] at this

/-- The domain of the exponential map is **open** in `TM`. -/
theorem isOpen_expDomain : IsOpen (expDomain E M) :=
  isOpen_setOf_mem_geodesicDomain 1

/-- The exponential map is **`C^∞` on its domain** in `TM`. -/
theorem contMDiffOn_expMap :
    ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (fun q : TangentBundle 𝓘(ℝ, E) M ↦ expMap q.1 q.2)
      (expDomain E M) := fun q hq ↦
  ((contMDiff_proj (TangentSpace 𝓘(ℝ, E) : M → Type _)).contMDiffAt.comp q
    (eventually_geodesicFlow hq).self_of_nhds.2).contMDiffWithinAt

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] in
/-- The inclusion of the tangent space `T_pM ≅ E` into `TM` is smooth. -/
theorem contMDiff_tangentBundle_mk (p : M) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun v : E ↦ (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  intro v₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_const, contMDiffAt_id.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ ?_)⟩
  change tangentCoordChange 𝓘(ℝ, E) p p p v = v
  exact tangentCoordChange_self (mem_extChartAt_source p)

/-- The domain of `exp_p` in `T_pM ≅ E` is open. -/
theorem isOpen_expDomain_fiber (p : M) :
    IsOpen {v : E | (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M} :=
  (isOpen_expDomain (E := E) (M := M)).preimage (contMDiff_tangentBundle_mk p).continuous

/-- `exp_p` is `C^∞` on its domain in `T_pM ≅ E`. -/
theorem contMDiffOn_expMap_fiber (p : M) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun v : E ↦ expMap (E := E) p v)
      {v : E | (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M} :=
  (contMDiffOn_expMap (E := E) (M := M)).comp (contMDiff_tangentBundle_mk p).contMDiffOn
    fun _ hv ↦ hv

/-- **`D(exp_p)(0) = id`**, as a manifold derivative of `exp_p : T_pM ≅ E → M` at `0`. -/
theorem hasMFDerivAt_expMap_zero (p : M) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E ↦ expMap (E := E) p v) 0
      (ContinuousLinearMap.id ℝ E) := by
  set f : E → M := fun v ↦ expMap (E := E) p v with hf
  have hsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f 0 :=
    (contMDiffOn_expMap_fiber p).contMDiffAt
      ((isOpen_expDomain_fiber p).mem_nhds (zero_mem_expDomain p))
  have hmd := (hsm.mdifferentiableAt (by simp)).hasMFDerivAt
  refine hmd.congr_mfderiv (ContinuousLinearMap.ext fun (v : E) ↦ ?_)
  -- the curve `t ↦ t • v` and the geodesic `γ_{p,v}`
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ t • v) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)).hasFDerivAt
  have hmd' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) f ((0 : ℝ) • v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f 0) := by
    rw [zero_smul]
    exact hmd
  have h1 := hmd'.comp 0 hc
  have hev : (f ∘ fun t : ℝ ↦ t • v) =ᶠ[𝓝 0] geodesic p v :=
    Filter.eventually_of_mem ((isOpen_geodesicDomain p v).mem_nhds (zero_mem_geodesicDomain p v))
      fun t ht ↦ expMap_smul ht
  have h2 := (isGeodesicFrom_geodesic p v).hasMFDerivAt.congr_of_eventuallyEq_abuse hev
  have h3 := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) (hasMFDerivAt_unique h1 h2)
  have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f 0 ((1 : ℝ) • v) = (1 : ℝ) • v := h3
  rw [one_smul] at h4
  exact h4

/-- **`D(exp_p)(0) = id`**. -/
theorem mfderiv_expMap_zero (p : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E ↦ expMap (E := E) p v) 0 = ContinuousLinearMap.id ℝ E :=
  (hasMFDerivAt_expMap_zero p).mfderiv

end Exp

end IntermediateCurvature
