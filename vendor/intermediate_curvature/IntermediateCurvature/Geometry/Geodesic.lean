module

public import IntermediateCurvature.Geometry.Christoffel
public import IntermediateCurvature.Geometry.SecondOrderODE

/-!
# Geodesics: definition, local existence and uniqueness

Let `M` be a Riemannian manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional), with the
Christoffel form `christoffel x₀` of the Levi-Civita connection in the preferred chart
`φ = extChartAt 𝓘(ℝ, E) x₀` (`IntermediateCurvature.Geometry.Christoffel`).

* `IsChartGeodesicAt E x₀ γ t`: near `t` the curve stays in the domain of `φ` and `c = φ ∘ γ` is
  differentiable, and at `t` the velocity `c'` is differentiable with the **geodesic equation**
  `c''(t) = -Γ(c t)(c' t, c' t)`.
* `IsGeodesicOn E γ s`: for every `t ∈ s` the geodesic equation holds at `t` in **every** preferred
  chart whose domain contains `γ t` (no chart is singled out).

Main results:
* `IsChartGeodesicAt.of_chart`: the geodesic equation is chart-independent (transformation law
  `christoffel_transition`); hence `isGeodesicOn_iff_chartAt` (one chart at each time suffices).
* `exists_isGeodesicOn`: **local existence** — for `p : M`, `v : T_pM` there are `ε > 0` and a
  geodesic `γ` on `(-ε, ε)` with `γ 0 = p` and `γ'(0) = v` (as a manifold derivative).
* `IsGeodesicOn.eventuallyEq` and `IsGeodesicOn.eqOn`: **uniqueness** — two geodesics on an open
  interval with the same position and velocity at one time agree on the whole interval.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

variable (E) in
/-- The coordinate expression `φ_{x₀} ∘ γ` of a curve in the preferred chart at `x₀`. -/
abbrev chartCurve (x₀ : M) (γ : ℝ → M) : ℝ → E := extChartAt 𝓘(ℝ, E) x₀ ∘ γ

variable (E) in
/-- **Geodesic equation in the preferred chart at `x₀`, at time `t`.** Near `t`, `γ` stays in
the chart domain and `c = φ ∘ γ` is differentiable; at `t`, `c'` is differentiable and
`c''(t) = -Γ(c t)(c' t, c' t)`, where `Γ = christoffel x₀` is the Christoffel form of the
Levi-Civita connection in this chart. The model space `E` is explicit. -/
def IsChartGeodesicAt (x₀ : M) (γ : ℝ → M) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 t, γ s ∈ (chartAt E x₀).source ∧
      HasDerivAt (chartCurve E x₀ γ) (deriv (chartCurve E x₀ γ) s) s) ∧
    HasDerivAt (deriv (chartCurve E x₀ γ))
      (-christoffel x₀ (chartCurve E x₀ γ t) (deriv (chartCurve E x₀ γ) t)) t

variable (E) in
/-- **Geodesics.** `γ` is a geodesic on `s` if at every `t ∈ s` it satisfies the geodesic
equation in every preferred chart whose domain contains `γ t`. -/
def IsGeodesicOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ x₀ : M, γ t ∈ (chartAt E x₀).source → IsChartGeodesicAt E x₀ γ t

/-! ### Basic properties -/

section Basic

variable {x₀ : M} {γ : ℝ → M} {t : ℝ}

lemma IsChartGeodesicAt.mem_source (h : IsChartGeodesicAt E x₀ γ t) :
    γ t ∈ (chartAt E x₀).source :=
  h.1.self_of_nhds.1

lemma IsChartGeodesicAt.hasDerivAt (h : IsChartGeodesicAt E x₀ γ t) :
    HasDerivAt (chartCurve E x₀ γ) (deriv (chartCurve E x₀ γ) t) t :=
  h.1.self_of_nhds.2

lemma IsChartGeodesicAt.eventually_eq_symm (h : IsChartGeodesicAt E x₀ γ t) :
    ∀ᶠ s in 𝓝 t, γ s = (extChartAt 𝓘(ℝ, E) x₀).symm (chartCurve E x₀ γ s) := by
  filter_upwards [h.1] with s hs
  exact ((extChartAt 𝓘(ℝ, E) x₀).left_inv (by rw [extChartAt_source]; exact hs.1)).symm

lemma IsChartGeodesicAt.chartCurve_mem_target (h : IsChartGeodesicAt E x₀ γ t) :
    chartCurve E x₀ γ t ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
  (extChartAt 𝓘(ℝ, E) x₀).map_source (by rw [extChartAt_source]; exact h.mem_source)

lemma IsChartGeodesicAt.continuousAt (h : IsChartGeodesicAt E x₀ γ t) : ContinuousAt γ t := by
  have hc : ContinuousAt (fun s ↦ (extChartAt 𝓘(ℝ, E) x₀).symm (chartCurve E x₀ γ s)) t :=
    (continuousAt_extChartAt_symm'' h.chartCurve_mem_target).comp h.hasDerivAt.continuousAt
  exact hc.congr (h.eventually_eq_symm.mono fun s hs ↦ hs.symm)

end Basic

/-! ### Chart independence -/

/-- **Chart independence of the geodesic equation**: if it holds at `t` in the chart at `x₀`,
it holds in the chart at `x₁` whenever `γ t` lies in its domain. -/
theorem IsChartGeodesicAt.of_chart {x₀ x₁ : M} {γ : ℝ → M} {t : ℝ}
    (h : IsChartGeodesicAt E x₀ γ t) (h₁ : γ t ∈ (chartAt E x₁).source) :
    IsChartGeodesicAt E x₁ γ t := by
  set c₀ := chartCurve E x₀ γ with hc₀
  set c₁ := chartCurve E x₁ γ with hc₁
  set τ := chartTrans (E := E) x₀ x₁ with hτ
  -- the good set near `t`
  have hsrc₁ : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt E x₁).source :=
    h.continuousAt.preimage_mem_nhds ((chartAt E x₁).open_source.mem_nhds h₁)
  have hgood : ∀ᶠ s in 𝓝 t, (γ s ∈ (chartAt E x₀).source ∧
      HasDerivAt c₀ (deriv c₀ s) s) ∧ γ s ∈ (chartAt E x₁).source := h.1.and hsrc₁
  -- on the good set, `c₀ s` lies in the transition domain and `c₁ s = τ (c₀ s)`
  have hmem : ∀ {s}, γ s ∈ (chartAt E x₀).source → γ s ∈ (chartAt E x₁).source →
      c₀ s ∈ chartTransSource (E := E) x₀ x₁ := by
    intro s hs₀ hs₁
    refine mem_chartTransSource_iff.mpr ⟨(extChartAt 𝓘(ℝ, E) x₀).map_source
      (by rw [extChartAt_source]; exact hs₀), ?_⟩
    rw [hc₀, chartCurve, Function.comp_apply,
      (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rw [extChartAt_source]; exact hs₀)]
    exact hs₁
  have hcomp : ∀ {s}, γ s ∈ (chartAt E x₀).source → c₁ s = τ (c₀ s) := by
    intro s hs₀
    simp only [hc₁, hc₀, hτ, chartCurve, chartTrans, Function.comp_apply,
      (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rw [extChartAt_source]; exact hs₀ :
        γ s ∈ (extChartAt 𝓘(ℝ, E) x₀).source)]
  -- velocity of `c₁` on the good set
  have hvel : ∀ᶠ s in 𝓝 t, HasDerivAt c₁ (fderiv ℝ τ (c₀ s) (deriv c₀ s)) s := by
    filter_upwards [hgood.eventually_nhds] with s hs
    have hs' := hs.self_of_nhds
    have hτd : HasFDerivAt τ (fderiv ℝ τ (c₀ s)) (c₀ s) :=
      ((contDiffAt_chartTrans (hmem hs'.1.1 hs'.2)).differentiableAt (by simp)).hasFDerivAt
    have heq : c₁ =ᶠ[𝓝 s] τ ∘ c₀ := hs.mono fun s' hs' ↦ hcomp hs'.1.1
    exact (hτd.comp_hasDerivAt s hs'.1.2).congr_of_eventuallyEq heq
  refine ⟨?_, ?_⟩
  · filter_upwards [hvel, hsrc₁] with s hs hs₁
    exact ⟨hs₁, hs.deriv ▸ hs⟩
  · -- second derivative
    have hderiv : deriv c₁ =ᶠ[𝓝 t] fun s ↦ fderiv ℝ τ (c₀ s) (deriv c₀ s) :=
      hvel.mono fun s hs ↦ hs.deriv
    have ht : c₀ t ∈ chartTransSource (E := E) x₀ x₁ := hmem h.mem_source h₁
    have hτ' : ContDiffAt ℝ ∞ τ (c₀ t) := contDiffAt_chartTrans ht
    have hAd : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (c₀ t)) (c₀ t) :=
      ((hτ'.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have hA := hAd.comp_hasDerivAt t h.hasDerivAt
    have hmain := hA.clm_apply h.2
    have hval : fderiv ℝ (fderiv ℝ τ) (c₀ t) (deriv c₀ t) (deriv c₀ t) +
        fderiv ℝ τ (c₀ t) (-christoffel x₀ (c₀ t) (deriv c₀ t)) =
        -christoffel x₁ (c₁ t) (deriv c₁ t) := by
      rw [hderiv.self_of_nhds, hcomp h.mem_source, map_neg, christoffel_transition ht]
      abel
    exact (hmain.congr_deriv hval).congr_of_eventuallyEq hderiv

/-- A curve is a geodesic on `s` iff at each time it satisfies the geodesic equation in the
preferred chart at its own position. -/
theorem isGeodesicOn_iff_chartAt {γ : ℝ → M} {s : Set ℝ} :
    IsGeodesicOn E γ s ↔ ∀ t ∈ s, IsChartGeodesicAt E (γ t) γ t :=
  ⟨fun h t ht ↦ h t ht (γ t) (mem_chart_source E (γ t)),
    fun h t ht _ hx ↦ (h t ht).of_chart hx⟩

/-! ### Velocity in charts -/

/-- A manifold derivative of a curve, read in the preferred chart at its own position. -/
lemma writtenInExtChartAt_real_eq (γ : ℝ → M) (t : ℝ) :
    writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γ = chartCurve E (γ t) γ := by
  ext s
  simp [writtenInExtChartAt, chartCurve]

lemma hasDerivAt_chartCurve_of_hasMFDerivAt {γ : ℝ → M} {t : ℝ}
    {v : TangentSpace 𝓘(ℝ, E) (γ t)}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasDerivAt (chartCurve E (γ t) γ) v t := by
  have h2 := h.2
  rw [writtenInExtChartAt_real_eq, modelWithCornersSelf_coe, range_id,
    hasFDerivWithinAt_univ, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at h2
  exact h2.hasDerivAt.congr_deriv (by change (1 : ℝ) • v = v; exact one_smul ℝ v)

/-- Conversely, a chart derivative gives a manifold derivative. -/
lemma hasMFDerivAt_of_hasDerivAt_chartCurve {γ : ℝ → M} {t : ℝ}
    {v : TangentSpace 𝓘(ℝ, E) (γ t)}
    (hc : ContinuousAt γ t) (h : HasDerivAt (chartCurve E (γ t) γ) v t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  refine ⟨hc, ?_⟩
  rw [writtenInExtChartAt_real_eq, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  exact h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun r ↦ rfl)

/-! ### Local existence -/

/-- **Local existence of geodesics** with given initial point and velocity. -/
theorem exists_isGeodesicOn (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, γ 0 = p ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) ∧
      IsGeodesicOn E γ (Ioo (-ε) ε) := by
  set φ := extChartAt 𝓘(ℝ, E) p with hφ
  have hy₀ : φ p ∈ φ.target := mem_extChartAt_target p
  set F : E × E → E := fun q ↦ -christoffel p q.1 q.2 with hF
  have hFd : ContDiffAt ℝ 1 F (φ p, v) :=
    ((contDiffAt_christoffel hy₀ v).neg).of_le (by simp)
  obtain ⟨ε, hε, c, c', hc0, hc'0, hc⟩ := exists_secondOrder_solution hFd 0
  -- shrink the interval so that `c` stays in the chart target
  have hcont : ContinuousAt c 0 := (hc 0 (by simp [hε])).1.continuousAt
  obtain ⟨δ, hδ, hδc⟩ : ∃ δ > 0, ∀ s ∈ Ioo (-δ) δ, c s ∈ φ.target := by
    have := hcont.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).mem_nhds (hc0 ▸ hy₀))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp this
    refine ⟨δ, hδ, fun s hs ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨hs.1, hs.2⟩
  set ε' := min ε δ with hε'
  have hε'pos : 0 < ε' := lt_min hε hδ
  set γ : ℝ → M := fun s ↦ φ.symm (c s) with hγ
  have hIoo : ∀ s ∈ Ioo (-ε') ε', s ∈ Ioo (0 - ε) (0 + ε) ∧ c s ∈ φ.target := by
    intro s hs
    refine ⟨⟨by linarith [hs.1, min_le_left ε δ], by linarith [hs.2, min_le_left ε δ]⟩,
      hδc s ⟨by linarith [hs.1, min_le_right ε δ], by linarith [hs.2, min_le_right ε δ]⟩⟩
  have hopen : IsOpen (Ioo (-ε') ε') := isOpen_Ioo
  -- on the interval, `φ ∘ γ = c`
  have hcurve : ∀ s ∈ Ioo (-ε') ε', chartCurve E p γ s = c s := fun s hs ↦
    φ.right_inv (hIoo s hs).2
  have hcurve_ev : ∀ s ∈ Ioo (-ε') ε', chartCurve E p γ =ᶠ[𝓝 s] c := fun s hs ↦
    Filter.eventually_of_mem (hopen.mem_nhds hs) hcurve
  have hderiv_ev : ∀ s ∈ Ioo (-ε') ε', deriv (chartCurve E p γ) =ᶠ[𝓝 s] c' := by
    intro s hs
    filter_upwards [hopen.mem_nhds hs] with s' hs'
    rw [(hcurve_ev s' hs').deriv_eq]
    exact ((hc s' (hIoo s' hs').1).1).deriv
  have hgeod : ∀ s ∈ Ioo (-ε') ε', IsChartGeodesicAt E p γ s := by
    intro s hs
    refine ⟨?_, ?_⟩
    · filter_upwards [hopen.mem_nhds hs] with s' hs'
      refine ⟨?_, ?_⟩
      · have := φ.map_target (hIoo s' hs').2
        rwa [extChartAt_source] at this
      · rw [(hderiv_ev s' hs').self_of_nhds]
        exact ((hc s' (hIoo s' hs').1).1).congr_of_eventuallyEq (hcurve_ev s' hs')
    · rw [hcurve s hs, (hderiv_ev s hs).self_of_nhds]
      exact ((hc s (hIoo s hs).1).2).congr_of_eventuallyEq (hderiv_ev s hs)
  have hγ0 : γ 0 = p := by
    simp only [hγ, hc0, hφ]
    exact (extChartAt 𝓘(ℝ, E) p).left_inv (mem_extChartAt_source p)
  have h0 : (0 : ℝ) ∈ Ioo (-ε') ε' := ⟨by linarith, hε'pos⟩
  refine ⟨ε', hε'pos, γ, hγ0, ?_, fun t ht x₁ hx₁ ↦ (hgeod t ht).of_chart hx₁⟩
  -- the initial velocity
  have hvel : HasDerivAt (chartCurve E (γ 0) γ) v 0 := by
    rw [hγ0]
    have := ((hc 0 (hIoo 0 h0).1).1).congr_of_eventuallyEq (hcurve_ev 0 h0)
    rwa [hc'0] at this
  exact hasMFDerivAt_of_hasDerivAt_chartCurve (hgeod 0 h0).continuousAt hvel

/-! ### Uniqueness -/

/-- **Local uniqueness of geodesics**: two geodesics on an open set `s` with the same position at
`t ∈ s` and the same velocity in the chart at that position agree near `t`. -/
theorem IsGeodesicOn.eventuallyEq {γ₁ γ₂ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (h₁ : IsGeodesicOn E γ₁ s) (h₂ : IsGeodesicOn E γ₂ s) {t : ℝ} (ht : t ∈ s) (hp : γ₁ t = γ₂ t)
    (hv : deriv (chartCurve E (γ₁ t) γ₁) t = deriv (chartCurve E (γ₁ t) γ₂) t) :
    γ₁ =ᶠ[𝓝 t] γ₂ := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = γ₁ t := ⟨_, rfl⟩
  rw [← hx₀] at hv
  have hx₁ : γ₁ t ∈ (chartAt E x₀).source := hx₀ ▸ mem_chart_source E x₀
  have hx₂ : γ₂ t ∈ (chartAt E x₀).source := hp ▸ hx₁
  have g₁ := h₁ t ht x₀ hx₁
  have g₂ := h₂ t ht x₀ hx₂
  -- the ODE holds near `t` for both coordinate curves
  have hode : ∀ {γ : ℝ → M}, IsGeodesicOn E γ s → IsChartGeodesicAt E x₀ γ t →
      ∀ᶠ s' in 𝓝 t, HasDerivAt (chartCurve E x₀ γ) (deriv (chartCurve E x₀ γ) s') s' ∧
        HasDerivAt (deriv (chartCurve E x₀ γ))
          ((fun q : E × E ↦ -christoffel x₀ q.1 q.2)
            (chartCurve E x₀ γ s', deriv (chartCurve E x₀ γ) s')) s' := by
    intro γ hγ g
    filter_upwards [hs.mem_nhds ht, g.1] with s' hs' hsrc
    have g' := hγ s' hs' x₀ hsrc.1
    exact ⟨g'.hasDerivAt, g'.2⟩
  have hF : ContDiffAt ℝ 1 (fun q : E × E ↦ -christoffel x₀ q.1 q.2)
      (chartCurve E x₀ γ₁ t, deriv (chartCurve E x₀ γ₁) t) :=
    ((contDiffAt_christoffel g₁.chartCurve_mem_target _).neg).of_le (by simp)
  have hc0 : chartCurve E x₀ γ₁ t = chartCurve E x₀ γ₂ t := by
    simp only [chartCurve, Function.comp_apply, hp]
  obtain ⟨hceq, -⟩ := secondOrder_eventuallyEq hF (hode h₁ g₁) (hode h₂ g₂) hc0 hv
  filter_upwards [g₁.eventually_eq_symm, g₂.eventually_eq_symm, hceq] with s' e₁ e₂ e
  rw [e₁, e₂, e]

/-- **Uniqueness of geodesics on an interval**: two geodesics on `(a, b)` with the same position
and the same velocity (manifold derivative) at some `t₀ ∈ (a, b)` coincide on `(a, b)`. -/
theorem IsGeodesicOn.eqOn [T2Space M] {γ₁ γ₂ : ℝ → M} {a b t₀ : ℝ} {p : M}
    {v : TangentSpace 𝓘(ℝ, E) p}
    (h₁ : IsGeodesicOn E γ₁ (Ioo a b)) (h₂ : IsGeodesicOn E γ₂ (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b)
    (hp₁ : γ₁ t₀ = p) (hp₂ : γ₂ t₀ = p)
    (hv₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₁ t₀ ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hv₂ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₂ t₀ ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    EqOn γ₁ γ₂ (Ioo a b) := by
  set U : Set ℝ := {t | γ₁ =ᶠ[𝓝 t] γ₂} with hU
  have hUopen : IsOpen U := isOpen_setOfPred_eventually_nhds
  -- `t₀ ∈ U`
  have ht₀U : t₀ ∈ U := by
    refine h₁.eventuallyEq isOpen_Ioo h₂ ht₀ (hp₁.trans hp₂.symm) ?_
    have d₁ := hasDerivAt_chartCurve_of_hasMFDerivAt hv₁
    have d₂ := hasDerivAt_chartCurve_of_hasMFDerivAt hv₂
    rw [hp₁] at d₁ ⊢
    rw [hp₂] at d₂
    rw [d₁.deriv, d₂.deriv]
  -- closedness in `(a, b)`
  have hclosed : closure U ∩ Ioo a b ⊆ U := by
    rintro t ⟨htU, ht⟩
    have hfreq : ∃ᶠ s in 𝓝 t, s ∈ U := mem_closure_iff_frequently.mp htU
    have c₁ := (h₁ t ht (γ₁ t) (mem_chart_source E _)).continuousAt
    have c₂ := (h₂ t ht (γ₂ t) (mem_chart_source E _)).continuousAt
    have hp : γ₁ t = γ₂ t :=
      tendsto_nhds_unique_of_frequently_eq c₁ c₂ (hfreq.mono fun s hs ↦ hs.self_of_nhds)
    refine h₁.eventuallyEq isOpen_Ioo h₂ ht hp ?_
    have g₁ := h₁ t ht (γ₁ t) (mem_chart_source E _)
    have g₂ := h₂ t ht (γ₁ t) (hp ▸ mem_chart_source E _)
    exact tendsto_nhds_unique_of_frequently_eq g₁.2.continuousAt g₂.2.continuousAt
      (hfreq.mono fun s hs ↦ (hs.fun_comp (extChartAt 𝓘(ℝ, E) (γ₁ t))).deriv_eq)
  have hsub : Ioo a b ⊆ U :=
    isPreconnected_Ioo.subset_of_closure_inter_subset hUopen ⟨t₀, ht₀, ht₀U⟩ hclosed
  exact fun t ht ↦ (hsub ht).self_of_nhds

end IntermediateCurvature
