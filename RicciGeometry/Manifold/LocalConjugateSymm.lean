module

public import IntermediateCurvature.Geometry.ConjugateSymm
public import RicciGeometry.Manifold.LocalReverse

/-!
# Local non-conjugacy at the far end of a minimizing segment (reversal trick)

For Theorems 10.4, 11.1-11.3, this file
localizes `IntermediateCurvature/Geometry/ConjugateSymm.lean` and `exists_reverse`
(`IntermediateCurvature/Analysis/LaplacianComparison.lean:78`): `[CompleteSpace M]` is replaced
by the domain hypothesis `s ∈ geodesicDomain x ν`. The
smoothness of the flow is only used at the base point (the flow domain is open), so the curves
in `TM` are smooth near `σ = 0` only.

* `injective_dExp_reverse_of_dom`: with `s ν ∈ segDom x`, `s ∈ geodesicDomain x ν`, `0 < t₀ < s`,
  `D exp_q(t₀ θ)` is injective for `q = γ(t₀)`, `θ = -γ'(t₀)`;
* `exists_reverse_of_dom`: the packaged reversed segment.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

local notation "TM" => TangentBundle 𝓘(ℝ, E) M

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- The domain of the geodesic is stable under small perturbations of the initial velocity. -/
theorem eventually_mem_geodesicDomain_add_smul (p : M) (θ a : E) {τ : ℝ}
    (h : τ ∈ geodesicDomain p θ) : ∀ᶠ σ : ℝ in 𝓝 0, τ ∈ geodesicDomain p (θ + σ • a) := by
  have hc : Continuous fun σ : ℝ ↦ (⟨p, θ + σ • a⟩ : TM) :=
    (contMDiff_tangentBundle_mk (E := E) (M := M) p).continuous.comp (by fun_prop)
  refine ((isOpen_setOf_mem_geodesicDomain (E := E) (M := M) τ).preimage hc).mem_nhds ?_
  show τ ∈ geodesicDomain p (θ + (0 : ℝ) • a)
  rwa [zero_smul, add_zero]

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- The reversed flow point `N Φ_{t₀}(q, v)` (as IC `revPt`
(`IntermediateCurvature/Geometry/ConjugateSymm.lean:93`), restated without `[CompleteSpace M]`). -/
def localRevPt (q : M) (t₀ : ℝ) (v : E) : TM :=
  ⟨(geodesicFlow (⟨q, v⟩ : TM) t₀).1, (-1 : ℝ) • (geodesicFlow (⟨q, v⟩ : TM) t₀).2⟩

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- Localizes IC `geodesic_revPt` (`ConjugateSymm.lean:99`): `t₀` and `t₀ - τ` lie in the
domain of `γ_{q,v}`. -/
theorem geodesic_localRevPt_of_dom {q : M} {t₀ : ℝ} {v : E} {τ : ℝ}
    (ht₀ : t₀ ∈ geodesicDomain q v) (hτ : t₀ - τ ∈ geodesicDomain q v) :
    geodesic (localRevPt q t₀ v).1 (localRevPt q t₀ v).2 τ = geodesic q v (t₀ - τ) := by
  have h := geodesic_reverse_of_dom (⟨q, v⟩ : TM) (t₀ := t₀) (τ := τ) ht₀ hτ
  have hneg : ((-1 : ℝ) • (geodesicFlow (⟨q, v⟩ : TM) t₀).2 : E) =
      -(geodesicFlow (⟨q, v⟩ : TM) t₀).2 := neg_one_smul ℝ _
  show geodesic (geodesicFlow (⟨q, v⟩ : TM) t₀).1
    ((-1 : ℝ) • (geodesicFlow (⟨q, v⟩ : TM) t₀).2) τ = _
  rw [hneg]
  exact h

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- Domain of the reversed geodesic of `localRevPt` (no IC counterpart; from
`mem_geodesicDomain_reverse_iff`). -/
theorem mem_geodesicDomain_localRevPt_iff {q : M} {t₀ : ℝ} {v : E}
    (ht₀ : t₀ ∈ geodesicDomain q v) (τ : ℝ) :
    τ ∈ geodesicDomain (localRevPt q t₀ v).1 (localRevPt q t₀ v).2 ↔
      t₀ - τ ∈ geodesicDomain q v := by
  have h := mem_geodesicDomain_reverse_iff (⟨q, v⟩ : TM) ht₀ τ
  have hneg : ((-1 : ℝ) • (geodesicFlow (⟨q, v⟩ : TM) t₀).2 : E) =
      -(geodesicFlow (⟨q, v⟩ : TM) t₀).2 := neg_one_smul ℝ _
  show τ ∈ geodesicDomain (geodesicFlow (⟨q, v⟩ : TM) t₀).1
    ((-1 : ℝ) • (geodesicFlow (⟨q, v⟩ : TM) t₀).2) ↔ _
  rw [hneg]
  exact h

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- Localizes IC `tnorm_revPt` (`ConjugateSymm.lean:109`). -/
theorem tnorm_localRevPt_of_dom {q : M} {t₀ : ℝ} {v : E} (ht₀ : t₀ ∈ geodesicDomain q v) :
    @norm (TangentSpace 𝓘(ℝ, E) (localRevPt q t₀ v).1) _ (localRevPt q t₀ v).2 =
      @norm (TangentSpace 𝓘(ℝ, E) q) _ v := by
  have h1 := tnorm_smul (E := E) (localRevPt q t₀ v).1 (-1 : ℝ)
    ((geodesicFlow (⟨q, v⟩ : TM) t₀).2 : E)
  have h2 := tnorm_geodesicFlow_of_dom (p := q) (v := v) ht₀
  rw [abs_neg, abs_one, one_mul] at h1
  exact h1.trans h2

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- `Ψ_τ = π ∘ Φ_τ` is smooth at every `ξ` with `τ ∈ geodesicDomain ξ` (localizes IC
`contMDiff_geodesicFlow_proj`, `ConjugateSymm.lean:50`). -/
theorem contMDiffAt_geodesicFlow_proj_of_dom {ξ : TM} {τ : ℝ}
    (h : τ ∈ geodesicDomain ξ.1 ξ.2) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (fun ξ : TM ↦ (geodesicFlow ξ τ).1) ξ :=
  (contMDiff_proj (TangentSpace 𝓘(ℝ, E) : M → Type _)).contMDiffAt.comp ξ
    ((contMDiffOn_geodesicFlow τ).contMDiffAt
      ((isOpen_setOf_mem_geodesicDomain τ).mem_nhds h))

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- The curve `σ ↦ N Φ_{t₀}(q, θ + σ a)` in `TM` is smooth at `0` (localizes IC
`contMDiff_reverseCurve`, `ConjugateSymm.lean:117`). -/
theorem contMDiffAt_localReverseCurve (q : M) (θ a : E) {t₀ : ℝ}
    (h : t₀ ∈ geodesicDomain q θ) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent ∞ (fun σ : ℝ ↦ localRevPt q t₀ (θ + σ • a)) 0 := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun σ : ℝ ↦ θ + σ • a) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have hF : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun ξ : TM ↦ geodesicFlow ξ t₀) (⟨q, θ + (0 : ℝ) • a⟩ : TM) := by
    have : (⟨q, θ + (0 : ℝ) • a⟩ : TM) = ⟨q, θ⟩ := by rw [zero_smul, add_zero]
    rw [this]
    exact (contMDiffOn_geodesicFlow t₀).contMDiffAt
      ((isOpen_setOf_mem_geodesicDomain t₀).mem_nhds h)
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent ∞
      (fun σ : ℝ ↦ geodesicFlow (⟨q, θ + σ • a⟩ : TM) t₀) 0 :=
    ContMDiffAt.comp (x := (0 : ℝ)) hF ((contMDiff_tangentBundle_mk (E := E) (M := M) q).comp h1 0)
  exact (contMDiff_tangent_smul (E := E) (M := M)).contMDiffAt.comp (0 : ℝ)
    (h3.prodMk (contMDiffAt_const (c := (-1 : ℝ))))

/-- **Endpoint non-conjugacy along a reversed minimizing segment** (`_of_dom`). Localizes IC
`injective_dExp_reverse` (`IntermediateCurvature/Geometry/ConjugateSymm.lean:149`):
`[CompleteSpace M]` is replaced by `s ∈ geodesicDomain x ν`. If `sν ∈ segDom x` (`ν` unit) and
`0 < t₀ < s`, then, with `q = γ(t₀)`, `θ = -γ'(t₀)`, `D exp_q(t₀θ)` is injective. -/
theorem injective_dExp_reverse_of_dom {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {x : M} {ν : E}
    (hν : @norm (TangentSpace 𝓘(ℝ, E) x) _ ν = 1) {s t₀ : ℝ} (hs : (s • ν : E) ∈ segDom E x)
    (hdoms : s ∈ geodesicDomain x ν) (ht₀ : t₀ ∈ Ioo 0 s) :
    Injective (dExp (E := E) (geodesicFlow (⟨x, ν⟩ : TM) t₀).1
      (t₀ • (-(geodesicFlow (⟨x, ν⟩ : TM) t₀).2) : E)) := by
  set q : M := (geodesicFlow (⟨x, ν⟩ : TM) t₀).1 with hq
  set θ : E := -(geodesicFlow (⟨x, ν⟩ : TM) t₀).2 with hθdef
  have hs0 : 0 ≤ s := (ht₀.1.trans ht₀.2).le
  have hdomt₀ : t₀ ∈ geodesicDomain x ν :=
    (ordConnected_geodesicDomain x ν).out (zero_mem_geodesicDomain x ν) hdoms
      ⟨ht₀.1.le, ht₀.2.le⟩
  have hdomq' : ∀ τ, τ ∈ geodesicDomain q θ ↔ t₀ - τ ∈ geodesicDomain x ν :=
    mem_geodesicDomain_reverse_iff (⟨x, ν⟩ : TM) hdomt₀
  have hdomq : t₀ ∈ geodesicDomain q θ :=
    (hdomq' t₀).mpr (by rw [sub_self]; exact zero_mem_geodesicDomain x ν)
  have hdomqs : ∀ τ, 0 ≤ τ → τ ≤ t₀ → τ ∈ geodesicDomain q θ := fun τ h0 h1 ↦
    (hdomq' τ).mpr ((ordConnected_geodesicDomain x ν).out (zero_mem_geodesicDomain x ν) hdomt₀
      ⟨by linarith, by linarith⟩)
  have hhalf : t₀ / 2 ∈ geodesicDomain q θ := hdomqs _ (by linarith [ht₀.1]) (by linarith [ht₀.1])
  have hrev0 : ∀ τ, τ ∈ geodesicDomain q θ → geodesic q θ τ = geodesic x ν (t₀ - τ) :=
    fun τ hτ ↦ geodesic_reverse_of_dom (⟨x, ν⟩ : TM) hdomt₀ ((hdomq' τ).mp hτ)
  obtain ⟨hθ, hxq, hsegq, -⟩ := reverse_facts_of_dom hν hs hdoms ht₀
  have hinjq := injective_dExp_of_segDom_of_dom hdim hθ hsegq hdomq (t := t₀ / 2)
    ⟨half_pos ht₀.1, half_lt_self ht₀.1⟩
  refine (injective_iff_map_eq_zero (dExp q (t₀ • θ : E))).mpr fun (a : E) ha ↦ ?_
  by_contra ha0
  have hevq : ∀ τ, τ ∈ geodesicDomain q θ → ∀ᶠ σ : ℝ in 𝓝 0, τ ∈ geodesicDomain q (θ + σ • a) :=
    fun τ hτ ↦ eventually_mem_geodesicDomain_add_smul q θ a hτ
  -- the reversed curve in `TM`
  set c₁ : ℝ → TM := fun σ ↦ localRevPt q t₀ (θ + σ • a) with hc₁
  have hc₁s : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent ∞ c₁ 0 :=
    contMDiffAt_localReverseCurve q θ a hdomq
  have hc₁c : ContinuousAt c₁ 0 := hc₁s.continuousAt
  set ξ₁ : TM := localRevPt q t₀ θ with hξ₁
  have hc₁0 : c₁ 0 = ξ₁ := by
    show localRevPt q t₀ (θ + (0 : ℝ) • a) = localRevPt q t₀ θ
    rw [zero_smul, add_zero]
  have hdomξ : ∀ τ, τ ∈ geodesicDomain ξ₁.1 ξ₁.2 ↔ τ ∈ geodesicDomain x ν := fun τ ↦
    (mem_geodesicDomain_localRevPt_iff hdomq τ).trans
      ((hdomq' (t₀ - τ)).trans (by rw [sub_sub_cancel]))
  obtain ⟨ν₁, hν₁def⟩ : ∃ v : E, v = ξ₁.2 := ⟨_, rfl⟩
  have hξ₁eta : ξ₁ = (⟨ξ₁.1, ν₁⟩ : TM) := by rw [hν₁def]
  have hdom1 : ∀ τ, τ ∈ geodesicDomain ξ₁.1 ν₁ ↔ τ ∈ geodesicDomain x ν := fun τ ↦ by
    rw [hν₁def]; exact hdomξ τ
  have hgeo₁ : ∀ τ, τ ∈ geodesicDomain x ν →
      geodesic (E := E) ξ₁.1 ν₁ τ = geodesic x ν τ := fun τ hτ ↦ by
    have h2 : t₀ - τ ∈ geodesicDomain q θ :=
      (hdomq' (t₀ - τ)).mpr (by rwa [sub_sub_cancel])
    rw [hν₁def, hξ₁, geodesic_localRevPt_of_dom hdomq h2, hrev0 _ h2, sub_sub_cancel]
  have hξ₁x : ξ₁.1 = x :=
    ((geodesic_zero (E := E) ξ₁.1 ν₁).symm.trans
      (hgeo₁ 0 (zero_mem_geodesicDomain x ν))).trans (geodesic_zero (E := E) x ν)
  have hν₁ : @norm (TangentSpace 𝓘(ℝ, E) ξ₁.1) _ ν₁ = 1 := by
    rw [hν₁def, hξ₁, tnorm_localRevPt_of_dom hdomq]; exact hθ
  have hseg₁ : (s • ν₁ : E) ∈ segDom E ξ₁.1 := by
    show edist ξ₁.1 (expMap (E := E) ξ₁.1 (s • ν₁ : E)) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) ξ₁.1) _ (s • ν₁ : E))
    have hs' : edist x (expMap (E := E) x (s • ν : E)) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) x) _ (s • ν : E)) := hs
    rw [tnorm_unit_smul ξ₁.1 hν₁ hs0]
    refine (congrArg (edist ξ₁.1)
      ((expMap_smul ((hdom1 s).mpr hdoms)).trans (hgeo₁ s hdoms))).trans ?_
    rw [hξ₁x]
    exact (congrArg (edist x) (expMap_smul hdoms).symm).trans
      (hs'.trans (by rw [tnorm_unit_smul x hν hs0]))
  have hinjx := injective_dExp_of_segDom_of_dom hdim hν₁ hseg₁ ((hdom1 s).mpr hdoms) ht₀
  -- the chart derivative of `c₁`
  set κ := extChartAt 𝓘(ℝ, E).tangent ξ₁ with hκ
  have hdiff : DifferentiableAt ℝ (fun σ ↦ κ (c₁ σ)) 0 := by
    have h := (hc₁s.mdifferentiableAt (by simp)).differentiableWithinAt_writtenInExtChartAt
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, hc₁0] at h
    exact h.differentiableAt univ_mem
  set D := deriv (fun σ ↦ κ (c₁ σ)) 0 with hDdef
  have hD : HasDerivAt (fun σ ↦ κ (c₁ σ)) D 0 := hdiff.hasDerivAt
  have hξ₁q : expMap (E := E) q (t₀ • θ : E) = ξ₁.1 := hxq.trans hξ₁x.symm
  have hza : dExp q (t₀ • θ : E) (t₀ • a) = 0 :=
    ((dExp q (t₀ • θ : E)).map_smul t₀ a).trans
      ((congrArg (fun z ↦ t₀ • z) ha).trans (smul_zero t₀))
  have hD1 : D.1 = 0 := by
    have h1 : HasDerivAt (fun σ ↦ (κ (c₁ σ)).1) D.1 0 :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt 0 hD
    have hx' : expMap (E := E) q (t₀ • θ : E) ∈ (chartAt E ξ₁.1).source := by
      rw [hξ₁q]; exact mem_chart_source E _
    have hv : (⟨q, t₀ • θ⟩ : TM) ∈ expDomain E M := smul_mem_expDomain_iff.mpr hdomq
    have h := hasDerivAt_chart_expMap_line (a := a) hv hx'
    rw [hza] at h
    refine h1.unique ((h.congr_deriv (map_zero _)).congr_of_eventuallyEq ?_)
    filter_upwards [hevq t₀ hdomq] with σ hσ
    show (κ (c₁ σ)).1 = extChartAt 𝓘(ℝ, E) ξ₁.1 (expMap (E := E) q (t₀ • (θ + σ • a) : E))
    rw [hκ, extChartAt_tangent_apply]
    show extChartAt 𝓘(ℝ, E) ξ₁.1 (localRevPt q t₀ (θ + σ • a)).1 = _
    exact congrArg _ (expMap_smul hσ).symm
  -- the fibre curve `c₂`
  set c₂ : ℝ → TM := fun σ ↦ ⟨ξ₁.1, ν₁ + σ • D.2⟩ with hc₂
  have hc₂c : ContinuousAt c₂ 0 :=
    ((contMDiff_tangentBundle_mk (E := E) (M := M) ξ₁.1).continuous.comp
      (by fun_prop : Continuous fun σ : ℝ ↦ (ν₁ + σ • D.2 : E))).continuousAt
  have hc₂0 : c₂ 0 = ξ₁ := by
    show (⟨ξ₁.1, ν₁ + (0 : ℝ) • D.2⟩ : TM) = ξ₁
    rw [zero_smul, add_zero, ← hξ₁eta]
  have hD₂ : HasDerivAt (fun σ ↦ κ (c₂ σ)) D 0 := by
    have h := HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (extChartAt 𝓘(ℝ, E) ξ₁.1 ξ₁.1))
      (((hasDerivAt_id' (0 : ℝ)).smul_const D.2).const_add ν₁)
    refine (HasDerivAt.congr_deriv h (Prod.ext (by simp [hD1]) (one_smul ℝ _))).congr_of_eventuallyEq
      (Eventually.of_forall fun σ ↦ ?_)
    show κ (c₂ σ) = (extChartAt 𝓘(ℝ, E) ξ₁.1 ξ₁.1, ν₁ + σ • D.2)
    rw [hκ, extChartAt_tangent_apply]
    exact Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source _))
  -- comparison at `τ = t₀`
  have hdomt₁ : t₀ ∈ geodesicDomain ξ₁.1 ν₁ := (hdom1 t₀).mpr hdomt₀
  have hΨ := (contMDiffAt_geodesicFlow_proj_of_dom ((hdomξ t₀).mpr hdomt₀)).mdifferentiableAt
    (by simp)
  have L1 := hasDerivAt_chart_comp_tangent hΨ hc₁c hc₁0 hD
  have L2 := hasDerivAt_chart_comp_tangent hΨ hc₂c hc₂0 hD₂
  have hΨξ : expMap (E := E) ξ₁.1 (t₀ • ν₁ : E) = (geodesicFlow ξ₁ t₀).1 :=
    (expMap_smul hdomt₁).trans (by
      show geodesic (E := E) ξ₁.1 ν₁ t₀ = geodesic ξ₁.1 ξ₁.2 t₀
      rw [hν₁def])
  have hconst : (fun _ : ℝ ↦ extChartAt 𝓘(ℝ, E) (geodesicFlow ξ₁ t₀).1 q) =ᶠ[𝓝 0]
      (fun σ ↦ extChartAt 𝓘(ℝ, E) (geodesicFlow ξ₁ t₀).1 (geodesicFlow (c₁ σ) t₀).1) := by
    filter_upwards [hevq t₀ hdomq] with σ hσ
    show _ = extChartAt 𝓘(ℝ, E) _ (geodesic (localRevPt q t₀ (θ + σ • a)).1
      (localRevPt q t₀ (θ + σ • a)).2 t₀)
    rw [geodesic_localRevPt_of_dom hσ (by rw [sub_self]; exact zero_mem_geodesicDomain _ _),
      sub_self]
    exact congrArg _ (geodesic_zero (E := E) q _).symm
  have hLD := (L1.congr_of_eventuallyEq hconst).unique (hasDerivAt_const _ _)
  have hx2 : expMap (E := E) ξ₁.1 (t₀ • ν₁ : E) ∈ (chartAt E (geodesicFlow ξ₁ t₀).1).source := by
    rw [hΨξ]; exact mem_chart_source E _
  have h3 := hasDerivAt_chart_expMap_line (a := D.2)
    (smul_mem_expDomain_iff.mpr hdomt₁) hx2
  have h4 := L2.unique (h3.congr_of_eventuallyEq (by
    filter_upwards [eventually_mem_geodesicDomain_add_smul ξ₁.1 ν₁ D.2 hdomt₁] with σ hσ
    show extChartAt 𝓘(ℝ, E) _ (geodesic (E := E) ξ₁.1 (ν₁ + σ • D.2) t₀) = _
    exact congrArg _ (expMap_smul hσ).symm))
  rw [hLD] at h4
  have hD2 : D.2 = 0 := by
    have h4' := (h4.trans (tangentCoordChange_eq_self_of_eq (E := E) hΨξ _)).trans
      ((dExp ξ₁.1 (t₀ • ν₁ : E)).map_smul t₀ D.2)
    have h6 := (smul_eq_zero.mp h4'.symm).resolve_left ht₀.1.ne'
    exact hinjx (h6.trans (map_zero _).symm)
  have hD0 : D = 0 := Prod.ext hD1 hD2
  -- comparison at `τ = t₀ / 2`
  have e : t₀ - t₀ / 2 = t₀ / 2 := by ring
  have hΨ' := (contMDiffAt_geodesicFlow_proj_of_dom (ξ := ξ₁) (τ := t₀ / 2)
    ((hdomξ _).mpr ((ordConnected_geodesicDomain x ν).out (zero_mem_geodesicDomain x ν) hdomt₀
      ⟨by linarith [ht₀.1], by linarith [ht₀.1]⟩))).mdifferentiableAt (by simp)
  have L3 := hasDerivAt_chart_comp_tangent hΨ' hc₁c hc₁0 hD
  rw [hD0, map_zero] at L3
  have hΨ'ξ : expMap (E := E) q ((t₀ / 2) • θ : E) = (geodesicFlow ξ₁ (t₀ / 2)).1 :=
    (expMap_smul hhalf).trans (by
      show _ = geodesic (localRevPt q t₀ θ).1 (localRevPt q t₀ θ).2 (t₀ / 2)
      rw [geodesic_localRevPt_of_dom hdomq (by rw [e]; exact hhalf), e])
  have hx3 : expMap (E := E) q ((t₀ / 2) • θ : E) ∈
      (chartAt E (geodesicFlow ξ₁ (t₀ / 2)).1).source := by
    rw [hΨ'ξ]; exact mem_chart_source E _
  have h6 := hasDerivAt_chart_expMap_line (a := a)
    (smul_mem_expDomain_iff.mpr hhalf) hx3
  have h7 := L3.unique (h6.congr_of_eventuallyEq (by
    filter_upwards [hevq t₀ hdomq, hevq (t₀ / 2) hhalf] with σ h1 h2
    show extChartAt 𝓘(ℝ, E) _ (geodesic (localRevPt q t₀ (θ + σ • a)).1
      (localRevPt q t₀ (θ + σ • a)).2 (t₀ / 2)) = _
    rw [geodesic_localRevPt_of_dom h1 (by rw [e]; exact h2), e]
    exact congrArg _ (expMap_smul h2).symm))
  have h7' := (h7.trans (tangentCoordChange_eq_self_of_eq (E := E) hΨ'ξ _)).trans
    ((dExp q ((t₀ / 2) • θ : E)).map_smul (t₀ / 2) a)
  have h8 := (smul_eq_zero.mp h7'.symm).resolve_left (half_pos ht₀.1).ne'
  exact ha0 (hinjq (h8.trans (map_zero _).symm))

/-- **The reversed segment, packaged** (`_of_dom`). Localizes IC `exists_reverse`
(`IntermediateCurvature/Analysis/LaplacianComparison.lean:78`): `[CompleteSpace M]` is replaced by
`s ∈ geodesicDomain x ν`. A base point `q` and a unit `θ ∈ T_qM` with `exp_q(t₀ θ) = x`,
`t₀ θ ∈ segDom q`, `d(q, γ(s)) = s - t₀` and `D exp_q(t₀ θ)` injective. The conclusion also records
`t₀ ∈ geodesicDomain q θ` (needed by the consumers; IC has it from completeness). -/
theorem exists_reverse_of_dom {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {x : M} {ν : E}
    (hν : @norm (TangentSpace 𝓘(ℝ, E) x) _ ν = 1) {s t₀ : ℝ} (hs : (s • ν : E) ∈ segDom E x)
    (hdoms : s ∈ geodesicDomain x ν) (ht₀ : t₀ ∈ Ioo 0 s) :
    ∃ (q : M) (θ : E), @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1 ∧
      expMap (E := E) q (t₀ • θ : E) = x ∧ (t₀ • θ : E) ∈ segDom E q ∧
      edist q (expMap (E := E) x (s • ν : E)) = ENNReal.ofReal (s - t₀) ∧
      Injective (dExp q (t₀ • θ : E)) ∧ t₀ ∈ geodesicDomain q θ := by
  obtain ⟨h1, h2, h3, h4⟩ := reverse_facts_of_dom hν hs hdoms ht₀
  have hdomt₀ : t₀ ∈ geodesicDomain x ν :=
    (ordConnected_geodesicDomain x ν).out (zero_mem_geodesicDomain x ν) hdoms
      ⟨ht₀.1.le, ht₀.2.le⟩
  refine ⟨_, _, h1, h2, h3, h4, injective_dExp_reverse_of_dom hdim hν hs hdoms ht₀, ?_⟩
  exact (mem_geodesicDomain_reverse_iff (⟨x, ν⟩ : TM) hdomt₀ t₀).mpr
    (by rw [sub_self]; exact zero_mem_geodesicDomain x ν)

end RicciGeometry
