module

public import IntermediateCurvature.Geometry.Geodesic

/-!
# Maximal geodesics

Let `M` be a Riemannian manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional, `M` Hausdorff).
For `p : M` and `v : T_pM` we construct the **maximal geodesic** with initial data `(p, v)`.

* `IsGeodesicFrom p v I γ`: `I` is an open interval (open preconnected subset of `ℝ`) containing
  `0`, `γ` is a geodesic on `I` (`IsGeodesicOn`), `γ 0 = p` and `γ'(0) = v` (manifold derivative).
* `geodesicDomain p v`: the union of all such `I`, an open interval containing `0`.
* `geodesic p v`: the maximal geodesic, defined on `geodesicDomain p v` by gluing (any two
  geodesics with the same initial data agree on the intersection of their domains). Its value
  outside `geodesicDomain p v` is the junk value `p`; every result below about `geodesic p v t`
  carries the hypothesis `t ∈ geodesicDomain p v`.

Main results:
* `isGeodesicFrom_geodesic`: the maximal geodesic is a geodesic with initial data `(p, v)` on
  `geodesicDomain p v`;
* `IsGeodesicFrom.subset_geodesicDomain`, `IsGeodesicFrom.eqOn_geodesic`: **maximality and
  uniqueness** — every geodesic with initial data `(p, v)` on an open interval `I ∋ 0` is the
  restriction of `geodesic p v`, and `I ⊆ geodesicDomain p v`;
* `mem_geodesicDomain_smul_iff`, `geodesic_smul`: **homogeneity**
  `γ_{p,cv}(t) = γ_{p,v}(ct)` (with `t ∈ dom γ_{p,cv} ↔ ct ∈ dom γ_{p,v}`);
* `geodesicFlow q t = (γ_q(t), γ_q'(t)) ∈ TM` and the **flow property**
  `mem_geodesicDomain_geodesicFlow_iff`, `geodesicFlow_geodesicFlow`.

Auxiliary: `christoffel_smul` (`Γ(cv, cv) = c² Γ(v, v)`), `IsChartGeodesicAt.comp_affine` and
`IsGeodesicOn.comp_affine` (affine reparametrizations of geodesics are geodesics),
`IsChartGeodesicAt.congr_of_eventuallyEq` (locality), `IsGeodesicOn.eqOn_of_isPreconnected`.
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

/-! ### Homogeneity of the Christoffel form -/

/-- `Γ(y)(cv, cv) = c² Γ(y)(v, v)`. -/
theorem christoffel_smul {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (c : ℝ)
    (v : E) : christoffel x₀ y (c • v) = (c ^ 2) • christoffel x₀ y v := by
  refine ((eq_christoffel_iff hy (c • v) _).mpr fun z ↦ ?_).symm
  rw [map_smul, smul_apply, chartMetric_christoffel hy]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-! ### Locality and affine reparametrization -/

section Reparam

variable {x₀ : M} {γ γ₁ γ₂ : ℝ → M} {t : ℝ}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The geodesic equation at `t` only depends on the germ of the curve at `t`. -/
theorem IsChartGeodesicAt.congr_of_eventuallyEq (h : IsChartGeodesicAt E x₀ γ₁ t)
    (he : γ₁ =ᶠ[𝓝 t] γ₂) : IsChartGeodesicAt E x₀ γ₂ t := by
  have hc : chartCurve E x₀ γ₁ =ᶠ[𝓝 t] chartCurve E x₀ γ₂ := he.fun_comp _
  have hd : deriv (chartCurve E x₀ γ₁) =ᶠ[𝓝 t] deriv (chartCurve E x₀ γ₂) := hc.deriv
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1, he.eventuallyEq_nhds, hc.eventuallyEq_nhds] with s hs hes hcs
    refine ⟨by rw [← hes.self_of_nhds]; exact hs.1, ?_⟩
    rw [← hcs.deriv_eq]
    exact hs.2.congr_of_eventuallyEq hcs.symm
  · rw [← hc.self_of_nhds, ← hd.self_of_nhds]
    exact h.2.congr_of_eventuallyEq hd.symm

/-- **Affine reparametrization**: if `γ` satisfies the geodesic equation at `a + c t`, then
`τ ↦ γ (a + c τ)` satisfies it at `t` (any `c`, including `c = 0`). -/
theorem IsChartGeodesicAt.comp_affine {a c : ℝ} (h : IsChartGeodesicAt E x₀ γ (a + c * t)) :
    IsChartGeodesicAt E x₀ (fun τ ↦ γ (a + c * τ)) t := by
  set A : ℝ → ℝ := fun τ ↦ a + c * τ with hA
  have hAd : ∀ τ, HasDerivAt A c τ := fun τ ↦
    (((hasDerivAt_id' τ).const_mul c).const_add a).congr_deriv (mul_one c)
  have hAt : Tendsto A (𝓝 t) (𝓝 (A t)) := (hAd t).continuousAt.tendsto
  have hev := hAt.eventually h.1
  have hcomp : chartCurve E x₀ (fun τ ↦ γ (a + c * τ)) = chartCurve E x₀ γ ∘ A := rfl
  have hd : ∀ᶠ τ in 𝓝 t, HasDerivAt (chartCurve E x₀ (fun τ ↦ γ (a + c * τ)))
      (c • deriv (chartCurve E x₀ γ) (A τ)) τ := by
    filter_upwards [hev] with τ hτ
    rw [hcomp]
    exact hτ.2.scomp τ (hAd τ)
  have hderiv : deriv (chartCurve E x₀ (fun τ ↦ γ (a + c * τ))) =ᶠ[𝓝 t]
      fun τ ↦ c • deriv (chartCurve E x₀ γ) (A τ) :=
    hd.mono fun τ hτ ↦ hτ.deriv
  refine ⟨?_, ?_⟩
  · filter_upwards [hev, hd] with τ hτ hτ'
    refine ⟨hτ.1, ?_⟩
    rw [hτ'.deriv]
    exact hτ'
  · have h2 : HasDerivAt (fun τ ↦ c • deriv (chartCurve E x₀ γ) (A τ))
        (c • (c • -christoffel x₀ (chartCurve E x₀ γ (A t)) (deriv (chartCurve E x₀ γ) (A t))))
        t :=
      (h.2.scomp t (hAd t)).const_smul c
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq hderiv
    rw [hderiv.self_of_nhds]
    change _ = -christoffel x₀ (chartCurve E x₀ γ (A t)) (c • deriv (chartCurve E x₀ γ) (A t))
    rw [christoffel_smul h.chartCurve_mem_target, smul_smul, smul_neg, ← pow_two]

/-- Affine reparametrizations of geodesics are geodesics. -/
theorem IsGeodesicOn.comp_affine {s : Set ℝ} (h : IsGeodesicOn E γ s) (a c : ℝ) :
    IsGeodesicOn E (fun τ ↦ γ (a + c * τ)) ((fun τ ↦ a + c * τ) ⁻¹' s) :=
  fun _ ht x₀ hx ↦ (h _ ht x₀ hx).comp_affine

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Chain rule for the manifold velocity under an affine reparametrization. -/
theorem hasMFDerivAt_comp_affine {a c t' : ℝ} {v w : E}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t' ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (ht : a + c * t = t') (hw : c • v = w) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun τ ↦ γ (a + c * τ)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
  subst ht hw
  have hAd : HasDerivAt (fun τ : ℝ ↦ a + c * τ) c t :=
    (((hasDerivAt_id' t).const_mul c).const_add a).congr_deriv (mul_one c)
  have hA : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ ↦ a + c * τ) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight c) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hAd.hasFDerivAt
  refine (h.comp t hA).congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_)
  change (r • c) • v = r • c • v
  exact smul_assoc r c v

/-- An affine preimage of an order-connected subset of `ℝ` is order-connected. -/
lemma ordConnected_preimage_affine {s : Set ℝ} (hs : OrdConnected s) (a c : ℝ) :
    OrdConnected ((fun τ ↦ a + c * τ) ⁻¹' s) := by
  refine ⟨fun x hx y hy z hz ↦ hs.uIcc_subset hx hy ?_⟩
  rcases le_total 0 c with hc | hc
  · exact Set.Icc_subset_uIcc ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  · exact Set.Icc_subset_uIcc' ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩

lemma isPreconnected_preimage_affine {s : Set ℝ} (hs : IsPreconnected s) (a c : ℝ) :
    IsPreconnected ((fun τ ↦ a + c * τ) ⁻¹' s) :=
  (ordConnected_preimage_affine (isPreconnected_iff_ordConnected.mp hs) a c).isPreconnected

lemma isOpen_preimage_affine {s : Set ℝ} (hs : IsOpen s) (a c : ℝ) :
    IsOpen ((fun τ ↦ a + c * τ) ⁻¹' s) :=
  hs.preimage (continuous_const.add (continuous_const.mul continuous_id))

end Reparam

/-! ### Uniqueness on open preconnected sets -/

/-- **Uniqueness of geodesics on an open preconnected set**: two geodesics on `s` with the same
position and velocity at some `t₀ ∈ s` coincide on `s`. -/
theorem IsGeodesicOn.eqOn_of_isPreconnected [T2Space M] {γ₁ γ₂ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    {p : M} {v : TangentSpace 𝓘(ℝ, E) p} (hs : IsOpen s) (hs' : IsPreconnected s)
    (h₁ : IsGeodesicOn E γ₁ s) (h₂ : IsGeodesicOn E γ₂ s) (ht₀ : t₀ ∈ s)
    (hp₁ : γ₁ t₀ = p) (hp₂ : γ₂ t₀ = p)
    (hv₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₁ t₀ ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hv₂ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₂ t₀ ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    EqOn γ₁ γ₂ s := by
  set U : Set ℝ := {t | γ₁ =ᶠ[𝓝 t] γ₂} with hU
  have hUopen : IsOpen U := isOpen_setOfPred_eventually_nhds
  have ht₀U : t₀ ∈ U := by
    refine h₁.eventuallyEq hs h₂ ht₀ (hp₁.trans hp₂.symm) ?_
    have d₁ := hasDerivAt_chartCurve_of_hasMFDerivAt hv₁
    have d₂ := hasDerivAt_chartCurve_of_hasMFDerivAt hv₂
    rw [hp₁] at d₁ ⊢
    rw [hp₂] at d₂
    rw [d₁.deriv, d₂.deriv]
  have hclosed : closure U ∩ s ⊆ U := by
    rintro t ⟨htU, ht⟩
    have hfreq : ∃ᶠ s in 𝓝 t, s ∈ U := mem_closure_iff_frequently.mp htU
    have c₁ := (h₁ t ht (γ₁ t) (mem_chart_source E _)).continuousAt
    have c₂ := (h₂ t ht (γ₂ t) (mem_chart_source E _)).continuousAt
    have hp : γ₁ t = γ₂ t :=
      tendsto_nhds_unique_of_frequently_eq c₁ c₂ (hfreq.mono fun s hs ↦ hs.self_of_nhds)
    refine h₁.eventuallyEq hs h₂ ht hp ?_
    have g₁ := h₁ t ht (γ₁ t) (mem_chart_source E _)
    have g₂ := h₂ t ht (γ₁ t) (hp ▸ mem_chart_source E _)
    exact tendsto_nhds_unique_of_frequently_eq g₁.2.continuousAt g₂.2.continuousAt
      (hfreq.mono fun s hs ↦ (hs.fun_comp (extChartAt 𝓘(ℝ, E) (γ₁ t))).deriv_eq)
  have hsub : s ⊆ U := hs'.subset_of_closure_inter_subset hUopen ⟨t₀, ht₀, ht₀U⟩ hclosed
  exact fun t ht ↦ (hsub ht).self_of_nhds

/-! ### Geodesics with given initial data -/

/-- `γ` is a geodesic on the open interval `I ∋ 0` (an open preconnected subset of `ℝ`) with
`γ 0 = p` and initial velocity `γ'(0) = v`. -/
structure IsGeodesicFrom (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (I : Set ℝ) (γ : ℝ → M) :
    Prop where
  isOpen : IsOpen I
  isPreconnected : IsPreconnected I
  zero_mem : (0 : ℝ) ∈ I
  isGeodesicOn : IsGeodesicOn E γ I
  apply_zero : γ 0 = p
  hasMFDerivAt : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v)

section Maximal

variable [T2Space M] {p : M} {v : TangentSpace 𝓘(ℝ, E) p} {I J : Set ℝ} {γ β : ℝ → M}

/-- Two geodesics with the same initial data agree on the intersection of their domains. -/
theorem IsGeodesicFrom.eqOn (h₁ : IsGeodesicFrom p v I γ) (h₂ : IsGeodesicFrom p v J β) :
    EqOn γ β (I ∩ J) := by
  have hc : IsPreconnected (I ∩ J) := isPreconnected_iff_ordConnected.mpr
    ((isPreconnected_iff_ordConnected.mp h₁.isPreconnected).inter
      (isPreconnected_iff_ordConnected.mp h₂.isPreconnected))
  exact IsGeodesicOn.eqOn_of_isPreconnected (h₁.isOpen.inter h₂.isOpen) hc
    (fun t ht ↦ h₁.isGeodesicOn t ht.1) (fun t ht ↦ h₂.isGeodesicOn t ht.2)
    ⟨h₁.zero_mem, h₂.zero_mem⟩ h₁.apply_zero h₂.apply_zero h₁.hasMFDerivAt h₂.hasMFDerivAt

omit [T2Space M] in
/-- Local existence, in the form of `IsGeodesicFrom`. -/
theorem exists_isGeodesicFrom (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, IsGeodesicFrom p v (Ioo (-ε) ε) γ := by
  obtain ⟨ε, hε, γ, h0, hv, hg⟩ := exists_isGeodesicOn p v
  exact ⟨ε, hε, γ, isOpen_Ioo, isPreconnected_Ioo, ⟨by linarith, hε⟩, hg, h0, hv⟩

/-- The **maximal domain** of the geodesic with initial data `(p, v)`: the union of the domains
of all geodesics with these initial data (an open interval containing `0`, see
`isGeodesicFrom_geodesic`). -/
def geodesicDomain (p : M) (v : TangentSpace 𝓘(ℝ, E) p) : Set ℝ :=
  {t | ∃ I γ, IsGeodesicFrom p v I γ ∧ t ∈ I}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] in
lemma mem_geodesicDomain {t : ℝ} :
    t ∈ geodesicDomain p v ↔ ∃ I γ, IsGeodesicFrom p v I γ ∧ t ∈ I :=
  Iff.rfl

open scoped Classical in
/-- The **maximal geodesic** with initial data `(p, v)`: at `t ∈ geodesicDomain p v` it is the
value at `t` of any geodesic with initial data `(p, v)` whose domain contains `t` (well defined by
`IsGeodesicFrom.eqOn`). Outside `geodesicDomain p v` it takes the junk value `p`; all results
about it assume `t ∈ geodesicDomain p v`. -/
def geodesic (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (t : ℝ) : M :=
  if h : ∃ I γ, IsGeodesicFrom p v I γ ∧ t ∈ I then
    Classical.choose (Classical.choose_spec h) t
  else p

/-- On the domain of any geodesic with initial data `(p, v)`, `geodesic p v` is that geodesic. -/
theorem IsGeodesicFrom.geodesic_eq (h : IsGeodesicFrom p v I γ) {t : ℝ} (ht : t ∈ I) :
    geodesic p v t = γ t := by
  have hex : ∃ I γ, IsGeodesicFrom p v I γ ∧ t ∈ I := ⟨I, γ, h, ht⟩
  rw [geodesic, dite_eq_left hex]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  exact hspec.1.eqOn h ⟨hspec.2, ht⟩

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] in
/-- **Maximality**: the domain of every geodesic with initial data `(p, v)` is contained in
`geodesicDomain p v`. -/
theorem IsGeodesicFrom.subset_geodesicDomain (h : IsGeodesicFrom p v I γ) :
    I ⊆ geodesicDomain p v :=
  fun _ ht ↦ ⟨I, γ, h, ht⟩

/-- **Uniqueness**: every geodesic with initial data `(p, v)` is a restriction of
`geodesic p v`. -/
theorem IsGeodesicFrom.eqOn_geodesic (h : IsGeodesicFrom p v I γ) :
    EqOn γ (geodesic p v) I :=
  fun _ ht ↦ (h.geodesic_eq ht).symm

lemma IsGeodesicFrom.eventuallyEq_geodesic (h : IsGeodesicFrom p v I γ) {t : ℝ} (ht : t ∈ I) :
    geodesic p v =ᶠ[𝓝 t] γ :=
  Filter.eventually_of_mem (h.isOpen.mem_nhds ht) fun _ hs ↦ h.geodesic_eq hs

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] in
lemma ordConnected_geodesicDomain (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    OrdConnected (geodesicDomain p v) := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ?_⟩
  obtain ⟨I₁, γ₁, h₁, ht₁⟩ := ht₁
  obtain ⟨I₂, γ₂, h₂, ht₂⟩ := ht₂
  rcases le_total t 0 with h0 | h0
  · exact h₁.subset_geodesicDomain
      ((isPreconnected_iff_ordConnected.mp h₁.isPreconnected).out ht₁ h₁.zero_mem ⟨ht.1, h0⟩)
  · exact h₂.subset_geodesicDomain
      ((isPreconnected_iff_ordConnected.mp h₂.isPreconnected).out h₂.zero_mem ht₂ ⟨h0, ht.2⟩)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] in
lemma isOpen_geodesicDomain (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    IsOpen (geodesicDomain p v) :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨_, _, h, ht⟩ ↦
    Filter.mem_of_superset (h.isOpen.mem_nhds ht) h.subset_geodesicDomain

omit [T2Space M] in
lemma zero_mem_geodesicDomain (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    (0 : ℝ) ∈ geodesicDomain p v := by
  obtain ⟨ε, hε, γ, h⟩ := exists_isGeodesicFrom p v
  exact h.subset_geodesicDomain h.zero_mem

/-- **The maximal geodesic** is a geodesic with initial data `(p, v)` on the open interval
`geodesicDomain p v ∋ 0`. -/
theorem isGeodesicFrom_geodesic (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    IsGeodesicFrom p v (geodesicDomain p v) (geodesic p v) where
  isOpen := isOpen_geodesicDomain p v
  isPreconnected := (ordConnected_geodesicDomain p v).isPreconnected
  zero_mem := zero_mem_geodesicDomain p v
  isGeodesicOn := by
    rintro t ⟨I, γ, h, ht⟩ x₀ hx₀
    exact (h.isGeodesicOn t ht x₀ (by rwa [← h.geodesic_eq ht])).congr_of_eventuallyEq
      (h.eventuallyEq_geodesic ht).symm
  apply_zero := by
    obtain ⟨ε, hε, γ, h⟩ := exists_isGeodesicFrom p v
    rw [h.geodesic_eq h.zero_mem, h.apply_zero]
  hasMFDerivAt := by
    obtain ⟨ε, hε, γ, h⟩ := exists_isGeodesicFrom p v
    exact h.hasMFDerivAt.congr_of_eventuallyEq (h.eventuallyEq_geodesic h.zero_mem)

lemma geodesic_zero (p : M) (v : TangentSpace 𝓘(ℝ, E) p) : geodesic p v 0 = p :=
  (isGeodesicFrom_geodesic p v).apply_zero

lemma isGeodesicOn_geodesic (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    IsGeodesicOn E (geodesic p v) (geodesicDomain p v) :=
  (isGeodesicFrom_geodesic p v).isGeodesicOn

/-! ### Homogeneity -/

/-- `t ↦ γ_{p,v}(c t)` is a geodesic with initial data `(p, c v)`. -/
theorem isGeodesicFrom_smul (c : ℝ) :
    IsGeodesicFrom p (c • v) ((fun τ ↦ 0 + c * τ) ⁻¹' geodesicDomain p v)
      (fun τ ↦ geodesic p v (0 + c * τ)) where
  isOpen := isOpen_preimage_affine (isOpen_geodesicDomain p v) 0 c
  isPreconnected :=
    isPreconnected_preimage_affine (isGeodesicFrom_geodesic p v).isPreconnected 0 c
  zero_mem := by simpa using zero_mem_geodesicDomain p v
  isGeodesicOn := (isGeodesicOn_geodesic p v).comp_affine 0 c
  apply_zero := by simpa using geodesic_zero p v
  hasMFDerivAt :=
    hasMFDerivAt_comp_affine (isGeodesicFrom_geodesic p v).hasMFDerivAt (by simp) rfl

/-- **Homogeneity of the domain**: `t ∈ dom γ_{p,cv} ↔ c t ∈ dom γ_{p,v}`. -/
theorem mem_geodesicDomain_smul_iff (c t : ℝ) :
    t ∈ geodesicDomain p (c • v) ↔ c * t ∈ geodesicDomain p v := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ (isGeodesicFrom_smul c).subset_geodesicDomain (by simpa using ht)⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using zero_mem_geodesicDomain p v
  · have h := (isGeodesicFrom_smul (v := c • v) c⁻¹).subset_geodesicDomain
      (show 0 + c⁻¹ * (c * t) ∈ geodesicDomain p (c • v) by
        rwa [zero_add, ← mul_assoc, inv_mul_cancel₀ hc, one_mul])
    rwa [inv_smul_smul₀ hc] at h

/-- **Homogeneity**: `γ_{p,cv}(t) = γ_{p,v}(c t)`. -/
theorem geodesic_smul {c t : ℝ} (ht : c * t ∈ geodesicDomain p v) :
    geodesic p (c • v) t = geodesic p v (c * t) := by
  have := ((isGeodesicFrom_smul c).geodesic_eq (show t ∈ _ by simpa using ht))
  simpa using this

end Maximal

/-! ### Velocity and the geodesic flow on `TM` -/

variable (E) in
/-- The velocity of a curve `γ` at time `t`, read in the preferred chart at `γ t`
(for differentiable curves this is the manifold derivative, `IsGeodesicOn.hasMFDerivAt`). -/
def curveVel (γ : ℝ → M) (t : ℝ) : TangentSpace 𝓘(ℝ, E) (γ t) :=
  deriv (chartCurve E (γ t) γ) t

theorem IsGeodesicOn.hasMFDerivAt {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (h : IsGeodesicOn E γ s)
    (ht : t ∈ s) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVel E γ t)) :=
  have g := h t ht (γ t) (mem_chart_source E _)
  hasMFDerivAt_of_hasDerivAt_chartCurve g.continuousAt g.hasDerivAt

/-- The **geodesic flow** on `TM`: `geodesicFlow q t = (γ_q(t), γ_q'(t))` for the maximal
geodesic `γ_q` with initial data `q`. Meaningful for `t ∈ geodesicDomain q.1 q.2`. -/
def geodesicFlow (q : TangentBundle 𝓘(ℝ, E) M) (t : ℝ) : TangentBundle 𝓘(ℝ, E) M :=
  ⟨geodesic q.1 q.2 t, curveVel E (geodesic q.1 q.2) t⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma tangentBundle_mk_congr {a b : M} {u w : E} (h : a = b) (h' : u = w) :
    (⟨a, u⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨b, w⟩ := by
  subst h h'
  rfl

section Flow

variable [T2Space M] {q : TangentBundle 𝓘(ℝ, E) M} {s τ : ℝ}

/-- The time-shifted maximal geodesic `τ ↦ γ_q(s + τ)` is a geodesic with initial data
`geodesicFlow q s`. -/
theorem isGeodesicFrom_shift (hs : s ∈ geodesicDomain q.1 q.2) :
    IsGeodesicFrom (geodesicFlow q s).1 (geodesicFlow q s).2
      ((fun τ ↦ s + 1 * τ) ⁻¹' geodesicDomain q.1 q.2)
      (fun τ ↦ geodesic q.1 q.2 (s + 1 * τ)) where
  isOpen := isOpen_preimage_affine (isOpen_geodesicDomain _ _) s 1
  isPreconnected :=
    isPreconnected_preimage_affine (isGeodesicFrom_geodesic q.1 q.2).isPreconnected s 1
  zero_mem := by simpa using hs
  isGeodesicOn := (isGeodesicOn_geodesic q.1 q.2).comp_affine s 1
  apply_zero := by simp [geodesicFlow]
  hasMFDerivAt := hasMFDerivAt_comp_affine (a := s) (c := 1) (t := 0)
      ((isGeodesicOn_geodesic q.1 q.2).hasMFDerivAt hs) (by simp) (one_smul ℝ _)

/-- Flow property of the maximal geodesics, values. -/
theorem geodesic_geodesicFlow (hs : s ∈ geodesicDomain q.1 q.2)
    (hτ : s + τ ∈ geodesicDomain q.1 q.2) :
    geodesic (geodesicFlow q s).1 (geodesicFlow q s).2 τ = geodesic q.1 q.2 (s + τ) := by
  have := (isGeodesicFrom_shift hs).geodesic_eq (show τ ∈ _ by simpa using hτ)
  simpa using this

/-- Flow property of the maximal domains: `τ ∈ dom γ_{Φ_s q} ↔ s + τ ∈ dom γ_q`. -/
theorem mem_geodesicDomain_geodesicFlow_iff (hs : s ∈ geodesicDomain q.1 q.2) :
    τ ∈ geodesicDomain (geodesicFlow q s).1 (geodesicFlow q s).2 ↔
      s + τ ∈ geodesicDomain q.1 q.2 := by
  refine ⟨fun hτ ↦ ?_, fun hτ ↦ (isGeodesicFrom_shift hs).subset_geodesicDomain
    (by simpa using hτ)⟩
  set q' := geodesicFlow q s with hq'
  have hback : -s ∈ geodesicDomain q'.1 q'.2 :=
    (isGeodesicFrom_shift hs).subset_geodesicDomain
      (show s + 1 * -s ∈ geodesicDomain q.1 q.2 by
        simpa using zero_mem_geodesicDomain q.1 q.2)
  have hfrom : IsGeodesicFrom q.1 q.2 ((fun τ ↦ -s + 1 * τ) ⁻¹' geodesicDomain q'.1 q'.2)
      (fun τ ↦ geodesic q'.1 q'.2 (-s + 1 * τ)) := by
    have heq : (fun τ ↦ geodesic q'.1 q'.2 (-s + 1 * τ)) =ᶠ[𝓝 0] geodesic q.1 q.2 := by
      filter_upwards [(isOpen_geodesicDomain q.1 q.2).mem_nhds
        (zero_mem_geodesicDomain q.1 q.2)] with τ' hτ'
      rw [hq', geodesic_geodesicFlow hs (by simpa using hτ')]
      congr 1
      ring
    exact
      { isOpen := isOpen_preimage_affine (isOpen_geodesicDomain _ _) (-s) 1
        isPreconnected := isPreconnected_preimage_affine
          (isGeodesicFrom_geodesic q'.1 q'.2).isPreconnected (-s) 1
        zero_mem := by simpa using hback
        isGeodesicOn := (isGeodesicOn_geodesic q'.1 q'.2).comp_affine (-s) 1
        apply_zero := heq.self_of_nhds.trans (geodesic_zero _ _)
        hasMFDerivAt := (isGeodesicFrom_geodesic q.1 q.2).hasMFDerivAt.congr_of_eventuallyEq heq }
  have := hfrom.subset_geodesicDomain (show -s + 1 * (s + τ) ∈ geodesicDomain q'.1 q'.2 by
    rwa [one_mul, neg_add_cancel_left])
  exact this

/-- **Flow property** of the geodesic flow: `Φ_τ ∘ Φ_s = Φ_{s+τ}` on the maximal domains. -/
theorem geodesicFlow_geodesicFlow (hs : s ∈ geodesicDomain q.1 q.2)
    (hτ : s + τ ∈ geodesicDomain q.1 q.2) :
    geodesicFlow (geodesicFlow q s) τ = geodesicFlow q (s + τ) := by
  have hpt := geodesic_geodesicFlow hs hτ
  have heq : geodesic (geodesicFlow q s).1 (geodesicFlow q s).2 =ᶠ[𝓝 τ]
      fun τ' ↦ geodesic q.1 q.2 (s + τ') := by
    have hmem : (fun τ' ↦ s + τ') ⁻¹' geodesicDomain q.1 q.2 ∈ 𝓝 τ :=
      ((isOpen_geodesicDomain q.1 q.2).preimage (continuous_const.add continuous_id)).mem_nhds hτ
    filter_upwards [hmem] with τ' hτ'
    exact geodesic_geodesicFlow hs hτ'
  refine tangentBundle_mk_congr hpt ?_
  change deriv (chartCurve E (geodesic (geodesicFlow q s).1 (geodesicFlow q s).2 τ)
      (geodesic (geodesicFlow q s).1 (geodesicFlow q s).2)) τ =
    deriv (chartCurve E (geodesic q.1 q.2 (s + τ)) (geodesic q.1 q.2)) (s + τ)
  rw [hpt, (heq.fun_comp (extChartAt 𝓘(ℝ, E) (geodesic q.1 q.2 (s + τ)))).deriv_eq]
  exact deriv_comp_const_add (f := chartCurve E (geodesic q.1 q.2 (s + τ)) (geodesic q.1 q.2))
    (a := s) (x := τ)

end Flow

end IntermediateCurvature
