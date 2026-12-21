module

public import IntermediateCurvature.Geometry.CutLocus3
public import RicciGeometry.Manifold.LocalGeodesic

/-!
# Local Jacobi layer, part A: the radial variation and second-order touching

For Theorems 10.4, 11.1-11.3, this file
localizes `IntermediateCurvature/Geometry/CutLocus3.lean` (lines 56-190 and 290-415) and
`CutLocus2.lean:93`: `[CompleteSpace M]` is replaced by explicit domain hypotheses
`T ∈ geodesicDomain p θ`.

* `mem_jacobiDom_zero_of_dom`, `fderiv_jacobiMap_s_of_dom`, `fderiv_jacobiMap_t_of_dom`,
  `jacobiMap_zero_eq`, `jacobiGramEntry_eq_chartMetric_of_dom`,
  `hasDerivAt_jacobiGramEntry_chart_of_dom`, `chartMetric_jacCov_add_acc_of_dom`: the radial
  variation `(s, ·, t) ↦ φ_{x₀}(exp_p(t(θ + s a)))` in a chart, at times `t ∈ geodesicDomain p θ`;
* `edist_expMap_ge_of_mem_segDom_of_dom`: the touching inequality;
* `touching_second_order_of_dom`: first- and second-order conditions at `s = 0`.

The statements are the IC statements with the completeness assumption replaced by the stated
domain hypotheses only. The completeness-free IC lemmas (`jacobiParam_zero_zero`,
`jacobiParam_line_s`, `distChart`, `distChart_eq`, `contDiffAt_distChart`, `tnorm_add_smul_le`,
`eq_neg_inner_of_frame`) are reused from `IntermediateCurvature`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal Matrix

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- `exp_p(t(θ + u))` is at distance `≥ t₁ - t‖θ+u‖` from `exp_p(t₁ θ)` (`_of_dom`). Localizes IC
`edist_expMap_ge_of_mem_segDom` (`IntermediateCurvature/Geometry/CutLocus2.lean:93`):
`[CompleteSpace M]` is replaced by `T ∈ geodesicDomain p θ` (for the ray) and
`1 ∈ geodesicDomain p (t • (θ + u))` (the perturbed point is defined). -/
theorem edist_expMap_ge_of_mem_segDom_of_dom {p : M} {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
    (hdom : T ∈ geodesicDomain p θ)
    {t t₁ : ℝ} (ht : 0 ≤ t) (ht₁ : t₁ ≤ T) (htt₁ : t ≤ t₁) (u : E)
    (hu : (1 : ℝ) ∈ geodesicDomain p (t • (θ + u) : E)) :
    ENNReal.ofReal (t₁ - t * @norm (TangentSpace 𝓘(ℝ, E) p) _ (θ + u)) ≤
      edist (expMap (E := E) p (t • (θ + u) : E)) (expMap (E := E) p (t₁ • θ : E)) := by
  have h1 : edist p (expMap (E := E) p (t₁ • θ : E)) = ENNReal.ofReal t₁ :=
    edist_expMap_smul_eq_of_mem_segDom_of_dom hθ hT hdom ⟨ht.trans htt₁, ht₁⟩
  have h2 : edist p (expMap (E := E) p (t • (θ + u) : E)) ≤
      ENNReal.ofReal (t * @norm (TangentSpace 𝓘(ℝ, E) p) _ (θ + u)) := by
    have := edist_expMap_le_of_dom p (t • (θ + u) : E) hu
    rwa [tnorm_smul, abs_of_nonneg ht] at this
  refine ofReal_sub_le_of_le_add (mul_nonneg ht (tnorm_nonneg p _)) h2 ?_
  rw [← h1]
  exact edist_triangle _ _ _

variable {p x₀ : M} {θ a : E}

/-! ### The radial variation in a chart, at times in the domain -/

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- The point `(0, 0, t)` lies in the domain of the chart variation (`_of_dom`). Localizes IC
`mem_jacobiDom_zero` (`IntermediateCurvature/Geometry/CutLocus3.lean:66`): `[CompleteSpace M]` is
replaced by `t ∈ geodesicDomain p θ`. -/
lemma mem_jacobiDom_zero_of_dom {t : ℝ} (hdom : t ∈ geodesicDomain p θ)
    (ht : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    ((0 : ℝ), (0 : ℝ), t) ∈ jacobiDom θ a 0 p x₀ :=
  ⟨(congrArg (fun v : E ↦ (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M)
      (jacobiParam_zero_zero (θ := θ) (a := a) t)).mpr (smul_mem_expDomain_iff.mpr hdom),
    (congrArg (· ∈ (chartAt E x₀).source)
      (congrArg (expMap (E := E) p) (jacobiParam_zero_zero (θ := θ) (a := a) t))).mpr ht⟩

/-- `S = ∂_s F(0, 0, t)` is the coordinate expression of `J_a(t)` (`_of_dom`). Localizes IC
`fderiv_jacobiMap_s` (`CutLocus3.lean:73`): `[CompleteSpace M]` is replaced by
`t ∈ geodesicDomain p θ`. -/
lemma fderiv_jacobiMap_s_of_dom {t : ℝ} (hdom : t ∈ geodesicDomain p θ)
    (ht : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
      tangentCoordChange 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E)) x₀
        (expMap (E := E) p (t • θ : E)) (jacobiVec (E := E) p θ a t) :=
  fderiv_jacobiMap (mem_jacobiDom_zero_of_dom hdom ht) (jacobiParam_zero_zero t)
    (hasDerivAt_jacobiParam_line₁ θ a 0 ((0 : ℝ), (0 : ℝ), t))

/-- `P = ∂_t F(0, 0, t)` is the coordinate expression of `γ'(t)` (`_of_dom`). Localizes IC
`fderiv_jacobiMap_t` (`CutLocus3.lean:82`): `[CompleteSpace M]` is replaced by
`t ∈ geodesicDomain p θ`. -/
lemma fderiv_jacobiMap_t_of_dom {t : ℝ} (hdom : t ∈ geodesicDomain p θ)
    (ht : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
      tangentCoordChange 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E)) x₀
        (expMap (E := E) p (t • θ : E)) (radialVel (E := E) p θ t) :=
  fderiv_jacobiMap (mem_jacobiDom_zero_of_dom hdom ht) (jacobiParam_zero_zero t)
    ((hasDerivAt_jacobiParam_line₃ θ a 0 ((0 : ℝ), (0 : ℝ), t)).congr_deriv (by simp))

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- `F(0, 0, t) = φ_{x₀}(exp_p(t θ))`. IC `jacobiMap_zero` (`CutLocus3.lean:91`); its
`[CompleteSpace M]` assumption was unused, so no domain hypothesis is needed. -/
lemma jacobiMap_zero_eq (t : ℝ) :
    jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t) =
      extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p (t • θ : E)) := by
  exact congrArg _ (congrArg (expMap (E := E) p) (jacobiParam_zero_zero t))

/-- `|J_a(t)|² = G(S, S)` in the chart at `x₀` (`_of_dom`). Localizes IC
`jacobiGramEntry_eq_chartMetric` (`CutLocus3.lean:96`): `[CompleteSpace M]` is replaced by
`t ∈ geodesicDomain p θ`. -/
lemma jacobiGramEntry_eq_chartMetric_of_dom {t : ℝ} (hdom : t ∈ geodesicDomain p θ)
    (ht : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    jacobiGramEntry (E := E) p θ a a t =
      chartMetric x₀ (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
        (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) := by
  rw [fderiv_jacobiMap_s_of_dom hdom ht, jacobiMap_zero_eq]
  exact inner_eq_chartMetric ht _ _

/-- `(|J_a|²)'(t) = 2 G(D_t S, S)`, computed in the chart at `x₀` (`_of_dom`). Localizes IC
`hasDerivAt_jacobiGramEntry_chart` (`CutLocus3.lean:105`): `[CompleteSpace M]` is replaced by
`t ∈ geodesicDomain p θ` (openness of the domain gives the neighbourhood of `t`). -/
theorem hasDerivAt_jacobiGramEntry_chart_of_dom {t : ℝ} (hdom : t ∈ geodesicDomain p θ)
    (ht : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    HasDerivAt (jacobiGramEntry (E := E) p θ a a)
      (2 * chartMetric x₀ (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
        (jacCov x₀ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
          ((0 : ℝ), (0 : ℝ), t))
        (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) t := by
  set F := jacobiMap θ a 0 p x₀ with hF
  have hfam := isChartGeodesicFamily_jacobiMap (θ := θ) (a := a) (b := (0 : E)) (p := p) (x₀ := x₀)
  set ℓ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ ((0 : ℝ), (0 : ℝ), τ) with hℓ
  have hℓd : ∀ τ, HasDerivAt ℓ ((0 : ℝ), (0 : ℝ), (1 : ℝ)) τ := fun τ ↦
    (hasDerivAt_const τ (0 : ℝ)).prodMk ((hasDerivAt_const τ (0 : ℝ)).prodMk (hasDerivAt_id τ))
  have hq : ℓ t ∈ jacobiDom θ a 0 p x₀ := mem_jacobiDom_zero_of_dom hdom ht
  have h1 := hfam.hasDerivAt_gram hℓd hq ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  have hdomev : ∀ᶠ τ in 𝓝 t, τ ∈ geodesicDomain p θ := (isOpen_geodesicDomain p θ).mem_nhds hdom
  have hopen : ∀ᶠ τ in 𝓝 t, expMap (E := E) p (τ • θ : E) ∈ (chartAt E x₀).source := by
    have hg : ContinuousAt (fun τ : ℝ ↦ (τ • θ : E)) t :=
      (continuous_id.smul continuous_const).continuousAt
    have hc : ContinuousAt (fun τ : ℝ ↦ expMap (E := E) p (τ • θ : E)) t :=
      ContinuousAt.comp (g := fun v : E ↦ expMap (E := E) p v) (f := fun τ : ℝ ↦ (τ • θ : E))
        ((continuousOn_expMap_fiber (E := E) p).continuousAt
          ((isOpen_expDomain_fiber (E := E) (M := M) p).mem_nhds
            (smul_mem_expDomain_iff.mpr hdom))) hg
    exact hc.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds ht)
  have heq : (fun τ ↦ chartMetric x₀ (F (ℓ τ)) (fderiv ℝ F (ℓ τ) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (fderiv ℝ F (ℓ τ) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) =ᶠ[𝓝 t]
      jacobiGramEntry (E := E) p θ a a := by
    filter_upwards [hopen, hdomev] with τ hτ hτd
    exact (jacobiGramEntry_eq_chartMetric_of_dom hτd hτ).symm
  refine (h1.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [chartMetric_symm x₀ _ (fderiv ℝ F (ℓ t) _)]
  ring

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- **Derivative of the Gauss lemma along the `s`-curves** (`g_p(θ, a) = 0`):
`G(D_t S, S) + G(P, ∂_s S + Γ(S, S)) = t g_p(a, a)` (`_of_dom`). Localizes IC
`chartMetric_jacCov_add_acc` (`CutLocus3.lean:140`): `[CompleteSpace M]` is replaced by
`t ∈ geodesicDomain p θ`. -/
theorem chartMetric_jacCov_add_acc_of_dom
    (hθa : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a = 0) {t : ℝ}
    (hdom : t ∈ geodesicDomain p θ)
    (ht : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    chartMetric x₀ (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
        (jacCov x₀ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
          ((0 : ℝ), (0 : ℝ), t))
        (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) +
      chartMetric x₀ (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
        (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
        (fderiv ℝ (fun q ↦ fderiv ℝ (jacobiMap θ a 0 p x₀) q ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
            ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          christoffelBilin x₀ (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
            (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
            (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) =
      t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a := by
  set F := jacobiMap θ a 0 p x₀ with hF
  set q : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), t) with hqdef
  set d : ℝ × ℝ × ℝ := ((1 : ℝ), (0 : ℝ), (0 : ℝ)) with hd
  set e : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), (1 : ℝ)) with he
  have hfam := isChartGeodesicFamily_jacobiMap (θ := θ) (a := a) (b := (0 : E)) (p := p) (x₀ := x₀)
  have hq : q ∈ jacobiDom θ a 0 p x₀ := mem_jacobiDom_zero_of_dom hdom ht
  have hy := hfam.mem_target q hq
  -- the Gauss function along the `s`-line
  have hc := hasDerivAt_along_line (d := d) (hfam.hasFDerivAt hq)
  have hX := hasDerivAt_along_line (d := d) (hfam.hasFDerivAt_fderiv hq e)
  have hY := hasDerivAt_along_line (d := d) (hfam.hasFDerivAt_fderiv hq d)
  have hy0 : F (q + (0 : ℝ) • d) ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by
    rw [zero_smul, add_zero]; exact hy
  have h1 := hasDerivAt_chartMetric_curve hy0 hc hX hY
  simp only [zero_smul, add_zero] at h1
  -- its explicit value
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), q + r • d ∈ jacobiDom θ a 0 p x₀ :=
    eventually_mem_line hfam.isOpen hq d
  have hval : (fun r : ℝ ↦ chartMetric x₀ (F (q + r • d)) (fderiv ℝ F (q + r • d) e)
      (fderiv ℝ F (q + r • d) d)) =ᶠ[𝓝 0] fun r ↦ r * (t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a) := by
    filter_upwards [hev] with r hr
    rw [jacobiMap_gauss₁ hr, hqdef, hd, jacobiParam_line_s]
    have e1 : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (t • (θ + r • a) : E) a =
        t * (@inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a +
          r * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a) := by
      rw [inner_eq_chartMetric_self, inner_eq_chartMetric_self, inner_eq_chartMetric_self]
      simp only [map_smul, map_add, add_apply,
        smul_apply, smul_eq_mul]
    rw [e1, hθa]
    ring
  have h2 : HasDerivAt (fun r : ℝ ↦ r * (t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a))
      (t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a)
  have h3 := h1.unique (h2.congr_of_eventuallyEq hval)
  rw [← h3, chartMetricDeriv_eq_compat hy,
    christoffelBilin_comm hy (fderiv ℝ F q d) (fderiv ℝ F q e)]
  simp only [jacCov, map_add, add_apply]
  ring

/-! ### Second-order touching -/


/-- **Second-order touching.** Let `T θ ∈ segDom` (`θ` unit), `a ⊥ θ`, `0 < t < t₁ ≤ T`,
`y = exp_p(t₁ θ)` with a normal ball `e` containing `γ(t) = exp_p(t θ)`, `γ(t)` in the chart at
`x₀`. With `f = distChart x₀ y e`, `F = jacobiMap θ a 0 p x₀`, `q = (0, 0, t)`, `S = ∂_s F(q)`:
`Df(F q) S = 0` and `D²f(F q)(S, S) + Df(F q)(∂_s S) + t g_p(a, a) ≥ 0` (`_of_dom`).
Localizes IC `touching_second_order` (`CutLocus3.lean:285`): `[CompleteSpace M]` is replaced by
`T ∈ geodesicDomain p θ`; the perturbed rays `t(θ + s a)` stay in the open domain of `exp_p`
for `s` near `0`. -/
theorem touching_second_order_of_dom {y : M} {ρ : ℝ} {e : OpenPartialHomeomorph E M}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1)
    (hθa : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a = 0) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
    (hdomT : T ∈ geodesicDomain p θ)
    {t t₁ : ℝ} (ht : 0 < t) (htt₁ : t < t₁) (ht₁ : t₁ ≤ T)
    (hy : y = expMap (E := E) p (t₁ • θ : E)) (he : IsNormalBall E y ρ e)
    (hxe : expMap (E := E) p (t • θ : E) ∈ e.target)
    (hx : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    fderiv ℝ (distChart x₀ y e) (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
        (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) = 0 ∧
      0 ≤ fderiv ℝ (fderiv ℝ (distChart x₀ y e)) (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
          (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) +
        fderiv ℝ (distChart x₀ y e) (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
          (fderiv ℝ (fun q ↦ fderiv ℝ (jacobiMap θ a 0 p x₀) q ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
            ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) +
        t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a := by
  set F := jacobiMap θ a 0 p x₀ with hF
  set q : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), t) with hqdef
  set d : ℝ × ℝ × ℝ := ((1 : ℝ), (0 : ℝ), (0 : ℝ)) with hd
  set f := distChart x₀ y e with hf
  set c := @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a with hc
  have hfam := isChartGeodesicFamily_jacobiMap (θ := θ) (a := a) (b := (0 : E)) (p := p) (x₀ := x₀)
  -- the curve `s ↦ exp_p(t(θ + s a))`
  set γs : ℝ → M := fun s : ℝ ↦ expMap (E := E) p (t • (θ + s • a) : E) with hγs
  have htdom : t ∈ geodesicDomain p θ :=
    (ordConnected_geodesicDomain p θ).out (zero_mem_geodesicDomain p θ) hdomT
      ⟨ht.le, htt₁.le.trans ht₁⟩
  have hcurve : Continuous fun s : ℝ ↦ (t • (θ + s • a) : E) :=
    continuous_const.smul (continuous_const.add (continuous_id.smul continuous_const))
  have hcurve0 : (t • (θ + (0 : ℝ) • a) : E) = t • θ := by rw [zero_smul, add_zero]
  have hγc : ContinuousAt γs 0 :=
    ((continuousOn_expMap_fiber (E := E) p).continuousAt
      ((isOpen_expDomain_fiber (E := E) (M := M) p).mem_nhds
        (by rw [hcurve0]; exact smul_mem_expDomain_iff.mpr htdom))).comp
      hcurve.continuousAt
  have hdomev : ∀ᶠ s in 𝓝 (0 : ℝ),
      (⟨p, (t • (θ + s • a) : E)⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M :=
    hcurve.continuousAt.preimage_mem_nhds
      ((isOpen_expDomain_fiber (E := E) (M := M) p).mem_nhds
        (by rw [hcurve0]; exact smul_mem_expDomain_iff.mpr htdom))
  have hγ0 : γs 0 = expMap (E := E) p (t • θ : E) :=
    congrArg (expMap (E := E) p) (show (t • (θ + (0 : ℝ) • a) : E) = t • θ by
      rw [zero_smul, add_zero])
  have hT0 : 0 ≤ T := ht.le.trans (htt₁.le.trans ht₁)
  have hdist : edist (expMap (E := E) p (t • θ : E)) y = ENNReal.ofReal (t₁ - t) := by
    rw [hy, edist_expMap_smul_of_mem_segDom_of_dom hθ hT hdomT ⟨ht.le, htt₁.le.trans ht₁⟩ ⟨ht.le.trans htt₁.le,
      ht₁⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hxy : expMap (E := E) p (t • θ : E) ≠ y := by
    intro h
    rw [h, edist_self] at hdist
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne hdist
  have hW : ∀ᶠ s in 𝓝 (0 : ℝ), γs s ∈ e.target ∧ γs s ∈ (chartAt E x₀).source ∧ γs s ≠ y := by
    have h1 : ∀ᶠ x in 𝓝 (expMap (E := E) p (t • θ : E)), x ∈ e.target ∧ x ∈ (chartAt E x₀).source ∧
        x ≠ y := by
      filter_upwards [e.open_target.mem_nhds hxe, (chartAt E x₀).open_source.mem_nhds hx,
        isOpen_ne.mem_nhds hxy] with x h1 h2 h3 using ⟨h1, h2, h3⟩
    rw [← hγ0] at h1
    exact hγc.eventually h1
  have hline : ∀ s, jacobiParam θ a 0 (q + s • d) = t • (θ + s • a) := fun s : ℝ ↦ jacobiParam_line_s t s
  have hFline : ∀ s, F (q + s • d) = extChartAt 𝓘(ℝ, E) x₀ (γs s) := fun s : ℝ ↦
    congrArg _ (congrArg (expMap (E := E) p) (hline s))
  have hdom : ∀ s, (⟨p, (t • (θ + s • a) : E)⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M →
      γs s ∈ (chartAt E x₀).source → q + s • d ∈ jacobiDom θ a 0 p x₀ := fun s hsd hs ↦
    ⟨(congrArg (fun v : E ↦ (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M)
      (hline s)).mpr hsd,
      (congrArg (· ∈ (chartAt E x₀).source) (congrArg (expMap (E := E) p) (hline s))).mpr hs⟩
  -- the function `h(s) = f(F(q + s d)) + t (1 + s² c / 2)`
  have hlineD : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ q + r • d) d s := fun s : ℝ ↦
    (((hasDerivAt_id s).smul_const d).const_add q).congr_deriv (one_smul ℝ d)
  have hk : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ f (F (q + s • d)) + t * (1 + s * s * c / 2))
      (fderiv ℝ f (F (q + s • d)) (fderiv ℝ F (q + s • d) d) + t * (s * c)) s := by
    filter_upwards [hW, hdomev] with s hs hsd
    have hfs : ContDiffAt ℝ 2 f (F (q + s • d)) := by
      rw [hFline]; exact contDiffAt_distChart he hs.1 hs.2.1 hs.2.2
    have hFs := hfam.hasFDerivAt (hdom s hsd hs.2.1)
    have h1 : HasDerivAt (fun s : ℝ ↦ f (F (q + s • d))) (fderiv ℝ f (F (q + s • d))
        (fderiv ℝ F (q + s • d) d)) s :=
      by
        have hfF : HasFDerivAt (fun r ↦ f (F r))
            ((fderiv ℝ f (F (q + s • d))).comp (fderiv ℝ F (q + s • d))) (q + s • d) :=
          (hfs.differentiableAt (by norm_num)).hasFDerivAt.comp (q + s • d) hFs
        have h1' := hfF.comp_hasDerivAt s (hlineD s)
        exact h1'
    have h2 : HasDerivAt (fun s : ℝ ↦ t * (1 + s * s * c / 2)) (t * (s * c)) s := by
      have := ((((hasDerivAt_id' s).mul (hasDerivAt_id' s)).mul_const c).div_const 2).const_add 1
        |>.const_mul t
      convert this using 1; ring
    exact h1.add h2
  have hq : q ∈ jacobiDom θ a 0 p x₀ := by
    have := hdom 0 (by rw [hcurve0]; exact smul_mem_expDomain_iff.mpr htdom)
      (by rw [hγ0]; exact hx)
    simpa using this
  have hf0 : ContDiffAt ℝ 2 f (F q) := by
    have := contDiffAt_distChart (x₀ := x₀) he hxe hx hxy
    rwa [← hγ0, ← hFline, zero_smul, add_zero] at this
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (F q)) (F q) :=
    ((hf0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hk2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (F (q + s • d)) (fderiv ℝ F (q + s • d) d) + t * (s * c))
      (fderiv ℝ (fderiv ℝ f) (F q) (fderiv ℝ F q d) (fderiv ℝ F q d) +
        fderiv ℝ f (F q) (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d) + t * c) 0 := by
    have hc1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (F (q + s • d)))
        (fderiv ℝ (fderiv ℝ f) (F q) (fderiv ℝ F q d)) 0 := by
      exact hasDerivAt_along_line (d := d) (hD.comp q (hfam.hasFDerivAt hq))
    have hc2 := hasDerivAt_along_line (d := d) (hfam.hasFDerivAt_fderiv hq d)
    have hc3 : HasDerivAt (fun s : ℝ ↦ t * (s * c)) (t * c) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).const_mul t
    exact ((hc1.clm_apply hc2).add hc3).congr_deriv (by simp [hF])
  have hmin : ∀ᶠ s in 𝓝 (0 : ℝ), (fun s : ℝ ↦ f (F (q + s • d)) + t * (1 + s * s * c / 2)) 0 ≤
      (fun s : ℝ ↦ f (F (q + s • d)) + t * (1 + s * s * c / 2)) s := by
    filter_upwards [hW, hdomev] with s hs hsd
    have hval : ∀ r, γs r ∈ e.target → γs r ∈ (chartAt E x₀).source →
        f (F (q + r • d)) = (edist (γs r) y).toReal := fun r h1 h2 ↦ by
      rw [hFline]; exact distChart_eq he h1 h2
    have h0 := hval 0 (by rw [hγ0]; exact hxe) (by rw [hγ0]; exact hx)
    rw [h0, hγ0, hdist, ENNReal.toReal_ofReal (by linarith), hval s hs.1 hs.2.1]
    have hlow : ENNReal.ofReal (t₁ - t * @norm (TangentSpace 𝓘(ℝ, E) p) _ (θ + s • a : E)) ≤
        edist (γs s) y := by
      have := edist_expMap_ge_of_mem_segDom_of_dom hθ hT hdomT ht.le ht₁ htt₁.le (s • a)
        (mem_expDomain_iff.mp hsd)
      rw [← hy] at this
      exact this
    have hfin : edist (γs s) y ≠ ⊤ := by
      have : edist (γs s) y < ⊤ := by
        refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ρ))
        have hsrc : e.symm (γs s) ∈ tangentBall E y ρ := he.source_eq ▸ e.map_target hs.1
        have hexp : expMap (E := E) y (e.symm (γs s)) = γs s :=
          (he.eq_expMap _ (e.map_target hs.1)).symm.trans (e.right_inv hs.1)
        have h1 := he.edist_expMap hsrc
        rw [hexp, edist_comm] at h1
        rw [h1]
        exact ENNReal.ofReal_le_ofReal (mem_tangentBall_iff_norm.mp hsrc).le
      exact this.ne
    have h3 := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hlow
    have h4 := tnorm_add_smul_le hθ hθa s
    nlinarith [mul_le_mul_of_nonneg_left h4 ht.le]
  obtain ⟨h1, h2⟩ := hasDerivAt_eq_zero_and_nonneg_of_localMin hk hk2 hmin
  refine ⟨?_, ?_⟩
  · simpa using h1
  · linarith

end RicciGeometry
