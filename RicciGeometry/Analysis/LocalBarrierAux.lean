module

public import RicciGeometry.Manifold.LocalGeodesic
public import IntermediateCurvature.Analysis.HessGeodesic
public import IntermediateCurvature.Geometry.NormalNbhd
public import IntermediateCurvature.Geometry.ExpLocalInverse

/-!
# Local barrier ingredients: smooth local inverse of `exp`, second derivative along radial
# geodesics, and the centre barrier for `r²`

Reading (A) of Theorems 10.4, 11.1-11.3. The
completeness hypothesis `[CompleteSpace M]` of the Intermediate Curvature (IC) library is replaced
by explicit domain hypotheses.

* `exists_expMap_localInverse_of_dom`: smooth local inverse of `exp_q` at `w` when
  `D exp_q(w)` is injective and `1 ∈ geodesicDomain q w`;
* `hasDerivAt_mvfderiv_expMap_smul_of_dom`: `(w ∘ γ)''(t) = ⟪Hess w (γ'(t)), γ'(t)⟫` along a
  radial geodesic, for `t ∈ geodesicDomain p θ`;
* `exists_center_sq_barrier_local`: the barrier for `d(p, ·)²` at `p` (conclusion of
  `ChengYauSharp.exists_center_sq_barrier`), with **no** hypothesis besides the Riemannian
  structure: it lives inside a normal ball, so neither completeness nor compactness is needed.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

section Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- **Smooth local inverse of `exp_q`** at a point where `D exp_q` is injective (`_of_dom`).
Localizes IC `exists_expMap_localInverse`
(`IntermediateCurvature/Geometry/ExpLocalInverse.lean:32`): `[CompleteSpace M]` is replaced by
`1 ∈ geodesicDomain q w`, i.e. `(q, w) ∈ expDomain`. -/
theorem exists_expMap_localInverse_of_dom {q : M} {w : E} (hdom1 : (1 : ℝ) ∈ geodesicDomain q w)
    (hw : Injective (dExp q w)) :
    ∃ V : M → E, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ V (expMap (E := E) q w) ∧
      V (expMap (E := E) q w) = w ∧
      (∀ᶠ y in 𝓝 (expMap (E := E) q w), expMap (E := E) q (V y) = y) ∧
      ∀ᶠ v in 𝓝 w, V (expMap (E := E) q v) = v := by
  set x := expMap (E := E) q w with hx
  set F : E → E := fun v ↦ extChartAt 𝓘(ℝ, E) x (expMap (E := E) q v) with hFdef
  have hdom : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M := by
    exact mem_expDomain_iff.mpr hdom1
  have hF : ContDiffAt ℝ ∞ F w := contDiffAt_chart_expMap hdom (mem_chart_source E x)
  set L : E →L[ℝ] E := fderiv ℝ F w with hLdef
  have hLv : ∀ v, L v = dExp q w v := fun v ↦ by
    rw [hLdef, hFdef, fderiv_chart_expMap hdom (mem_chart_source E x)]
    exact tangentCoordChange_self (mem_extChartAt_source x)
  have hLinj : Injective L := fun u v huv ↦ hw (by rw [← hLv, ← hLv]; exact huv)
  have hLsurj : Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : E →ₗ[ℝ] E))).mp hLinj
  set f' : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLinj) (LinearMap.range_eq_top.mpr hLsurj) with hf'
  have hf'L : (f' : E →L[ℝ] E) = L := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hFd : HasFDerivAt F (f' : E →L[ℝ] E) w := by
    rw [hf'L]; exact (hF.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hF.hasStrictFDerivAt hFd hn
  set G : E → E := hF.localInverse hFd hn with hG
  have hGs : G = hs.localInverse F f' w := rfl
  have hFw : F w = extChartAt 𝓘(ℝ, E) x x := rfl
  have hGc : ContDiffAt ℝ ∞ G (extChartAt 𝓘(ℝ, E) x x) := by
    rw [← hFw]; exact hF.to_localInverse hFd hn
  refine ⟨fun y ↦ G (extChartAt 𝓘(ℝ, E) x y), ?_, ?_, ?_, ?_⟩
  · exact hGc.contMDiffAt.comp x (contMDiffAt_extChartAt (n := ∞))
  · show G (extChartAt 𝓘(ℝ, E) x x) = w
    rw [← hFw]; exact hF.localInverse_apply_image hFd hn
  · have hcV : ContinuousAt (fun y ↦ G (extChartAt 𝓘(ℝ, E) x y)) x :=
      hGc.continuousAt.comp (continuousAt_extChartAt x)
    have hGx : G (extChartAt 𝓘(ℝ, E) x x) = w := by
      rw [← hFw]; exact hF.localInverse_apply_image hFd hn
    have hexp : ContinuousAt (fun y ↦ expMap (E := E) q (G (extChartAt 𝓘(ℝ, E) x y))) x := by
      have hc : ContinuousAt (fun v : E ↦ expMap (E := E) q v)
          (G (extChartAt 𝓘(ℝ, E) x x)) := by
        rw [hGx]
        exact (continuousOn_expMap_fiber q).continuousAt
          ((isOpen_expDomain_fiber q).mem_nhds hdom)
      exact ContinuousAt.comp (g := fun v : E ↦ expMap (E := E) q v)
        (f := fun y ↦ G (extChartAt 𝓘(ℝ, E) x y)) (x := x) hc hcV
    have h1 : ∀ᶠ y in 𝓝 x, expMap (E := E) q (G (extChartAt 𝓘(ℝ, E) x y)) ∈
        (extChartAt 𝓘(ℝ, E) x).source := by
      refine hexp.preimage_mem_nhds ?_
      rw [hGx]
      exact (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
    have h2 : ∀ᶠ y in 𝓝 x, F (G (extChartAt 𝓘(ℝ, E) x y)) = extChartAt 𝓘(ℝ, E) x y := by
      have h := hs.eventually_right_inverse
      rw [← hGs, hFw] at h
      exact (continuousAt_extChartAt x).eventually h
    have h3 : ∀ᶠ y in 𝓝 x, y ∈ (extChartAt 𝓘(ℝ, E) x).source :=
      (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    have := congrArg (extChartAt 𝓘(ℝ, E) x).symm hy2
    rwa [hFdef, (extChartAt 𝓘(ℝ, E) x).left_inv hy1, (extChartAt 𝓘(ℝ, E) x).left_inv hy3]
      at this
  · have h := hs.eventually_left_inverse
    rw [← hGs] at h
    exact h

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
set_option backward.isDefEq.respectTransparency false in
/-- Derivative of a function along the radial geodesic `t ↦ exp_p(t v)` (`_of_dom`). Localizes IC
`hasDerivAt_comp_expMap_smul` (`IntermediateCurvature/Analysis/LipCalculus.lean:84`):
`[CompleteSpace M]` is replaced by `t ∈ geodesicDomain p v`. -/
theorem hasDerivAt_comp_expMap_smul_of_dom {p : M} {v : E} {t : ℝ} {f : M → ℝ}
    (hdom : t ∈ geodesicDomain p v)
    (hf : MDiffAt f (expMap (E := E) p (t • v : E))) :
    HasDerivAt (fun s : ℝ ↦ f (expMap (E := E) p (s • v : E)))
      (mvfderiv 𝓘(ℝ, E) f (expMap (E := E) p (t • v : E)) (dExp p (t • v) v)) t := by
  have hγ := hasMFDerivAt_expMap_smul (p := p) (u := v) (t := t) hdom
  have h := hf.hasMFDerivAt.comp t hγ
  have h1 : HasFDerivAt (f ∘ fun s : ℝ ↦ expMap (E := E) p (s • v : E))
      (((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (expMap (E := E) p (t • v : E))).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (dExp p (t • v) v)) : ℝ →L[ℝ] ℝ)) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp h
  refine h1.hasDerivAt.congr_deriv ?_
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (expMap (E := E) p (t • v : E))
    ((1 : ℝ →L[ℝ] ℝ) 1 • dExp p (t • v) v) = _
  rw [show (1 : ℝ →L[ℝ] ℝ) 1 = 1 from rfl, one_smul]
  rfl

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
set_option backward.isDefEq.respectTransparency false in
/-- **Second derivative along a radial geodesic** (`_of_dom`): for `γ(s) = exp_p(s θ)`, `t` in the
domain of the maximal geodesic `γ_{p,θ}` and `w` smooth near `γ t`, the derivative of
`s ↦ dw(γ'(s))` at `t` is `⟪Hess w (γ'(t)), γ'(t)⟫`.
Localizes IC `hasDerivAt_mvfderiv_expMap_smul`
(`IntermediateCurvature/Analysis/HessGeodesic.lean:124`): `[CompleteSpace M]` (used there for
`geodesicDomain = univ`) is replaced by `t ∈ geodesicDomain p θ`, the domain being open. -/
theorem hasDerivAt_mvfderiv_expMap_smul_of_dom {w : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hw : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ w U) {p : M} {θ : E} {t : ℝ}
    (hdom : t ∈ geodesicDomain p θ)
    (ht : expMap (E := E) p (t • θ : E) ∈ U) :
    HasDerivAt (fun s : ℝ ↦
        mvfderiv 𝓘(ℝ, E) w (expMap (E := E) p (s • θ : E)) (dExp p (s • θ) θ))
      ⟪rhess E w (expMap (E := E) p (t • θ : E)) (dExp p (t • θ) θ), dExp p (t • θ) θ⟫ t := by
  set γ : ℝ → M := fun s ↦ expMap (E := E) p (s • θ : E) with hγ
  set x₀ := γ t with hx₀
  have hdomo : (geodesicDomain p θ) ∈ 𝓝 t := (isOpen_geodesicDomain p θ).mem_nhds hdom
  have hγc : ContinuousAt γ t :=
    ((contMDiffOn_expMap_smul_curve (E := E) p θ).continuousOn.continuousAt hdomo)
  have hg : IsChartGeodesicAt E x₀ γ t :=
    isGeodesicOn_expMap_smul (E := E) p θ t hdom x₀ (mem_chart_source E x₀)
  set c := chartCurve E x₀ γ with hc
  set F := chartFun (E := E) w x₀ with hF
  have hwx₀ : CMDiffAt 2 w x₀ := (hw.contMDiffAt (hU.mem_nhds ht)).of_le (by simp)
  have hF2 : ContDiffAt ℝ 2 F (c t) := contDiffAt_chartFun hwx₀
  have hFev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 F (c s) :=
    hg.hasDerivAt.continuousAt.tendsto.eventually (hF2.eventually (by simp))
  have hev : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s ↦ w (γ s)) (fderiv ℝ F (c s) (deriv c s)) s := by
    filter_upwards [hg.1, hFev, hg.eventually_eq_symm.eventually_nhds] with s hs1 hs2 hs3
    have h := (hs2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hs1.2
    refine h.congr_of_eventuallyEq (hs3.mono fun r hr ↦ ?_)
    show w (γ r) = w ((extChartAt 𝓘(ℝ, E) x₀).symm (c r))
    rw [← hr]
  have hev2 : ∀ᶠ s in 𝓝 t, mvfderiv 𝓘(ℝ, E) w (γ s) (dExp p (s • θ) θ) =
      fderiv ℝ F (c s) (deriv c s) := by
    filter_upwards [hev, hγc.preimage_mem_nhds (hU.mem_nhds ht), hdomo] with s hs hsU hsD
    have h1 := hasDerivAt_comp_expMap_smul_of_dom (p := p) (v := θ) (t := s) hsD
      ((hw.contMDiffAt (hU.mem_nhds hsU)).mdifferentiableAt (by simp))
    exact h1.unique hs
  have hA : HasDerivAt (fun s ↦ fderiv ℝ F (c s)) (fderiv ℝ (fderiv ℝ F) (c t) (deriv c t)) t :=
    ((hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      t hg.hasDerivAt
  have hD := (hA.clm_apply hg.2).congr_of_eventuallyEq hev2
  convert hD using 1
  have hv : deriv c t = dExp p (t • θ) θ :=
    (hasDerivAt_chartCurve_of_hasMFDerivAt (E := E)
      (hasMFDerivAt_expMap_smul hdom)).deriv
  rw [inner_rhess_self_eq_chart hwx₀, chartHess, hv, map_neg,
    ← christoffelBilin_self hg.chartCurve_mem_target]
  rfl

end Geodesic

section Centre

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Barrier for `r² = d(p, ·)²` at `p`** (local form). In a normal ball at `p`,
`b = |exp_p⁻¹(·)|²_p` is smooth near `p`, `b ≥ d(p, ·)²` near `p`, `b(p) = 0`, `∇b(p) = 0` and
`Δb(p) = 2n`.

Localizes `ChengYauSharp.exists_center_sq_barrier`
(`RicciGeometry/Analysis/ChengYauSharp.lean:73`): the statement is the same with
`[CompleteSpace M]` removed and **no replacement hypothesis** (neither compactness nor a domain
hypothesis is needed: everything happens inside a normal ball, whose source lies in the domain of
`exp_p`). The conclusion is the `CentreSqBarrier n M p`. -/
theorem exists_center_sq_barrier_local [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] (p : M) :
    ∃ b : M → ℝ, CMDiffAt 2 b p ∧ (∀ᶠ y in 𝓝 p, (edist p y).toReal ^ 2 ≤ b y) ∧ b p = 0 ∧
      rgrad (E := 𝔼 n) b p = 0 ∧ rlap (𝔼 n) b p = 2 * n := by
  obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := 𝔼 n) p
  set B := chartMetric p (extChartAt 𝓘(ℝ, 𝔼 n) p p) with hB
  set b : M → ℝ := fun y ↦ B (e.symm y) (e.symm y) with hbdef
  have hU : IsOpen e.target := e.open_target
  have hpU : p ∈ e.target := he.mem_target
  have hBc : ContDiff ℝ ∞ fun v : 𝔼 n ↦ B v v := B.contDiff.clm_apply contDiff_id
  have hb : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ b e.target :=
    hBc.contMDiff.comp_contMDiffOn he.contMDiffOn_symm
  have hinner : ∀ v : 𝔼 n, B v v = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v v := fun v ↦
    (inner_eq_chartMetric_self p v v).symm
  have hb2 : CMDiffAt 2 b p := ((hb.contMDiffAt (hU.mem_nhds hpU)).of_le (by simp))
  have hbp : b p = 0 := by
    show B (e.symm p) (e.symm p) = 0
    rw [he.symm_apply_self hr]
    simp
  have hlow : ∀ y ∈ e.target, (edist p y).toReal ^ 2 ≤ b y := by
    intro y hy
    have hs : e.symm y ∈ e.source := e.map_target hy
    have hy' : expMap (E := 𝔼 n) p (e.symm y) = y := by
      rw [← he.eq_expMap _ hs]
      exact e.right_inv hy
    have hd1 : (1 : ℝ) ∈ geodesicDomain p (e.symm y) := mem_expDomain_iff.mp (he.mem_expDomain _ hs)
    have h1 := edist_expMap_toReal_le_of_dom (E := 𝔼 n) p (e.symm y) hd1
    rw [hy'] at h1
    have h0 : 0 ≤ (edist p y).toReal := ENNReal.toReal_nonneg
    show _ ≤ B (e.symm y) (e.symm y)
    rw [hinner, @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ (e.symm y)]
    exact pow_le_pow_left₀ h0 h1 2
  have hlowev : ∀ᶠ y in 𝓝 p, (edist p y).toReal ^ 2 ≤ b y :=
    Filter.eventually_of_mem (hU.mem_nhds hpU) hlow
  have hgrad : rgrad (E := 𝔼 n) b p = 0 := by
    have hmax : IsLocalMax (fun y ↦ -b y) p := by
      filter_upwards [hlowev] with y hy
      rw [hbp, neg_zero, neg_nonpos]
      exact (sq_nonneg _).trans hy
    have h0 : rgrad (E := 𝔼 n) (fun y ↦ -b y) p = 0 :=
      rgrad_eq_zero_of_isLocalMax (E := 𝔼 n) ((hb2.mdifferentiableAt two_ne_zero).neg) hmax
    rw [rgrad_neg] at h0
    exact neg_eq_zero.mp h0
  -- the Hessian along radial geodesics
  have hhess : ∀ θ : 𝔼 n, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (rhess (𝔼 n) b p θ) θ =
      2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ θ := by
    intro θ
    set c := @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ θ with hc
    have H := hasDerivAt_mvfderiv_expMap_smul_of_dom (E := 𝔼 n) hU hb (p := p) (θ := θ) (t := 0)
      (zero_mem_geodesicDomain p θ) (by rw [expMap_zero_smul]; exact hpU)
    set N : Set ℝ := (fun s : ℝ ↦ (s • θ : 𝔼 n)) ⁻¹' e.source with hN
    have hNo : IsOpen N := e.open_source.preimage (continuous_id.smul continuous_const)
    have h0N : (0 : ℝ) ∈ N := by
      show ((0 : ℝ) • θ : 𝔼 n) ∈ e.source
      rw [zero_smul, he.source_eq]
      exact zero_mem_tangentBall p hr
    have hval : ∀ s ∈ N, b (expMap (E := 𝔼 n) p (s • θ : 𝔼 n)) = s ^ 2 * c := by
      intro s hs
      show B (e.symm _) (e.symm _) = _
      rw [← he.eq_expMap _ hs, e.left_inv hs]
      show B (s • θ) (s • θ) = _
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hinner, hc]
      ring
    have hF : ∀ s ∈ N, mvfderiv 𝓘(ℝ, 𝔼 n) b (expMap (E := 𝔼 n) p (s • θ : 𝔼 n))
        (dExp p (s • θ) θ) = 2 * s * c := by
      intro s hs
      have hmem : expMap (E := 𝔼 n) p (s • θ : 𝔼 n) ∈ e.target := by
        rw [← he.eq_expMap _ hs]
        exact e.map_source hs
      have hsd : s ∈ geodesicDomain p θ := smul_mem_expDomain_iff.mp (he.mem_expDomain _ hs)
      have h1 := hasDerivAt_comp_expMap_smul_of_dom (p := p) (v := θ) (t := s) hsd
        ((hb.contMDiffAt (hU.mem_nhds hmem)).mdifferentiableAt (by simp))
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * c) (2 * s * c) s := by
        simpa using (hasDerivAt_pow 2 s).mul_const c
      have h3 : (fun s' : ℝ ↦ b (expMap (E := 𝔼 n) p (s' • θ : 𝔼 n))) =ᶠ[𝓝 s]
          fun s' ↦ s' ^ 2 * c :=
        Filter.eventually_of_mem (hNo.mem_nhds hs) hval
      exact h1.unique (h2.congr_of_eventuallyEq h3)
    have hH2 : HasDerivAt (fun s : ℝ ↦ mvfderiv 𝓘(ℝ, 𝔼 n) b
        (expMap (E := 𝔼 n) p (s • θ : 𝔼 n)) (dExp p (s • θ) θ)) (2 * c) 0 := by
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s * c) (2 * c) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c
      exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hNo.mem_nhds h0N) hF)
    have key := H.unique hH2
    have hd : dExp (E := 𝔼 n) p (0 : 𝔼 n) = ContinuousLinearMap.id ℝ (𝔼 n) :=
      (hasMFDerivAt_expMap_zero (E := 𝔼 n) p).mfderiv
    have h00 : ((0 : ℝ) • θ : 𝔼 n) = 0 := zero_smul ℝ θ
    have hd0 : ∀ v : 𝔼 n, dExp (E := 𝔼 n) p ((0 : ℝ) • θ) v = v := by
      intro v
      rw [h00, hd]
      rfl
    rw [hd0] at key
    rw [expMap_zero_smul] at key
    exact key
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) = n := finrank_euclideanSpace_fin
  refine ⟨b, hb2, hlowev, hbp, hgrad, ?_⟩
  set eb := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p)
  rw [rlap_eq_trace_rhess, trace_eq_sum_inner' _ eb]
  have hterm : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (eb i) (rhess (𝔼 n) b p (eb i)) = 2 := by
    intro i
    rw [real_inner_comm]
    refine (hhess (eb i)).trans ?_
    rw [@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ (eb i), eb.orthonormal.1 i]
    norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
  ring

end Centre

end RicciGeometry
