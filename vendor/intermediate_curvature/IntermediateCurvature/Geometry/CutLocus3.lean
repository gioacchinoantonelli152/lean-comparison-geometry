module

public import IntermediateCurvature.Geometry.CutLocus2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# No conjugate points before the cut time, II: the radial variation in a fixed chart

For `p, θ, a ∈ T_pM` and a chart centre `x₀`, `F = jacobiMap θ a 0 p x₀`
(`(s, ·, t) ↦ φ_{x₀}(exp_p(t(θ + s a)))`) is a chart family of geodesics. At `q = (0, 0, t)`, with
`d = (1, 0, 0)`, `e = (0, 0, 1)`, `S = ∂_d F` (the Jacobi field `J_a(t)` in coordinates),
`P = ∂_e F` (the velocity), `A = ∂_d S + Γ(S, S)` (covariant acceleration of the `s`-curves):

* `fderiv_jacobiMap_s`, `fderiv_jacobiMap_t`: identification of `S`, `P` with the coordinate
  expressions of `J_a(t)` and `γ'(t)`;
* `jacobiGramEntry_eq_chartMetric`: `|J_a(t)|² = G(S, S)`;
* `hasDerivAt_jacobiGramEntry_chart`: `(|J_a|²)'(t) = 2 G(D_t S, S)` (`D_t S = jacCov`);
* **`chartMetric_jacCov_add_acc`** (derivative of the Gauss lemma in `s`, for `θ ⊥ a`):
  `G(D_t S, S) + G(P, A) = t g_p(a, a)`;
* `distChart x₀ y e`: the distance to the centre `y` of a normal ball, in the chart at `x₀`
  (`distChart_eq`, `contDiffAt_distChart`);
* `touching_second_order`: first- and second-order conditions for the local minimum at `s = 0` of
  `s ↦ d(exp_p(t(θ + s a)), y) + t(1 + s²|a|²/2)`, `y = exp_p(t₁ θ)` on the minimizing ray;
* `eq_neg_inner_of_frame`, `deriv_jacobiGramEntry_ge`: `D d(·, y) = -g(γ', ·)` at `γ(t)` and the
  differential inequality `(|J_a|²)'(t) ≥ -2 (D²f(S, S) - Df(Γ(S, S)))`;
* **`det_jacobiGram_pos`** (**Jacobi's theorem**): if the radial geodesic is minimizing on
  `[0, T]`, the Gram determinant of the Jacobi fields is positive on `(0, T)` — no conjugate points
  before the cut time (first zero `t₀`, null direction `a`, uniform normal ball at `γ(t₀)`,
  compactness bound, Grönwall).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Matrix

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

local instance instNACGBilinCL : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinCL : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

variable {p x₀ : M} {θ a : E}

omit [FiniteDimensional ℝ E] in
lemma jacobiParam_zero_zero (t : ℝ) :
    jacobiParam (E := E) θ a 0 ((0 : ℝ), (0 : ℝ), t) = t • θ := by
  simp [jacobiParam]

omit [FiniteDimensional ℝ E] in
lemma jacobiParam_line_s (t r : ℝ) :
    jacobiParam (E := E) θ a 0 (((0 : ℝ), (0 : ℝ), t) + r • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) =
      t • (θ + r • a) := by
  simp [jacobiParam]

lemma mem_jacobiDom_zero [CompleteSpace M] {t : ℝ}
    (ht : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    ((0 : ℝ), (0 : ℝ), t) ∈ jacobiDom θ a 0 p x₀ :=
  ⟨mem_expDomain_of_completeSpace p _,
    (congrArg (· ∈ (chartAt E x₀).source)
      (congrArg (expMap (E := E) p) (jacobiParam_zero_zero (θ := θ) (a := a) t))).mpr ht⟩

/-- `S = ∂_s F(0, 0, t)` is the coordinate expression of `J_a(t)`. -/
lemma fderiv_jacobiMap_s [CompleteSpace M] {t : ℝ}
    (ht : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
      tangentCoordChange 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E)) x₀
        (expMap (E := E) p (t • θ : E)) (jacobiVec (E := E) p θ a t) :=
  fderiv_jacobiMap (mem_jacobiDom_zero ht) (jacobiParam_zero_zero t)
    (hasDerivAt_jacobiParam_line₁ θ a 0 ((0 : ℝ), (0 : ℝ), t))

/-- `P = ∂_t F(0, 0, t)` is the coordinate expression of `γ'(t)`. -/
lemma fderiv_jacobiMap_t [CompleteSpace M] {t : ℝ}
    (ht : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
      tangentCoordChange 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E)) x₀
        (expMap (E := E) p (t • θ : E)) (radialVel (E := E) p θ t) :=
  fderiv_jacobiMap (mem_jacobiDom_zero ht) (jacobiParam_zero_zero t)
    ((hasDerivAt_jacobiParam_line₃ θ a 0 ((0 : ℝ), (0 : ℝ), t)).congr_deriv (by simp))

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
lemma jacobiMap_zero [CompleteSpace M] (t : ℝ) :
    jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t) =
      extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p (t • θ : E)) := by
  exact congrArg _ (congrArg (expMap (E := E) p) (jacobiParam_zero_zero t))

/-- `|J_a(t)|² = G(S, S)` in the chart at `x₀`. -/
lemma jacobiGramEntry_eq_chartMetric [CompleteSpace M] {t : ℝ}
    (ht : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) :
    jacobiGramEntry (E := E) p θ a a t =
      chartMetric x₀ (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
        (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) := by
  rw [fderiv_jacobiMap_s ht, jacobiMap_zero]
  exact inner_eq_chartMetric ht _ _

/-- `(|J_a|²)'(t) = 2 G(D_t S, S)`, computed in the chart at `x₀`. -/
theorem hasDerivAt_jacobiGramEntry_chart [CompleteSpace M] {t : ℝ}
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
  have hq : ℓ t ∈ jacobiDom θ a 0 p x₀ := mem_jacobiDom_zero ht
  have h1 := hfam.hasDerivAt_gram hℓd hq ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  have hopen : ∀ᶠ τ in 𝓝 t, expMap (E := E) p (τ • θ : E) ∈ (chartAt E x₀).source := by
    have hc : Continuous fun τ : ℝ ↦ expMap (E := E) p (τ • θ : E) :=
      (continuous_expMap_fiber p).comp (continuous_id.smul continuous_const)
    exact hc.continuousAt.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds ht)
  have heq : (fun τ ↦ chartMetric x₀ (F (ℓ τ)) (fderiv ℝ F (ℓ τ) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (fderiv ℝ F (ℓ τ) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) =ᶠ[𝓝 t]
      jacobiGramEntry (E := E) p θ a a := by
    filter_upwards [hopen] with τ hτ
    exact (jacobiGramEntry_eq_chartMetric hτ).symm
  refine (h1.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [chartMetric_symm x₀ _ (fderiv ℝ F (ℓ t) _)]
  ring

/-- **Derivative of the Gauss lemma along the `s`-curves** (`g_p(θ, a) = 0`):
`G(D_t S, S) + G(P, ∂_s S + Γ(S, S)) = t g_p(a, a)`. -/
theorem chartMetric_jacCov_add_acc [CompleteSpace M]
    (hθa : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a = 0) {t : ℝ}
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
  have hq : q ∈ jacobiDom θ a 0 p x₀ := mem_jacobiDom_zero ht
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

/-! ### The distance to the centre of a normal ball, in the chart at `x₀` -/

section Barrier

variable {y : M} {ρ : ℝ} {e : OpenPartialHomeomorph E M}

/-- `d(·, y)` read in the chart at `x₀` through a normal ball `e` at `y`:
`u ↦ ‖e⁻¹(φ_{x₀}⁻¹ u)‖_{g_y}`. -/
def distChart (x₀ y : M) (e : OpenPartialHomeomorph E M) (u : E) : ℝ :=
  √(chartMetric y (extChartAt 𝓘(ℝ, E) y y) (e.symm ((extChartAt 𝓘(ℝ, E) x₀).symm u))
    (e.symm ((extChartAt 𝓘(ℝ, E) x₀).symm u)))

lemma distChart_eq (he : IsNormalBall E y ρ e) {x : M} (hxe : x ∈ e.target)
    (hx : x ∈ (chartAt E x₀).source) :
    distChart x₀ y e (extChartAt 𝓘(ℝ, E) x₀ x) = (edist x y).toReal := by
  have hx' : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x) = x :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])
  have hsrc : e.symm x ∈ tangentBall E y ρ := he.source_eq ▸ e.map_target hxe
  have hexp : expMap (E := E) y (e.symm x) = x :=
    (he.eq_expMap _ (e.map_target hxe)).symm.trans (e.right_inv hxe)
  have h1 := he.edist_expMap hsrc
  rw [hexp, edist_comm] at h1
  rw [distChart, hx', h1, ENNReal.toReal_ofReal (tnorm_nonneg y _), ← inner_eq_chartMetric_self]
  exact (norm_tangentSpace_eq_sqrt y (e.symm x)).symm

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
lemma contDiffAt_distChart (he : IsNormalBall E y ρ e) {x : M} (hxe : x ∈ e.target)
    (hx : x ∈ (chartAt E x₀).source) (hxy : x ≠ y) :
    ContDiffAt ℝ 2 (distChart x₀ y e) (extChartAt 𝓘(ℝ, E) x₀ x) := by
  have hxs : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have hx' : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x) = x :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv hxs
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀).symm
      (extChartAt 𝓘(ℝ, E) x₀ x) :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds ((extChartAt 𝓘(ℝ, E) x₀).map_source hxs))
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm
      ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)) := by
    rw [hx']
    exact he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hxe)
  have hV : ContDiffAt ℝ ∞ (fun u ↦ e.symm ((extChartAt 𝓘(ℝ, E) x₀).symm u))
      (extChartAt 𝓘(ℝ, E) x₀ x) :=
    contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
  set B := chartMetric y (extChartAt 𝓘(ℝ, E) y y) with hB
  have hQ : ContDiffAt ℝ ∞ (fun u ↦ B (e.symm ((extChartAt 𝓘(ℝ, E) x₀).symm u))
      (e.symm ((extChartAt 𝓘(ℝ, E) x₀).symm u))) (extChartAt 𝓘(ℝ, E) x₀ x) :=
    (B.contDiff.contDiffAt.comp _ hV).clm_apply hV
  have hsrc : e.symm x ∈ tangentBall E y ρ := he.source_eq ▸ e.map_target hxe
  have hρ : 0 < ρ := (tnorm_nonneg (E := E) y (e.symm x)).trans_lt ((mem_tangentBall_iff_norm (E := E)).mp hsrc)
  have hne : e.symm x ≠ 0 := by
    intro h0
    have h3 : e (e.symm x) = x := e.right_inv hxe
    rw [h0, he.apply_zero hρ] at h3
    exact hxy h3.symm
  have hpos : 0 < B (e.symm x) (e.symm x) := by
    have h1 : B (e.symm x) (e.symm x) =
        @inner ℝ (TangentSpace 𝓘(ℝ, E) y) _ (e.symm x) (e.symm x) :=
      (inner_eq_chartMetric_self (E := E) (M := M) y (e.symm x) (e.symm x)).symm
    have h2 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) y) _ _ (e.symm x)
    rw [h1, h2]
    exact pow_pos (lt_of_le_of_ne (tnorm_nonneg y _) (Ne.symm ((tnorm_eq_zero y).not.mpr hne))) 2
  have hpos' : B (e.symm ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)))
      (e.symm ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x))) ≠ 0 := by
    rw [hx']; exact hpos.ne'
  exact (hQ.sqrt hpos').of_le (by simp)

end Barrier

/-! ### Second-order touching -/

omit [FiniteDimensional ℝ E] in
/-- `‖θ + s a‖ ≤ 1 + s² ‖a‖² / 2` for a unit `θ ⊥ a` in a real inner product space. -/
lemma norm_add_smul_le_of_inner_eq_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {θ a : V} (hθ : ‖θ‖ = 1) (hθa : inner ℝ θ a = 0) (s : ℝ) :
    ‖θ + s • a‖ ≤ 1 + s * s * inner ℝ a a / 2 := by
  have hsq : ‖θ + s • a‖ ^ 2 = 1 + s * s * inner ℝ a a := by
    rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, hθa, real_inner_self_eq_norm_sq, hθ]
    ring
  have hnn : 0 ≤ inner ℝ a a := real_inner_self_nonneg
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (by nlinarith [mul_nonneg (mul_self_nonneg s) hnn]) two_ne_zero).mp ?_
  rw [hsq]
  nlinarith [sq_nonneg (s * s * inner ℝ a a)]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
lemma tnorm_add_smul_le {θ a : E} (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1)
    (hθa : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a = 0) (s : ℝ) :
    @norm (TangentSpace 𝓘(ℝ, E) p) _ (θ + s • a : E) ≤
      1 + s * s * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a / 2 :=
  norm_add_smul_le_of_inner_eq_zero (V := TangentSpace 𝓘(ℝ, E) p) hθ hθa s

/-- **Second-order touching.** Let `T θ ∈ segDom` (`θ` unit), `a ⊥ θ`, `0 < t < t₁ ≤ T`,
`y = exp_p(t₁ θ)` with a normal ball `e` containing `γ(t) = exp_p(t θ)`, `γ(t)` in the chart at
`x₀`. With `f = distChart x₀ y e`, `F = jacobiMap θ a 0 p x₀`, `q = (0, 0, t)`, `S = ∂_s F(q)`:
`Df(F q) S = 0` and `D²f(F q)(S, S) + Df(F q)(∂_s S) + t g_p(a, a) ≥ 0`. -/
theorem touching_second_order [CompleteSpace M] {y : M} {ρ : ℝ} {e : OpenPartialHomeomorph E M}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1)
    (hθa : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a = 0) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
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
  have hγc : Continuous γs := (continuous_expMap_fiber p).comp
    (continuous_const.smul (continuous_const.add (continuous_id.smul continuous_const)))
  have hγ0 : γs 0 = expMap (E := E) p (t • θ : E) :=
    congrArg (expMap (E := E) p) (show (t • (θ + (0 : ℝ) • a) : E) = t • θ by
      rw [zero_smul, add_zero])
  have hT0 : 0 ≤ T := ht.le.trans (htt₁.le.trans ht₁)
  have hdist : edist (expMap (E := E) p (t • θ : E)) y = ENNReal.ofReal (t₁ - t) := by
    rw [hy, edist_expMap_smul_of_mem_segDom hθ hT ⟨ht.le, htt₁.le.trans ht₁⟩ ⟨ht.le.trans htt₁.le,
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
    exact hγc.continuousAt.eventually h1
  have hline : ∀ s, jacobiParam θ a 0 (q + s • d) = t • (θ + s • a) := fun s : ℝ ↦ jacobiParam_line_s t s
  have hFline : ∀ s, F (q + s • d) = extChartAt 𝓘(ℝ, E) x₀ (γs s) := fun s : ℝ ↦
    congrArg _ (congrArg (expMap (E := E) p) (hline s))
  have hdom : ∀ s, γs s ∈ (chartAt E x₀).source → q + s • d ∈ jacobiDom θ a 0 p x₀ := fun s hs ↦
    ⟨mem_expDomain_of_completeSpace p _,
      (congrArg (· ∈ (chartAt E x₀).source) (congrArg (expMap (E := E) p) (hline s))).mpr hs⟩
  -- the function `h(s) = f(F(q + s d)) + t (1 + s² c / 2)`
  have hlineD : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ q + r • d) d s := fun s : ℝ ↦
    (((hasDerivAt_id s).smul_const d).const_add q).congr_deriv (one_smul ℝ d)
  have hk : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ f (F (q + s • d)) + t * (1 + s * s * c / 2))
      (fderiv ℝ f (F (q + s • d)) (fderiv ℝ F (q + s • d) d) + t * (s * c)) s := by
    filter_upwards [hW] with s hs
    have hfs : ContDiffAt ℝ 2 f (F (q + s • d)) := by
      rw [hFline]; exact contDiffAt_distChart he hs.1 hs.2.1 hs.2.2
    have hFs := hfam.hasFDerivAt (hdom s hs.2.1)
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
    have := hdom 0 (by rw [hγ0]; exact hx); simpa using this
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
    filter_upwards [hW] with s hs
    have hval : ∀ r, γs r ∈ e.target → γs r ∈ (chartAt E x₀).source →
        f (F (q + r • d)) = (edist (γs r) y).toReal := fun r h1 h2 ↦ by
      rw [hFline]; exact distChart_eq he h1 h2
    have h0 := hval 0 (by rw [hγ0]; exact hxe) (by rw [hγ0]; exact hx)
    rw [h0, hγ0, hdist, ENNReal.toReal_ofReal (by linarith), hval s hs.1 hs.2.1]
    have hlow : ENNReal.ofReal (t₁ - t * @norm (TangentSpace 𝓘(ℝ, E) p) _ (θ + s • a : E)) ≤
        edist (γs s) y := by
      have := edist_expMap_ge_of_mem_segDom hθ hT ht.le ht₁ htt₁.le (s • a)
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

/-! ### Identification of the differential of the barrier -/

omit [FiniteDimensional ℝ E] in
/-- In a real inner product space of dimension `m + 1`, a functional with `l v₀ = -1`,
`l vᵢ = 0` (`v₀` unit, `vᵢ ⊥ v₀` linearly independent) is `-⟪v₀, ·⟫`. -/
lemma eq_neg_inner_of_frame {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} (hdim : Module.finrank ℝ V = m + 1) {v₀ : V} {v : Fin m → V}
    (h0 : inner ℝ v₀ v₀ = 1) (hperp : ∀ i, inner ℝ v₀ (v i) = 0) (hind : LinearIndependent ℝ v)
    (l : V → ℝ) (hadd : ∀ x y, l (x + y) = l x + l y) (hsmul : ∀ (c : ℝ) x, l (c • x) = c * l x)
    (hl0 : l v₀ = -1) (hl : ∀ i, l (v i) = 0) (X : V) : l X = -inner ℝ v₀ X := by
  have hperp' : ∀ x ∈ Submodule.span ℝ (Set.range v), inner ℝ v₀ x = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hperp i
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  have hli : LinearIndependent ℝ (Fin.cons v₀ v : Fin (m + 1) → V) :=
    linearIndependent_finCons.mpr ⟨hind, fun hmem ↦ by
      have := hperp' v₀ hmem; rw [h0] at this; exact one_ne_zero this⟩
  have hspan : Submodule.span ℝ (Set.range (Fin.cons v₀ v : Fin (m + 1) → V)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hdim])
  have hX : X ∈ Submodule.span ℝ (Set.range (Fin.cons v₀ v : Fin (m + 1) → V)) := by
    rw [hspan]; exact Submodule.mem_top
  have hl00 : l 0 = 0 := by
    have := hsmul 0 0; rwa [zero_smul, zero_mul] at this
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp only [Fin.cons_zero, hl0, h0]
    · simp only [Fin.cons_succ, hl i, hperp i, neg_zero]
  | zero => rw [hl00, inner_zero_right, neg_zero]
  | add x y _ _ hx hy => rw [hadd, hx, hy, inner_add_right, neg_add]
  | smul c x _ hx => rw [hsmul, hx, real_inner_smul_right, mul_neg]

/-! ### The differential inequality for `|J_a|²` -/

/-- **Key differential inequality.** In the setting of `touching_second_order`, assume moreover
an orthonormal frame `w` of `θ^⊥` (`dim E = m + 1`) with `det G(t) > 0` (no conjugate point at
`t`). Then, with `f = distChart x₀ y e`, `F = jacobiMap θ a 0 p x₀`, `q = (0, 0, t)`,
`S = ∂_s F(q)`:
`(|J_a|²)'(t) ≥ -2 (D²f(F q)(S, S) - Df(F q)(Γ(F q)(S, S)))`. -/
theorem deriv_jacobiGramEntry_ge [CompleteSpace M] {y : M} {ρ : ℝ}
    {e : OpenPartialHomeomorph E M} {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {w : Fin m → E}
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0)
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1)
    (hθa : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a = 0) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
    {t t₁ : ℝ} (ht : 0 < t) (htt₁ : t < t₁) (ht₁ : t₁ ≤ T)
    (hy : y = expMap (E := E) p (t₁ • θ : E)) (he : IsNormalBall E y ρ e)
    (hxe : expMap (E := E) p (t • θ : E) ∈ e.target)
    (hx : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source)
    (hdet : 0 < (jacobiGram (E := E) p θ w t).det) :
    -2 * (fderiv ℝ (fderiv ℝ (distChart x₀ y e)) (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
          (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) -
        fderiv ℝ (distChart x₀ y e) (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
          (christoffelBilin x₀ (jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), t))
            (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
            (fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), t) ((1 : ℝ), (0 : ℝ), (0 : ℝ))))) ≤
      deriv (jacobiGramEntry (E := E) p θ a a) t := by
  set F := jacobiMap θ a 0 p x₀ with hF
  set q : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), t) with hqdef
  set d : ℝ × ℝ × ℝ := ((1 : ℝ), (0 : ℝ), (0 : ℝ)) with hd
  set ee : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), (1 : ℝ)) with hee
  set f := distChart x₀ y e with hf
  set z := expMap (E := E) p (t • θ : E) with hz
  set τ := tangentCoordChange 𝓘(ℝ, E) z x₀ z with hτ
  set σ := tangentCoordChange 𝓘(ℝ, E) x₀ z z with hσ
  have hfam := isChartGeodesicFamily_jacobiMap (θ := θ) (a := a) (b := (0 : E)) (p := p) (x₀ := x₀)
  have hq : q ∈ jacobiDom θ a 0 p x₀ := mem_jacobiDom_zero hx
  have hFq : F q = extChartAt 𝓘(ℝ, E) x₀ z := jacobiMap_zero t
  have hzz : z ∈ (extChartAt 𝓘(ℝ, E) z).source := mem_extChartAt_source z
  have hzx : z ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rw [extChartAt_source]; exact hx
  have hτσ : ∀ Z, τ (σ Z) = Z := fun Z ↦
    (tangentCoordChange_comp ⟨⟨hzx, hzz⟩, hzx⟩).trans (tangentCoordChange_self hzx)
  have hT0 : 0 ≤ T := ht.le.trans (htt₁.le.trans ht₁)
  have hxy : z ≠ y := by
    intro h
    have hd' : edist z y = ENNReal.ofReal (t₁ - t) := by
      rw [hy, edist_expMap_smul_of_mem_segDom hθ hT ⟨ht.le, htt₁.le.trans ht₁⟩
        ⟨ht.le.trans htt₁.le, ht₁⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [h, edist_self] at hd'
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne hd'
  have hf0 : ContDiffAt ℝ 2 f (F q) := by
    rw [hFq]; exact contDiffAt_distChart he hxe hx hxy
  -- `Df(P) = -1`
  have hDP : fderiv ℝ f (F q) (fderiv ℝ F q ee) = -1 := by
    have hγc : Continuous fun τ : ℝ ↦ expMap (E := E) p (τ • θ : E) :=
      (continuous_expMap_fiber p).comp (continuous_id.smul continuous_const)
    have hev : ∀ᶠ r in 𝓝 t, expMap (E := E) p (r • θ : E) ∈ e.target ∧
        expMap (E := E) p (r • θ : E) ∈ (chartAt E x₀).source ∧ 0 < r ∧ r < t₁ := by
      have h1 : ∀ᶠ r in 𝓝 t, expMap (E := E) p (r • θ : E) ∈ e.target :=
        hγc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hxe)
      have h1' : ∀ᶠ r in 𝓝 t, expMap (E := E) p (r • θ : E) ∈ (chartAt E x₀).source :=
        hγc.continuousAt.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds hx)
      filter_upwards [h1, h1', Ioi_mem_nhds ht, Iio_mem_nhds htt₁] with r hr hr' h2 h3
      exact ⟨hr, hr', h2, h3⟩
    have hval : (fun r : ℝ ↦ f (F ((0 : ℝ), (0 : ℝ), r))) =ᶠ[𝓝 t] fun r ↦ t₁ - r := by
      filter_upwards [hev] with r hr
      rw [show F ((0 : ℝ), (0 : ℝ), r) = extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p (r • θ : E)) from
        jacobiMap_zero r, hf, distChart_eq he hr.1 hr.2.1, hy,
        edist_expMap_smul_of_mem_segDom hθ hT ⟨hr.2.2.1.le, hr.2.2.2.le.trans ht₁⟩
          ⟨ht.le.trans htt₁.le, ht₁⟩, abs_sub_comm, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_nonneg (by linarith [hr.2.2.2])]
    have hℓ : ∀ r, HasDerivAt (fun r : ℝ ↦ ((0 : ℝ), (0 : ℝ), r)) ee r := fun r ↦
      (hasDerivAt_const r (0 : ℝ)).prodMk ((hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id r))
    have h1 := hasDerivAt_comp_line hℓ (t := t)
      ((hf0.differentiableAt (by norm_num)).hasFDerivAt.comp q (hfam.hasFDerivAt hq))
    have h2 : HasDerivAt (fun r : ℝ ↦ t₁ - r) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub t₁
    exact h1.unique (h2.congr_of_eventuallyEq hval)
  -- `Df = -G(P, ·)`
  have hDf : ∀ Z : E, fderiv ℝ f (F q) Z = -chartMetric x₀ (F q) (fderiv ℝ F q ee) Z := by
    intro Z
    have hdom : t ∈ geodesicDomain p θ := by rw [geodesicDomain_eq_univ]; trivial
    set v : Fin m → TangentSpace 𝓘(ℝ, E) z := fun i ↦ jacobiVec (E := E) p θ (w i) t with hv
    have hG : jacobiGram (E := E) p θ w t = Matrix.gram ℝ v := by
      ext i j
      rfl
    have hind : LinearIndependent ℝ v := by
      rw [hG] at hdet
      exact Matrix.linearIndependent_of_det_gram_ne_zero hdet.ne'
    have hdimV : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) z) = m + 1 := hdim
    have hv0 : @inner ℝ (TangentSpace 𝓘(ℝ, E) z) _ (radialVel (E := E) p θ t)
        (radialVel (E := E) p θ t) = 1 := by
      refine (inner_dExp_smul_self hdom).trans ?_
      have h1 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) p) _ _ θ
      rw [hθ, one_pow] at h1
      exact h1
    have hperp : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) z) _ (radialVel (E := E) p θ t)
        (jacobiVec (E := E) p θ (w i) t) = 0 := fun i ↦ by
      refine (inner_dExp_radial hdom ht.ne' _).trans ?_
      have h1 := @real_inner_smul_right (TangentSpace 𝓘(ℝ, E) p) _ _ θ (w i) t
      rw [hwθ i, mul_zero] at h1
      exact h1
    have hl0 : fderiv ℝ f (F q) (τ (radialVel (E := E) p θ t)) = -1 := by
      rw [← fderiv_jacobiMap_t (a := a) hx]; exact hDP
    have hl : ∀ i, fderiv ℝ f (F q) (τ (jacobiVec (E := E) p θ (w i) t)) = 0 := fun i ↦ by
      have h := (touching_second_order (a := w i) hθ (hwθ i) hT ht htt₁ ht₁ hy he hxe hx).1
      rw [fderiv_jacobiMap_s hx, jacobiMap_zero] at h
      rw [hFq]; exact h
    have key := eq_neg_inner_of_frame (V := TangentSpace 𝓘(ℝ, E) z) hdimV hv0 hperp hind
      (fun X ↦ fderiv ℝ f (F q) (τ X))
      (fun X Y ↦ (congrArg (fderiv ℝ f (F q)) (map_add τ X Y)).trans (map_add _ _ _))
      (fun c X ↦ (congrArg (fderiv ℝ f (F q)) (map_smul τ c X)).trans
        ((map_smul _ c (τ X)).trans (smul_eq_mul _ _))) hl0 hl (σ Z)
    rw [hτσ] at key
    rw [key, inner_eq_chartMetric hx, hτσ, ← fderiv_jacobiMap_t (a := a) hx, ← hFq]
  -- assemble
  have htouch : 0 ≤ fderiv ℝ (fderiv ℝ f) (F q) (fderiv ℝ F q d) (fderiv ℝ F q d) +
      fderiv ℝ f (F q) (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d) +
      t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a :=
    (touching_second_order (a := a) hθ hθa hT ht htt₁ ht₁ hy he hxe hx).2
  have hgauss : chartMetric x₀ (F q) (jacCov x₀ F ee d q) (fderiv ℝ F q d) +
      chartMetric x₀ (F q) (fderiv ℝ F q ee) (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d +
        christoffelBilin x₀ (F q) (fderiv ℝ F q d) (fderiv ℝ F q d)) =
      t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a a :=
    chartMetric_jacCov_add_acc (x₀ := x₀) hθa hx
  have hderiv : deriv (jacobiGramEntry (E := E) p θ a a) t =
      2 * chartMetric x₀ (F q) (jacCov x₀ F ee d q) (fderiv ℝ F q d) :=
    (hasDerivAt_jacobiGramEntry_chart (x₀ := x₀) (a := a) hx).deriv
  have hsplit := hDf (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d)
  have hsplit2 := hDf (christoffelBilin x₀ (F q) (fderiv ℝ F q d) (fderiv ℝ F q d))
  have hlin : chartMetric x₀ (F q) (fderiv ℝ F q ee) (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d +
      christoffelBilin x₀ (F q) (fderiv ℝ F q d) (fderiv ℝ F q d)) =
      chartMetric x₀ (F q) (fderiv ℝ F q ee) (fderiv ℝ (fun q ↦ fderiv ℝ F q d) q d) +
      chartMetric x₀ (F q) (fderiv ℝ F q ee)
        (christoffelBilin x₀ (F q) (fderiv ℝ F q d) (fderiv ℝ F q d)) := map_add _ _ _
  rw [hderiv]
  linarith

/-! ### No conjugate points before the cut time -/

omit [FiniteDimensional ℝ E] in
lemma inner_sum_smul_right' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    (x : V) (c : Fin m → ℝ) (v : Fin m → V) :
    inner ℝ x (∑ i, c i • v i) = ∑ i, c i * inner ℝ x (v i) := by
  simp [inner_sum, real_inner_smul_right]

omit [FiniteDimensional ℝ E] in
lemma inner_map_sum_smul {U V : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {m : ℕ} (L : U →ₗ[ℝ] V) (c : Fin m → ℝ) (w : Fin m → U) :
    inner ℝ (L (∑ i, c i • w i)) (L (∑ i, c i • w i)) =
      c ⬝ᵥ (Matrix.gram ℝ (fun i ↦ L (w i)) *ᵥ c) := by
  have := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (fun i ↦ L (w i)) c c
  simp only [star_trivial] at this
  rw [this, map_sum]
  simp only [map_smul]

omit [FiniteDimensional ℝ E] in
/-- Compactness bound for a continuous family of quadratic functions. -/
lemma exists_bound_quadratic {K : Set ℝ} (hK : IsCompact K) (B : ℝ → E → ℝ)
    (hB : ContinuousOn (fun z : ℝ × E ↦ B z.1 z.2) (K ×ˢ Metric.sphere (0 : E) 1))
    (hhom : ∀ t ∈ K, ∀ (c : ℝ) X, B t (c • X) = c ^ 2 * B t X) [FiniteDimensional ℝ E] :
    ∃ C, ∀ t ∈ K, ∀ X, |B t X| ≤ C * ‖X‖ ^ 2 := by
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hB
  refine ⟨C, fun t ht X ↦ ?_⟩
  rcases eq_or_ne X 0 with rfl | hX
  · have := hhom t ht 0 0
    rw [zero_smul, zero_pow two_ne_zero, zero_mul] at this
    rw [this, abs_zero, norm_zero]; simp
  · have hn : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hXe : X = ‖X‖ • (‖X‖⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hu : ‖X‖⁻¹ • X ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := hC (t, ‖X‖⁻¹ • X) ⟨ht, hu⟩
    rw [Real.norm_eq_abs] at h1
    rw [hXe, hhom t ht, abs_mul, abs_of_nonneg (sq_nonneg _), ← hXe, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- **Jacobi's theorem (no conjugate points before the cut time).** Let `dim E = m + 1`, `θ` a unit
vector of `T_pM`, `w` an orthonormal frame of `θ^⊥` and `T θ ∈ segDom` (the radial geodesic is
minimizing on `[0, T]`). Then the Gram determinant of the Jacobi fields `D exp_p(tθ)[t wᵢ]` is
positive for `0 < t < T`; equivalently `D exp_p(tθ)` is invertible. This discharges the
no-conjugate-point hypothesis `hdet` of `jacobiDensity_comparison` up to the cut time. -/
theorem det_jacobiGram_pos [CompleteSpace M] {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {w : Fin m → E}
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0) {T : ℝ}
    (hT : (T • θ : E) ∈ segDom E p) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 < (jacobiGram (E := E) p θ w t).det := by
  set D : ℝ → ℝ := fun s ↦ (jacobiGram (E := E) p θ w s).det with hDdef
  have hdomU : ∀ s : ℝ, s ∈ geodesicDomain p θ := fun s ↦ by rw [geodesicDomain_eq_univ]; trivial
  have hDc : Continuous D := by
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    exact continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_jacobiGram (hdomU s) i j).continuousAt
  have hgram : ∀ s, jacobiGram (E := E) p θ w s = Matrix.gram ℝ (fun i ↦ (dExp p (s • θ : E)
      (s • w i) : TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (s • θ : E)))) := fun s ↦ by
    ext i j; rfl
  have hDnn : ∀ s, 0 ≤ D s := fun s ↦ by
    simp only [hDdef]; rw [hgram s]; exact Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
  -- positivity for small times
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ s ∈ Ioo 0 δ, 0 < D s := by
    have h1 := tendsto_jacobiDensity_div_pow (E := E) (p := p) (θ := θ) hw
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 : ℝ) / 2 < jacobiDensity (E := E) p θ w s / s ^ m :=
      h1 (Ioi_mem_nhds (by norm_num))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h2)
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    have h3 := hδ' (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1
    have h4 : 0 < jacobiDensity (E := E) p θ w s := by
      have := (lt_trans (by norm_num) h3 : (0 : ℝ) < _)
      exact (div_pos_iff_of_pos_right (pow_pos hs.1 m)).mp this
    exact Real.sqrt_pos.mp h4
  by_contra hneg
  have hDt : D t = 0 := le_antisymm (not_lt.mp hneg) (hDnn t)
  set δ' := min δ t / 2 with hδ'
  have hδ'pos : 0 < δ' := by have := ht.1; positivity
  have hδ'δ : δ' < δ := by have := min_le_left δ t; linarith
  have hδ't : δ' ≤ t := by have := min_le_right δ t; linarith
  set S' := Icc δ' t ∩ {s | D s = 0} with hS'
  have hS'c : IsClosed S' := isClosed_Icc.inter (isClosed_eq hDc continuous_const)
  have hS'ne : S'.Nonempty := ⟨t, ⟨hδ't, le_rfl⟩, hDt⟩
  have hS'b : BddBelow S' := ⟨δ', fun s hs ↦ hs.1.1⟩
  set t₀ := sInf S' with ht₀
  have ht₀S : t₀ ∈ S' := hS'c.csInf_mem hS'ne hS'b
  have ht₀pos : 0 < t₀ := hδ'pos.trans_le ht₀S.1.1
  have ht₀T : t₀ < T := ht₀S.1.2.trans_lt ht.2
  have hpos : ∀ s ∈ Ioo 0 t₀, 0 < D s := by
    intro s hs
    by_cases hsδ : s < δ
    · exact hsmall s ⟨hs.1, hsδ⟩
    · refine lt_of_le_of_ne (hDnn s) (Ne.symm fun h0 ↦ ?_)
      have hmem : s ∈ S' := ⟨⟨by linarith [not_lt.mp hsδ], hs.2.le.trans ht₀S.1.2⟩, h0⟩
      exact absurd (csInf_le hS'b hmem) (not_le.mpr hs.2)
  -- a null direction at `t₀`
  obtain ⟨c, hc0, hcG⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht₀S.2
  set a : E := ∑ i, c i • w i with ha
  have hθa : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a = 0 := by
    have := inner_sum_smul_right' (V := TangentSpace 𝓘(ℝ, E) p) θ c w
    refine this.trans ?_
    simp [hwθ]
  set φ := jacobiGramEntry (E := E) p θ a a with hφ
  have hφG : ∀ s, φ s = c ⬝ᵥ (jacobiGram (E := E) p θ w s *ᵥ c) := fun s ↦ by
    rw [hgram s]
    exact inner_map_sum_smul (U := TangentSpace 𝓘(ℝ, E) p)
      (V := TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (s • θ : E)))
      ((dExp p (s • θ : E) : TangentSpace 𝓘(ℝ, E) p →L[ℝ] _).comp
        (s • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) p)) :
          TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] _) c w
  have hφ0 : φ t₀ = 0 := by rw [hφG, hcG, dotProduct_zero]
  have hφpos : ∀ s ∈ Ioo 0 t₀, 0 < φ s := fun s hs ↦ by
    rw [hφG, hgram s]
    have hpd := (Matrix.posSemidef_gram ℝ _).posDef_iff_det_ne_zero.mpr
      (by rw [← hgram s]; exact (hpos s hs).ne')
    have := hpd.dotProduct_mulVec_pos hc0
    simpa using this
  -- the differential inequality near `t₀`
  set γ : ℝ → M := fun s ↦ expMap (E := E) p (s • θ : E) with hγ
  have hγc : Continuous γ := (continuous_expMap_fiber p).comp (continuous_id.smul continuous_const)
  set x₀ := γ t₀ with hx₀
  obtain ⟨ρ, hρ, hU⟩ := exists_uniform_isNormalBall (E := E) x₀
  obtain ⟨C₁, hC₁, hC₁ev⟩ := eventually_norm_tangentCoordChange_le (E := E) x₀
  have hUt : ∀ᶠ s in 𝓝 t₀, ∃ e, IsNormalBall E (γ s) ρ e := hγc.continuousAt.eventually hU
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.mp hUt
  set t₁ := min (t₀ + min δ₁ (ρ / 2) / 2) T with ht₁
  have ht₀t₁ : t₀ < t₁ := lt_min (by have := lt_min hδ₁ (half_pos hρ); linarith) ht₀T
  have ht₁T : t₁ ≤ T := min_le_right _ _
  have ht₁δ : t₁ - t₀ < min δ₁ (ρ / 2) := by
    have := min_le_left (t₀ + min δ₁ (ρ / 2) / 2) T
    have := lt_min hδ₁ (half_pos hρ)
    linarith
  obtain ⟨e, he⟩ := hδ₁' (show dist t₁ t₀ < δ₁ by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; exact ht₁δ.trans_le (min_le_left _ _))
  set y := γ t₁ with hy
  -- distances along the ray
  have hray : ∀ s ∈ Icc 0 t₁, edist (γ s) y = ENNReal.ofReal (t₁ - s) := fun s hs ↦ by
    rw [hy, hγ]; simp only
    rw [edist_expMap_smul_of_mem_segDom hθ hT ⟨hs.1, hs.2.trans ht₁T⟩
      ⟨ht₀pos.le.trans ht₀t₁.le, ht₁T⟩, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
  have htarget : ∀ s ∈ Icc 0 t₁, t₁ - s < ρ → γ s ∈ e.target := fun s hs hsρ ↦ by
    rw [he.target_eq_image, ← he.eball_eq_image hρ le_rfl, Metric.mem_eball, hray s hs]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hsρ
  have hx₀e : x₀ ∈ e.target :=
    htarget t₀ ⟨ht₀pos.le, ht₀t₁.le⟩ (by linarith [ht₁δ, min_le_right δ₁ (ρ / 2)])
  -- choose `ε`
  have hev : ∀ᶠ s in 𝓝 t₀, γ s ∈ e.target ∧ γ s ∈ (chartAt E x₀).source ∧
      (∀ v : E, ‖tangentCoordChange 𝓘(ℝ, E) (γ s) x₀ (γ s) v‖ ≤
        C₁ * @norm (TangentSpace 𝓘(ℝ, E) (γ s)) _ v) := by
    have h1 : ∀ᶠ s in 𝓝 t₀, γ s ∈ e.target :=
      hγc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hx₀e)
    have h2 : ∀ᶠ s in 𝓝 t₀, γ s ∈ (chartAt E x₀).source :=
      hγc.continuousAt.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds
        (mem_chart_source E x₀))
    have h3 := hγc.continuousAt.eventually hC₁ev
    filter_upwards [h1, h2, h3] with s h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨ε₀, hε₀, hε₀'⟩ := Metric.eventually_nhds_iff.mp hev
  set ε := min (ε₀ / 2) (t₀ / 2) with hε
  have hεpos : 0 < ε := by positivity
  have hεt₀ : ε < t₀ := by have := min_le_right (ε₀ / 2) (t₀ / 2); linarith
  have hgood : ∀ s ∈ Icc (t₀ - ε) t₀, γ s ∈ e.target ∧ γ s ∈ (chartAt E x₀).source ∧
      (∀ v : E, ‖tangentCoordChange 𝓘(ℝ, E) (γ s) x₀ (γ s) v‖ ≤
        C₁ * @norm (TangentSpace 𝓘(ℝ, E) (γ s)) _ v) := fun s hs ↦ hε₀' (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, min_le_left (ε₀ / 2) (t₀ / 2)])
  -- the quadratic bound
  set f := distChart x₀ y e with hf
  set u : ℝ → E := fun s ↦ extChartAt 𝓘(ℝ, E) x₀ (γ s) with hu
  have hne : ∀ s ∈ Icc (t₀ - ε) t₀, γ s ≠ y := fun s hs h ↦ by
    have := hray s ⟨by linarith [hs.1], hs.2.trans ht₀t₁.le⟩
    rw [h, edist_self] at this
    exact (ENNReal.ofReal_pos.mpr (by linarith [hs.2])).ne this
  have hf2 : ∀ s ∈ Icc (t₀ - ε) t₀, ContDiffAt ℝ 2 f (u s) := fun s hs ↦
    contDiffAt_distChart he (hgood s hs).1 (hgood s hs).2.1 (hne s hs)
  have hutgt : ∀ s ∈ Icc (t₀ - ε) t₀, u s ∈ (extChartAt 𝓘(ℝ, E) x₀).target := fun s hs ↦
    (extChartAt 𝓘(ℝ, E) x₀).map_source (by rw [extChartAt_source]; exact (hgood s hs).2.1)
  have huc : ContinuousOn u (Icc (t₀ - ε) t₀) :=
    (continuousOn_extChartAt x₀).comp hγc.continuousOn fun s hs ↦ by
      rw [extChartAt_source]; exact (hgood s hs).2.1
  set B : ℝ → E → ℝ := fun s X ↦ fderiv ℝ (fderiv ℝ f) (u s) X X -
    fderiv ℝ f (u s) (christoffel x₀ (u s) X) with hBdef
  have hBc : ContinuousOn (fun z : ℝ × E ↦ B z.1 z.2)
      (Icc (t₀ - ε) t₀ ×ˢ Metric.sphere (0 : E) 1) := by
    intro z hz
    have hs := hz.1
    have hD1' := (hf2 z.1 hs).fderiv_right (m := 1) (by norm_num)
    have hD2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) (u z.1) :=
      (hD1'.fderiv_right (m := 0) (by norm_num)).continuousAt
    have hD1 : ContinuousAt (fderiv ℝ f) (u z.1) := hD1'.continuousAt
    have huz : ContinuousWithinAt (fun z : ℝ × E ↦ u z.1)
        (Icc (t₀ - ε) t₀ ×ˢ Metric.sphere (0 : E) 1) z :=
      (huc z.1 hs).comp continuousWithinAt_fst fun z hz ↦ hz.1
    have hΓ : ContinuousWithinAt (fun z : ℝ × E ↦ christoffel x₀ (u z.1) z.2)
        (Icc (t₀ - ε) t₀ ×ˢ Metric.sphere (0 : E) 1) z :=
      (contDiffAt_christoffel (hutgt z.1 hs) z.2).continuousAt.comp_continuousWithinAt
        (f := fun z : ℝ × E ↦ (u z.1, z.2)) (huz.prodMk continuousWithinAt_snd)
    exact (((hD2.comp_continuousWithinAt (f := fun z : ℝ × E ↦ u z.1) huz).clm_apply
      continuousWithinAt_snd).clm_apply continuousWithinAt_snd).sub
      ((hD1.comp_continuousWithinAt (f := fun z : ℝ × E ↦ u z.1) huz).clm_apply hΓ)
  have hBhom : ∀ s ∈ Icc (t₀ - ε) t₀, ∀ (c : ℝ) X, B s (c • X) = c ^ 2 * B s X := by
    intro s hs c X
    simp only [hBdef, map_smul, smul_apply, smul_eq_mul,
      christoffel_smul (hutgt s hs)]
    ring
  obtain ⟨K₀, hK₀⟩ := exists_bound_quadratic isCompact_Icc B hBc hBhom
  have hineq : ∀ s ∈ Ioo (t₀ - ε) t₀, -(2 * |K₀| * C₁ ^ 2) * φ s ≤ deriv φ s := by
    intro s hs
    have hsI : s ∈ Icc (t₀ - ε) t₀ := Ioo_subset_Icc_self hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hkey := deriv_jacobiGramEntry_ge (x₀ := x₀) (a := a) hdim hwθ hθ hθa hT hs0
      (hs.2.trans ht₀t₁) ht₁T rfl he (hgood s hsI).1 (hgood s hsI).2.1 (hpos s ⟨hs0, hs.2⟩)
    have hFs : jacobiMap θ a 0 p x₀ ((0 : ℝ), (0 : ℝ), s) = u s := jacobiMap_zero s
    rw [hFs, christoffelBilin_self (hutgt s hsI)] at hkey
    set S := fderiv ℝ (jacobiMap θ a 0 p x₀) ((0 : ℝ), (0 : ℝ), s) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
      with hSdef
    have hB := hK₀ s hsI S
    have hS : ‖S‖ ≤ C₁ * √(φ s) := by
      rw [hSdef, fderiv_jacobiMap_s (hgood s hsI).2.1]
      refine ((hgood s hsI).2.2 _).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_tangentSpace_eq_sqrt _ _).le hC₁.le
    have hS2 : ‖S‖ ^ 2 ≤ C₁ ^ 2 * φ s := by
      have := pow_le_pow_left₀ (norm_nonneg _) hS 2
      rwa [mul_pow, Real.sq_sqrt (hφpos s ⟨hs0, hs.2⟩).le] at this
    have h1 := (abs_le.mp hB).2
    have h2 := mul_le_mul_of_nonneg_left hS2 (abs_nonneg K₀)
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self K₀) (sq_nonneg ‖S‖)
    have hkey' : -2 * B s S ≤ deriv φ s := hkey
    nlinarith
  have hφd : ∀ s, HasDerivAt φ (deriv φ s) s := fun s ↦
    (jacobi_local (E := E) (hdomU s) a a).1.differentiableAt.hasDerivAt
  have hφcont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφd s).continuousAt
  have hfin := pos_of_deriv_ge_neg_mul (a := t₀ - ε) (b := t₀) (C := 2 * |K₀| * C₁ ^ 2)
    (by linarith) hφcont.continuousOn (fun s _ ↦ hφd s) hineq
    (hφpos (t₀ - ε) ⟨by linarith, by linarith⟩)
  rw [hφ0] at hfin
  exact lt_irrefl 0 hfin

end IntermediateCurvature
