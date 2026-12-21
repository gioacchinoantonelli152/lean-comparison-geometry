module

public import IntermediateCurvature.Analysis.LaplacianDistance
public import RicciGeometry.Manifold.LocalJacobiA

/-!
# The Laplacian of `‖V ·‖_q` for a local inverse `V` of `exp_q`, without completeness

Reading (A) of Theorems 10.4, 11.1-11.3 (auxiliary
file). This is `IntermediateCurvature/Analysis/LaplacianDistance2.lean` (IC) verbatim with
`[CompleteSpace M]` removed; the only change is that `LocalExpInverseOfDom q θ t₀ V` carries the
extra field `dom : t₀ ∈ geodesicDomain q θ` (replacing `continuous_expMap_fiber` in
`eventually_chartFun` by openness of the fibre domain). Names: IC `LocalExpInverse`,
`localRadius` become `LocalExpInverseOfDom`, `localRadiusOfDom`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- `r = ‖V ·‖_q`. -/
def localRadiusOfDom (q : M) (V : M → E) (y : M) : ℝ := @norm (TangentSpace 𝓘(ℝ, E) q) _ (V y)

/-- `V` is a local inverse of `exp_q` near `exp_q(t₀ θ)`, `θ` unit, `t₀ > 0`. -/
structure LocalExpInverseOfDom (q : M) (θ : E) (t₀ : ℝ) (V : M → E) : Prop where
  unit : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1
  pos : 0 < t₀
  dom : t₀ ∈ geodesicDomain q θ
  smooth : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ V (expMap (E := E) q (t₀ • θ : E))
  apply_self : V (expMap (E := E) q (t₀ • θ : E)) = t₀ • θ
  left_inv : ∀ᶠ v in 𝓝 (t₀ • θ : E), V (expMap (E := E) q v) = v

variable {q : M} {θ : E} {t₀ : ℝ} {V : M → E}

namespace LocalExpInverseOfDom

variable (hV : LocalExpInverseOfDom q θ t₀ V)
include hV

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- `r` is smooth at `x`. -/
theorem contMDiffAt :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)) := by
  have hne : V (expMap (E := E) q (t₀ • θ : E)) ≠ 0 := by
    rw [hV.apply_self]
    intro h
    have h1 := tnorm_unit_smul q hV.unit hV.pos.le
    rw [h, (tnorm_eq_zero q).mpr rfl] at h1
    exact hV.pos.ne h1
  exact (contDiffAt_tnorm q hne).contMDiffAt.comp _ hV.smooth

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
theorem contMDiffAt_two :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)) :=
  hV.contMDiffAt.of_le (by simp)

/-- `r ∘ φ_x⁻¹ (φ_x (exp_q u)) = ‖u‖_q` for `u` near `t₀ θ`. -/
theorem eventually_chartFun :
    ∀ᶠ u in 𝓝 (t₀ • θ : E), chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E))
      (extChartAt 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E)) (expMap (E := E) q u)) =
        @norm (TangentSpace 𝓘(ℝ, E) q) _ u := by
  set x := expMap (E := E) q (t₀ • θ : E) with hx
  have hc : ContinuousAt (fun u : E ↦ expMap (E := E) q u) (t₀ • θ) :=
    (continuousOn_expMap_fiber (E := E) q).continuousAt
      ((isOpen_expDomain_fiber (E := E) q).mem_nhds (smul_mem_expDomain_iff.mpr hV.dom))
  have hsrc : ∀ᶠ u in 𝓝 (t₀ • θ : E), expMap (E := E) q u ∈ (extChartAt 𝓘(ℝ, E) x).source :=
    hc.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
  filter_upwards [hsrc, hV.left_inv] with u h1 h2
  show localRadiusOfDom q V ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x _)) = _
  rw [(extChartAt 𝓘(ℝ, E) x).left_inv h1, localRadiusOfDom, h2]

/-- The values of `r` along a line of the radial variation. -/
theorem eventually_chartFun_line (b : E) {d : ℝ × ℝ × ℝ} {u : ℝ → E} (hu : Continuous u)
    (hu0 : u 0 = t₀ • θ)
    (hpar : ∀ τ : ℝ, jacobiParam θ b 0 (((0 : ℝ), (0 : ℝ), t₀) + τ • d) = u τ) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E))
      (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E)) (((0 : ℝ), (0 : ℝ), t₀) + τ • d)) =
        @norm (TangentSpace 𝓘(ℝ, E) q) _ (u τ) := by
  have hc : Tendsto u (𝓝 0) (𝓝 (t₀ • θ)) := by
    have := hu.continuousAt (x := 0)
    rwa [ContinuousAt, hu0] at this
  filter_upwards [hc.eventually hV.eventually_chartFun] with τ hτ
  rw [← hτ, ← hpar τ]
  rfl

/-- Along the `s`-line of the variation: `r(exp_q(t₀(θ + τ b))) = t₀ √(1 + τ² |b|²)`. -/
theorem chart_line_s (b : E) (hθb : @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ b = 0) :
    (fun τ : ℝ ↦ chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E))
      (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))
        (((0 : ℝ), (0 : ℝ), t₀) + τ • ((1 : ℝ), (0 : ℝ), (0 : ℝ))))) =ᶠ[𝓝 0]
      fun τ ↦ t₀ * √(1 + τ * τ * @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ b b) := by
  have hu : Continuous fun τ : ℝ ↦ (t₀ • (θ + τ • b) : E) :=
    continuous_const.smul (continuous_const.add (continuous_id.smul continuous_const))
  filter_upwards [hV.eventually_chartFun_line b hu (by simp) (fun τ ↦ jacobiParam_line_s t₀ τ)]
    with τ hτ
  rw [hτ, tnorm_smul, abs_of_pos hV.pos, tnorm_eq_sqrt_chartMetric]
  congr 2
  have h1 : chartMetric q (extChartAt 𝓘(ℝ, E) q q) θ θ = 1 := by
    rw [← inner_eq_chartMetric_self]
    have := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) q) _ _ θ
    rw [this, hV.unit, one_pow]
  have h2 : chartMetric q (extChartAt 𝓘(ℝ, E) q q) θ b = 0 := by
    rw [← inner_eq_chartMetric_self]; exact hθb
  have h3 : chartMetric q (extChartAt 𝓘(ℝ, E) q q) b θ = 0 := by
    rw [← inner_eq_chartMetric_self]
    exact (@real_inner_comm (TangentSpace 𝓘(ℝ, E) q) _ _ θ b).trans hθb
  rw [inner_eq_chartMetric_self q b b]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, h1, h2, h3]
  ring

/-- Along the `t`-line of the variation: `r(exp_q((t₀ + τ) θ)) = t₀ + τ`. -/
theorem chart_line_t (b : E) :
    (fun τ : ℝ ↦ chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E))
      (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))
        (((0 : ℝ), (0 : ℝ), t₀) + τ • ((0 : ℝ), (0 : ℝ), (1 : ℝ))))) =ᶠ[𝓝 0]
      fun τ ↦ t₀ + τ := by
  have hu : Continuous fun τ : ℝ ↦ ((t₀ + τ) • θ : E) :=
    (continuous_const.add continuous_id).smul continuous_const
  have hpar : ∀ τ : ℝ, jacobiParam θ b 0 (((0 : ℝ), (0 : ℝ), t₀) + τ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
      = ((t₀ + τ) • θ : E) := fun τ ↦ by simp [jacobiParam]
  have hpos : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < t₀ + τ := by
    have : ContinuousAt (fun τ : ℝ ↦ t₀ + τ) 0 := (continuous_const.add continuous_id).continuousAt
    exact this.eventually (Ioi_mem_nhds (by simpa using hV.pos))
  filter_upwards [hV.eventually_chartFun_line b hu (by simp) hpar, hpos] with τ hτ hτ'
  rw [hτ, tnorm_unit_smul q hV.unit hτ'.le]

end LocalExpInverseOfDom

/-! ### Explicit scalar functions -/

lemma hasDerivAt_mul_sqrt (t₀ c : ℝ) (hc : 0 ≤ c) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ t₀ * √(1 + τ * τ * c)) (t₀ * (τ * c / √(1 + τ * τ * c))) τ := by
  have hpos : 0 < 1 + τ * τ * c := by nlinarith [mul_self_nonneg τ]
  have hf : HasDerivAt (fun τ : ℝ ↦ 1 + τ * τ * c) ((1 * τ + τ * 1) * c) τ :=
    (((hasDerivAt_id' τ).mul (hasDerivAt_id' τ)).mul_const c).const_add 1
  have h := (hf.sqrt hpos.ne').const_mul t₀
  convert h using 1
  have hs : √(1 + τ * τ * c) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  ring

lemma hasDerivAt_div_sqrt (t₀ c : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ t₀ * (τ * c / √(1 + τ * τ * c))) (t₀ * c) 0 := by
  have hf : HasDerivAt (fun τ : ℝ ↦ 1 + τ * τ * c) ((1 * 0 + 0 * 1) * c) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).mul_const c).const_add 1
  have h1 : (1 : ℝ) + 0 * 0 * c ≠ 0 := by simp
  have hs := hf.sqrt h1
  have hs1 : √((1 : ℝ) + 0 * 0 * c) ≠ 0 := by simp
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const c).div hs hs1).const_mul t₀
  convert h using 1
  norm_num

namespace LocalExpInverseOfDom

variable (hV : LocalExpInverseOfDom q θ t₀ V)
include hV

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
lemma contDiffAt_chartFun_jacobiMap (b : E) :
    ContDiffAt ℝ 2 (chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)))
      (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E)) ((0 : ℝ), (0 : ℝ), t₀)) := by
  rw [jacobiMap_zero_eq]
  exact contDiffAt_chartFun hV.contMDiffAt_two

omit hV in
lemma contDiffAt_jacobiMap_zero (hdom : t₀ ∈ geodesicDomain q θ) (b : E) :
    ContDiffAt ℝ 2 (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) ((0 : ℝ), (0 : ℝ), t₀) :=
  (isChartGeodesicFamily_jacobiMap (θ := θ) (a := b) (b := (0 : E)) (p := q)
    (x₀ := expMap (E := E) q (t₀ • θ : E))).contDiffAt_two
    (mem_jacobiDom_zero_of_dom hdom (mem_chart_source E _))

/-- First and second derivatives of `r` along the `s`-line (`b ⊥ θ`). -/
theorem deriv_line_s (b : E) (hθb : @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ b = 0) :
    fderiv ℝ (chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)))
        (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E)) ((0 : ℝ), (0 : ℝ), t₀))
        (fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) ((0 : ℝ), (0 : ℝ), t₀)
          ((1 : ℝ), (0 : ℝ), (0 : ℝ))) = 0 ∧
      fderiv ℝ (fderiv ℝ (chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E))))
          (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E)) ((0 : ℝ), (0 : ℝ), t₀))
          (fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) ((0 : ℝ), (0 : ℝ), t₀)
            ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) ((0 : ℝ), (0 : ℝ), t₀)
            ((1 : ℝ), (0 : ℝ), (0 : ℝ))) +
        fderiv ℝ (chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)))
          (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E)) ((0 : ℝ), (0 : ℝ), t₀))
          (fderiv ℝ (fun q' ↦ fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) q'
            ((1 : ℝ), (0 : ℝ), (0 : ℝ))) ((0 : ℝ), (0 : ℝ), t₀) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) =
        t₀ * @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ b b := by
  have hc : 0 ≤ @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ b b :=
    @real_inner_self_nonneg (TangentSpace 𝓘(ℝ, E) q) _ _ b
  obtain ⟨h1, h2⟩ := second_deriv_along_line (hV.contDiffAt_chartFun_jacobiMap b)
    (contDiffAt_jacobiMap_zero hV.dom b) (hV.chart_line_s b hθb)
    (Eventually.of_forall (hasDerivAt_mul_sqrt t₀ _ hc)) (hasDerivAt_div_sqrt t₀ _)
  exact ⟨by rw [h1]; simp, h2⟩

/-- First and second derivatives of `r` along the `t`-line. -/
theorem deriv_line_t (b : E) :
    fderiv ℝ (chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)))
        (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E)) ((0 : ℝ), (0 : ℝ), t₀))
        (fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) ((0 : ℝ), (0 : ℝ), t₀)
          ((0 : ℝ), (0 : ℝ), (1 : ℝ))) = 1 ∧
      fderiv ℝ (fderiv ℝ (chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E))))
          (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E)) ((0 : ℝ), (0 : ℝ), t₀))
          (fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) ((0 : ℝ), (0 : ℝ), t₀)
            ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
          (fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) ((0 : ℝ), (0 : ℝ), t₀)
            ((0 : ℝ), (0 : ℝ), (1 : ℝ))) +
        fderiv ℝ (chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)))
          (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E)) ((0 : ℝ), (0 : ℝ), t₀))
          (fderiv ℝ (fun q' ↦ fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) q'
            ((0 : ℝ), (0 : ℝ), (1 : ℝ))) ((0 : ℝ), (0 : ℝ), t₀) ((0 : ℝ), (0 : ℝ), (1 : ℝ))) =
        0 :=
  second_deriv_along_line (k := fun _ ↦ 1) (hV.contDiffAt_chartFun_jacobiMap b)
    (contDiffAt_jacobiMap_zero hV.dom b) (hV.chart_line_t b)
    (Eventually.of_forall fun τ ↦ ((hasDerivAt_id τ).const_add t₀))
    (hasDerivAt_const _ _)

lemma inner_radialVel_self :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E))) _ (radialVel (E := E) q θ t₀)
      (radialVel (E := E) q θ t₀) = 1 := by
  have hdom : t₀ ∈ geodesicDomain q θ := hV.dom
  refine (inner_dExp_smul_self hdom).trans ?_
  have h1 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) q) _ _ θ
  rw [hV.unit, one_pow] at h1
  exact h1

lemma inner_radialVel_jacobiVec {b : E} (hθb : @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ b = 0) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E))) _ (radialVel (E := E) q θ t₀)
      (jacobiVec (E := E) q θ b t₀) = 0 := by
  have hdom : t₀ ∈ geodesicDomain q θ := hV.dom
  refine (inner_dExp_radial hdom hV.pos.ne' _).trans ?_
  have h1 := @real_inner_smul_right (TangentSpace 𝓘(ℝ, E) q) _ _ θ b t₀
  rw [hθb, mul_zero] at h1
  exact h1

/-- **The differential of `r` at `x`**: `Dr(x)(Z) = ⟪γ'(t₀), Z⟫` (in the chart at `x`). -/
theorem fderiv_chartFun {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {w : Fin m → E}
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ (w i) = 0)
    (hdet : 0 < (jacobiGram (E := E) q θ w t₀).det) (Z : E) :
    fderiv ℝ (chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)))
        (extChartAt 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E)) (expMap (E := E) q (t₀ • θ : E))) Z =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E))) _
        (radialVel (E := E) q θ t₀) Z := by
  have hsrc : expMap (E := E) q (t₀ • θ : E) ∈ (chartAt E (expMap (E := E) q (t₀ • θ : E))).source :=
    mem_chart_source E _
  have hdom : t₀ ∈ geodesicDomain q θ := hV.dom
  set v : Fin m → TangentSpace 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E)) := fun i ↦
    jacobiVec (E := E) q θ (w i) t₀ with hv
  have hG : jacobiGram (E := E) q θ w t₀ = Matrix.gram ℝ v := by ext i j; rfl
  have hind : LinearIndependent ℝ v := by
    rw [hG] at hdet
    exact Matrix.linearIndependent_of_det_gram_ne_zero hdet.ne'
  have hdimV : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E))) = m + 1 :=
    hdim
  have hv0 := hV.inner_radialVel_self
  have hperp : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E))) _
      (radialVel (E := E) q θ t₀) (v i) = 0 := fun i ↦ hV.inner_radialVel_jacobiVec (hwθ i)
  set DF := fderiv ℝ (chartFun (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)))
    (extChartAt 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E)) (expMap (E := E) q (t₀ • θ : E))) with hDF
  have hl0 : DF (radialVel (E := E) q θ t₀) = 1 := by
    have h := (hV.deriv_line_t 0).1
    rw [fderiv_jacobiMap_t_of_dom hdom hsrc, jacobiMap_zero_eq, tangentCoordChange_self (mem_extChartAt_source _)]
      at h
    exact h
  have hl : ∀ i, DF (jacobiVec (E := E) q θ (w i) t₀) = 0 := fun i ↦ by
    have h := (hV.deriv_line_s (w i) (hwθ i)).1
    rw [fderiv_jacobiMap_s_of_dom hdom hsrc, jacobiMap_zero_eq, tangentCoordChange_self (mem_extChartAt_source _)]
      at h
    exact h
  have key := eq_neg_inner_of_frame (V := TangentSpace 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E))) hdimV hv0 hperp hind
    (fun X ↦ -DF X) (fun X Y ↦ (congrArg Neg.neg (map_add DF X Y)).trans (neg_add _ _))
    (fun c X ↦ (congrArg Neg.neg (map_smul DF c X)).trans (by rw [smul_eq_mul, mul_neg]; exact rfl))
    (by show -DF (radialVel (E := E) q θ t₀) = -1; rw [hl0])
    (fun i ↦ by show -DF (jacobiVec (E := E) q θ (w i) t₀) = 0; rw [hl i, neg_zero]) Z
  exact neg_inj.mp key

/-- `r` is `C²` at `x` with `∇r(x) = γ'(t₀)`. -/
theorem rgrad_eq {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {w : Fin m → E}
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ (w i) = 0)
    (hdet : 0 < (jacobiGram (E := E) q θ w t₀).det) :
    rgrad (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)) =
      radialVel (E := E) q θ t₀ := by
  symm
  refine eq_rgrad_iff.2 fun Z ↦ ?_
  rw [mvfderiv_eq_chart (hV.contMDiffAt_two.mdifferentiableAt two_ne_zero) Z]
  exact (hV.fderiv_chartFun hdim hwθ hdet Z).symm

/-- **`|∇r(x)| = 1`**. -/
theorem norm_rgrad {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {w : Fin m → E}
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ (w i) = 0)
    (hdet : 0 < (jacobiGram (E := E) q θ w t₀).det) :
    ‖rgrad (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E))‖ = 1 := by
  rw [hV.rgrad_eq hdim hwθ hdet]
  have hdom : t₀ ∈ geodesicDomain q θ := hV.dom
  exact (norm_dExp_smul_self hdom).trans hV.unit

/-- **Hessian of `r` on a Jacobi field** (`b ⊥ θ`): `Hess r(J_b, J_b) = ½ (|J_b|²)'(t₀)`. -/
theorem chartHess_jacobi {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {w : Fin m → E}
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ (w i) = 0)
    (hdet : 0 < (jacobiGram (E := E) q θ w t₀).det) (b : E)
    (hθb : @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ b = 0) :
    chartHess (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E))
        (jacobiVec (E := E) q θ b t₀) (jacobiVec (E := E) q θ b t₀) =
      1 / 2 * deriv (jacobiGramEntry (E := E) q θ b b) t₀ := by
  have hsrc : expMap (E := E) q (t₀ • θ : E) ∈ (chartAt E (expMap (E := E) q (t₀ • θ : E))).source :=
    mem_chart_source E _
  have hdom : t₀ ∈ geodesicDomain q θ := hV.dom
  have hS : fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) ((0 : ℝ), (0 : ℝ), t₀)
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = jacobiVec (E := E) q θ b t₀ := by
    rw [fderiv_jacobiMap_s_of_dom hdom hsrc]; exact tangentCoordChange_self (mem_extChartAt_source _)
  have hP : fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) ((0 : ℝ), (0 : ℝ), t₀)
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = radialVel (E := E) q θ t₀ := by
    rw [fderiv_jacobiMap_t_of_dom hdom hsrc]; exact tangentCoordChange_self (mem_extChartAt_source _)
  have hJq : jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E)) ((0 : ℝ), (0 : ℝ), t₀) =
      extChartAt 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E)) (expMap (E := E) q (t₀ • θ : E)) :=
    jacobiMap_zero_eq t₀
  have h2 := (hV.deriv_line_s b hθb).2
  have hgauss := chartMetric_jacCov_add_acc_of_dom (x₀ := expMap (E := E) q (t₀ • θ : E)) hθb hdom hsrc
  have hderiv := (hasDerivAt_jacobiGramEntry_chart_of_dom (x₀ := expMap (E := E) q (t₀ • θ : E))
    (a := b) hdom hsrc).deriv
  rw [hS, hJq] at h2 hgauss hderiv
  rw [hP] at hgauss
  set A := fderiv ℝ (fun q' ↦ fderiv ℝ (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))) q'
    ((1 : ℝ), (0 : ℝ), (0 : ℝ))) ((0 : ℝ), (0 : ℝ), t₀) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) with hA
  set y := extChartAt 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E)) (expMap (E := E) q (t₀ • θ : E))
    with hy
  set Γ := christoffelBilin (expMap (E := E) q (t₀ • θ : E)) y (jacobiVec (E := E) q θ b t₀)
    (jacobiVec (E := E) q θ b t₀) with hΓ
  have hDF : ∀ Z : E, fderiv ℝ (chartFun (E := E) (localRadiusOfDom q V)
      (expMap (E := E) q (t₀ • θ : E))) y Z =
      chartMetric (expMap (E := E) q (t₀ • θ : E)) y (radialVel (E := E) q θ t₀) Z := fun Z ↦ by
    rw [hy, hV.fderiv_chartFun hdim hwθ hdet, inner_eq_chartMetric_self]
  have hlin := map_add (chartMetric (expMap (E := E) q (t₀ • θ : E)) y
    (radialVel (E := E) q θ t₀)) A Γ
  have e1 := hDF A
  have e2 := hDF Γ
  rw [chartHess]
  linarith

/-- **Hessian of `r` in the radial direction**: `Hess r(γ', γ') = 0`. -/
theorem chartHess_radial :
    chartHess (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E))
        (radialVel (E := E) q θ t₀) (radialVel (E := E) q θ t₀) = 0 := by
  have hsrc : expMap (E := E) q (t₀ • θ : E) ∈ (chartAt E (expMap (E := E) q (t₀ • θ : E))).source :=
    mem_chart_source E _
  have hdom : t₀ ∈ geodesicDomain q θ := hV.dom
  have hq := mem_jacobiDom_zero_of_dom (θ := θ) (a := (0 : E)) (p := q) hdom hsrc
  have hfam := isChartGeodesicFamily_jacobiMap (θ := θ) (a := (0 : E)) (b := (0 : E)) (p := q)
    (x₀ := expMap (E := E) q (t₀ • θ : E))
  have hgeo := hfam.geodesic' hq
  have hP : fderiv ℝ (jacobiMap θ 0 0 q (expMap (E := E) q (t₀ • θ : E))) ((0 : ℝ), (0 : ℝ), t₀)
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = radialVel (E := E) q θ t₀ := by
    rw [fderiv_jacobiMap_t_of_dom hdom hsrc]; exact tangentCoordChange_self (mem_extChartAt_source _)
  have hJq : jacobiMap θ 0 0 q (expMap (E := E) q (t₀ • θ : E)) ((0 : ℝ), (0 : ℝ), t₀) =
      extChartAt 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E)) (expMap (E := E) q (t₀ • θ : E)) :=
    jacobiMap_zero_eq t₀
  have h2 := (hV.deriv_line_t 0).2
  rw [hgeo, map_neg, hP, hJq] at h2
  rw [chartHess]
  linarith

/-- **Polarization**: `Hess r(J_i, J_j) = ½ G'_{ij}(t₀)`. -/
theorem chartHess_jacobi_pair {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {w : Fin m → E}
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ (w i) = 0)
    (hdet : 0 < (jacobiGram (E := E) q θ w t₀).det) (i j : Fin m) :
    chartHess (E := E) (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E))
        (jacobiVec (E := E) q θ (w i) t₀) (jacobiVec (E := E) q θ (w j) t₀) =
      1 / 2 * deriv (jacobiGramEntry (E := E) q θ (w i) (w j)) t₀ := by
  have hdom : t₀ ∈ geodesicDomain q θ := hV.dom
  have hθa : @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ (w i + w j) = 0 := by
    rw [inner_eq_chartMetric_self, map_add, ← inner_eq_chartMetric_self,
      ← inner_eq_chartMetric_self, hwθ i, hwθ j, add_zero]
  have hJ : (jacobiVec (E := E) q θ (w i + w j) t₀ : E) =
      jacobiVec (E := E) q θ (w i) t₀ + jacobiVec (E := E) q θ (w j) t₀ := by
    show dExp q (t₀ • θ : E) (t₀ • (w i + w j)) = _
    rw [smul_add]; exact map_add _ _ _
  have hE : jacobiGramEntry (E := E) q θ (w i + w j) (w i + w j) = fun t ↦
      jacobiGramEntry (E := E) q θ (w i) (w i) t + 2 * jacobiGramEntry (E := E) q θ (w i) (w j) t +
        jacobiGramEntry (E := E) q θ (w j) (w j) t := by
    funext t
    have h : (dExp q (t • θ : E) (t • (w i + w j)) :
        TangentSpace 𝓘(ℝ, E) (expMap (E := E) q (t • θ : E))) =
        dExp q (t • θ : E) (t • w i) + dExp q (t • θ : E) (t • w j) := by
      rw [smul_add]; exact map_add _ _ _
    simp only [jacobiGramEntry, jacobiVec]
    rw [h, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (dExp q (t • θ : E) (t • w j)) (dExp q (t • θ : E) (t • w i))]
    ring
  have hd : ∀ a b : E, HasDerivAt (jacobiGramEntry (E := E) q θ a b)
      (deriv (jacobiGramEntry (E := E) q θ a b) t₀) t₀ := fun a b ↦
    (jacobi_local (E := E) hdom a b).1.differentiableAt.hasDerivAt
  have h1 : HasDerivAt (jacobiGramEntry (E := E) q θ (w i + w j) (w i + w j))
      (deriv (jacobiGramEntry (E := E) q θ (w i) (w i)) t₀ +
        2 * deriv (jacobiGramEntry (E := E) q θ (w i) (w j)) t₀ +
        deriv (jacobiGramEntry (E := E) q θ (w j) (w j)) t₀) t₀ := by
    rw [hE]
    exact ((hd _ _).add ((hd _ _).const_mul 2)).add (hd _ _)
  have haa := hV.chartHess_jacobi hdim hwθ hdet (w i + w j) hθa
  rw [hJ, h1.deriv, chartHess_add_add] at haa
  have hii := hV.chartHess_jacobi hdim hwθ hdet (w i) (hwθ i)
  have hjj := hV.chartHess_jacobi hdim hwθ hdet (w j) (hwθ j)
  have hsym := chartHess_symm hV.contMDiffAt_two (jacobiVec (E := E) q θ (w i) t₀)
    (jacobiVec (E := E) q θ (w j) t₀)
  linarith

omit hV [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
lemma jacobiGramEntry_comm (a b : E) :
    jacobiGramEntry (E := E) q θ a b = jacobiGramEntry (E := E) q θ b a := by
  funext t
  exact real_inner_comm _ _

/-- **`Δr(x) = jacobiMeanCurv q θ w t₀`** (`= ½ tr(G⁻¹ G')(t₀)`, the mean curvature of the
geodesic sphere). -/
theorem rlap_eq {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {w : Fin m → E}
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ (w i) = 0)
    (hdet : 0 < (jacobiGram (E := E) q θ w t₀).det) :
    rlap E (localRadiusOfDom q V) (expMap (E := E) q (t₀ • θ : E)) =
      jacobiMeanCurv (E := E) q θ w t₀ := by
  have hr := hV.contMDiffAt_two
  have hG : jacobiGram (E := E) q θ w t₀ = Matrix.gram (E := TangentSpace 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E))) ℝ
      (fun i ↦ jacobiVec (E := E) q θ (w i) t₀) := by
    ext i j; rfl
  have hdimV : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) q (t₀ • θ : E))) = m + 1 :=
    hdim
  rw [rlap_eq_trace_rhess, trace_eq_of_frame hdimV hV.inner_radialVel_self
    (fun i ↦ hV.inner_radialVel_jacobiVec (hwθ i)) (hG ▸ hdet.ne'), inner_rhess_eq_chart hr,
    hV.chartHess_radial, zero_add, ← hG]
  simp only [inner_rhess_eq_chart hr, hV.chartHess_jacobi_pair hdim hwθ hdet, jacobiMeanCurv,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, jacobiGramDeriv, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jacobiGramEntry_comm (w j) (w i)]
  ring

end LocalExpInverseOfDom

end RicciGeometry
