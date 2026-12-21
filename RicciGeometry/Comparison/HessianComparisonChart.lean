module

public import IntermediateCurvature.Analysis.LaplacianDistance2

/-!
# The mixed Hessian `Hess r(J, γ′) = 0` of the local radius (supporting Theorem 9.1)

Lecture notes, Theorem 9.1 (Hessian comparison, p. 50). Setting of
`IntermediateCurvature.LocalExpInverse`: `θ ∈ T_qM` unit, `t₀ > 0`, `x = exp_q(t₀ θ)`, `V` a local
inverse of `exp_q` near `x`, `r = ‖V ·‖_q`. The source computes `Hess r(J_b, J_b) = ½ (|J_b|²)′(t₀)`
(`b ⊥ θ`, `J_b(t) = D exp_q(t θ)[t b]`) and `Hess r(γ′, γ′) = 0`. Here:

* `chartHess_jacobiVec_radialVel`: `Hess r(J_b(t₀), γ′(t₀)) = 0` for `b ⊥ θ`.

Proof: along the diagonal line `τ ↦ (τ, 0, t₀ + τ)` of the radial variation
`(s, ·, t) ↦ exp_q(t(θ + s b))`, `r = (t₀ + τ) √(1 + τ² |b|²)`, whose second derivative at `0` is
`t₀ |b|²`, the same as along the `s`-line; comparing the second-order expansions gives
`D²r(J, γ′) = −Dr(∂_s ∂_t F)`, so `Hess r(J, γ′) = −⟨γ′, ∂_s∂_t F + Γ(γ′, J)⟩ = −⟨γ′, D_t J⟩`, and
`⟨γ′, D_t J⟩ = ∂_t ⟨γ′, J⟩ = 0` by the Gauss lemma (`⟨γ′(t), J_b(t)⟩ = t ⟨θ, b⟩ = 0`).
-/

public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

variable {q : M} {θ : E} {t₀ : ℝ} {V : M → E}

/-- `s(τ) = √(1 + τ² β)` has derivative `τ β / s(τ)`. -/
lemma hasDerivAt_sqrt_one_add (β : ℝ) (hβ : 0 ≤ β) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ √(1 + τ * τ * β)) (τ * β / √(1 + τ * τ * β)) τ := by
  have hpos : 0 < 1 + τ * τ * β := by nlinarith [mul_self_nonneg τ]
  have hf : HasDerivAt (fun τ : ℝ ↦ 1 + τ * τ * β) ((1 * τ + τ * 1) * β) τ :=
    (((hasDerivAt_id' τ).mul (hasDerivAt_id' τ)).mul_const β).const_add 1
  convert hf.sqrt hpos.ne' using 1
  have hs : √(1 + τ * τ * β) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  ring

/-- `g(τ) = τ β / √(1 + τ² β)` has derivative `β` at `0`. -/
lemma hasDerivAt_mul_div_sqrt_zero (β : ℝ) (hβ : 0 ≤ β) :
    HasDerivAt (fun τ : ℝ ↦ τ * β / √(1 + τ * τ * β)) β 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const β).div (hasDerivAt_sqrt_one_add β hβ 0)
    (by simp)
  convert h using 1
  simp

/-- Along the diagonal line of the variation: `r = (t₀ + τ) √(1 + τ² |b|²)` near `τ = 0`. -/
theorem chart_line_diag (hV : LocalExpInverse q θ t₀ V) (b : E)
    (hθb : @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ b = 0) :
    (fun τ : ℝ ↦ chartFun (E := E) (localRadius q V) (expMap (E := E) q (t₀ • θ : E))
      (jacobiMap θ b 0 q (expMap (E := E) q (t₀ • θ : E))
        (((0 : ℝ), (0 : ℝ), t₀) + τ • ((1 : ℝ), (0 : ℝ), (1 : ℝ))))) =ᶠ[𝓝 0]
      fun τ ↦ (t₀ + τ) * √(1 + τ * τ * @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ b b) := by
  have hu : Continuous fun τ : ℝ ↦ ((t₀ + τ) • (θ + τ • b) : E) :=
    (continuous_const.add continuous_id).smul
      (continuous_const.add (continuous_id.smul continuous_const))
  have hpar : ∀ τ : ℝ, jacobiParam θ b 0 (((0 : ℝ), (0 : ℝ), t₀) + τ • ((1 : ℝ), (0 : ℝ), (1 : ℝ)))
      = ((t₀ + τ) • (θ + τ • b) : E) := fun τ ↦ by simp [jacobiParam]
  have hpos : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < t₀ + τ := by
    have : ContinuousAt (fun τ : ℝ ↦ t₀ + τ) 0 := (continuous_const.add continuous_id).continuousAt
    exact this.eventually (Ioi_mem_nhds (by simpa using hV.pos))
  filter_upwards [hV.eventually_chartFun_line b hu (by simp) hpar, hpos] with τ hτ hτ'
  rw [hτ, tnorm_smul, abs_of_pos hτ', tnorm_eq_sqrt_chartMetric]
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

/-- **The mixed Hessian of the local radius vanishes**: `Hess r(J_b(t₀), γ′(t₀)) = 0` for
`b ⊥ θ`. -/
theorem chartHess_jacobiVec_radialVel (hV : LocalExpInverse q θ t₀ V) {m : ℕ}
    (hdim : Module.finrank ℝ E = m + 1) {w : Fin m → E}
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ (w i) = 0)
    (hdet : 0 < (jacobiGram (E := E) q θ w t₀).det) (b : E)
    (hθb : @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ θ b = 0) :
    chartHess (E := E) (localRadius q V) (expMap (E := E) q (t₀ • θ : E))
        (jacobiVec (E := E) q θ b t₀) (radialVel (E := E) q θ t₀) = 0 := by
  set x := expMap (E := E) q (t₀ • θ : E) with hx
  set F := jacobiMap θ b 0 q x with hF
  set f := chartFun (E := E) (localRadius q V) x with hf
  set y := extChartAt 𝓘(ℝ, E) x x with hy
  set q₀ : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), t₀) with hq₀
  set e₁ : ℝ × ℝ × ℝ := ((1 : ℝ), (0 : ℝ), (0 : ℝ)) with he₁
  set e₃ : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), (1 : ℝ)) with he₃
  set S := jacobiVec (E := E) q θ b t₀ with hS
  set P := radialVel (E := E) q θ t₀ with hP
  set β := @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ b b with hβ
  have hsrc : x ∈ (chartAt E x).source := mem_chart_source E x
  have hfam : IsChartGeodesicFamily (ℝ × ℝ × ℝ) x F (jacobiDom θ b 0 q x) e₃ :=
    isChartGeodesicFamily_jacobiMap
  have hq : q₀ ∈ jacobiDom θ b 0 q x := mem_jacobiDom_zero hsrc
  have hFq : F q₀ = y := jacobiMap_zero t₀
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have hFS : fderiv ℝ F q₀ e₁ = S := by
    have h := fderiv_jacobiMap_s (θ := θ) (a := b) (p := q) (x₀ := x) hsrc
    exact h.trans (tangentCoordChange_self (mem_extChartAt_source _))
  have hFP : fderiv ℝ F q₀ e₃ = P := by
    have h := fderiv_jacobiMap_t (θ := θ) (a := b) (p := q) (x₀ := x) hsrc
    exact h.trans (tangentCoordChange_self (mem_extChartAt_source _))
  -- `Df(Z) = ⟨γ′, Z⟩`
  have hDF : ∀ Z : E, fderiv ℝ f y Z = chartMetric x y P Z := fun Z ↦ by
    have h := hV.fderiv_chartFun hdim hwθ hdet Z
    exact h.trans (inner_eq_chartMetric_self _ _ _)
  -- the three second-order expansions
  have hsl : fderiv ℝ (fderiv ℝ f) (F q₀) (fderiv ℝ F q₀ e₁) (fderiv ℝ F q₀ e₁) +
      fderiv ℝ f (F q₀) (fderiv ℝ (fun q' ↦ fderiv ℝ F q' e₁) q₀ e₁) = t₀ * β :=
    (hV.deriv_line_s b hθb).2
  have htl : fderiv ℝ (fderiv ℝ f) (F q₀) (fderiv ℝ F q₀ e₃) (fderiv ℝ F q₀ e₃) +
      fderiv ℝ f (F q₀) (fderiv ℝ (fun q' ↦ fderiv ℝ F q' e₃) q₀ e₃) = 0 :=
    (hV.deriv_line_t b).2
  rw [hFS, hFq] at hsl
  rw [hFP, hFq] at htl
  have hβ0 : 0 ≤ β := @real_inner_self_nonneg (TangentSpace 𝓘(ℝ, E) q) _ _ b
  have hk : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ ↦ (t₀ + τ) * √(1 + τ * τ * β))
      (1 * √(1 + τ * τ * β) + (t₀ + τ) * (τ * β / √(1 + τ * τ * β))) τ := fun τ ↦
    ((hasDerivAt_id' τ).const_add t₀).mul (hasDerivAt_sqrt_one_add β hβ0 τ)
  have hK : HasDerivAt (fun τ : ℝ ↦ 1 * √(1 + τ * τ * β) + (t₀ + τ) * (τ * β / √(1 + τ * τ * β)))
      (t₀ * β) 0 := by
    have h := ((hasDerivAt_sqrt_one_add β hβ0 0).const_mul 1).add
      (((hasDerivAt_id' (0 : ℝ)).const_add t₀).mul (hasDerivAt_mul_div_sqrt_zero β hβ0))
    convert h using 1
    simp
  have hdl : fderiv ℝ (fderiv ℝ f) (F q₀) (fderiv ℝ F q₀ ((1 : ℝ), (0 : ℝ), (1 : ℝ)))
        (fderiv ℝ F q₀ ((1 : ℝ), (0 : ℝ), (1 : ℝ))) +
      fderiv ℝ f (F q₀) (fderiv ℝ (fun q' ↦ fderiv ℝ F q' ((1 : ℝ), (0 : ℝ), (1 : ℝ))) q₀
        ((1 : ℝ), (0 : ℝ), (1 : ℝ))) = t₀ * β :=
    (second_deriv_along_line (hV.contDiffAt_chartFun_jacobiMap b)
      (LocalExpInverse.contDiffAt_jacobiMap_zero (q := q) (θ := θ) (t₀ := t₀) b) (chart_line_diag hV b hθb)
      (Eventually.of_forall hk) hK).2
  -- linearity in the direction `d = e₁ + e₃`
  have hd : ((1 : ℝ), (0 : ℝ), (1 : ℝ)) = e₁ + e₃ := by simp [he₁, he₃]
  have hlin : (fun q' ↦ fderiv ℝ F q' (e₁ + e₃)) =
      fun q' ↦ fderiv ℝ F q' e₁ + fderiv ℝ F q' e₃ := funext fun q' ↦ map_add _ _ _
  have hD1 := (hfam.hasFDerivAt_fderiv hq e₁).differentiableAt
  have hD3 := (hfam.hasFDerivAt_fderiv hq e₃).differentiableAt
  rw [hd, hlin, fderiv_fun_add hD1 hD3] at hdl
  simp only [map_add, add_apply] at hdl
  rw [hFS, hFP, hFq, ← hfam.fderiv_comm hq e₃ e₁] at hdl
  -- symmetry of `D²f`
  have hsymm : fderiv ℝ (fderiv ℝ f) y S P = fderiv ℝ (fderiv ℝ f) y P S := by
    have h := (hV.contDiffAt_chartFun_jacobiMap b).isSymmSndFDerivAt (by simp) S P
    rwa [jacobiMap_zero] at h
  -- the Gauss lemma along the time line: `⟨γ′, ∂_t ∂_s F + Γ(γ′, J)⟩ = 0`
  have hvel := hfam.hasDerivAt_vel_line hq e₃ e₁
  have hzero : (fun τ : ℝ ↦ chartMetric x (F (q₀ + τ • e₃)) (fderiv ℝ F (q₀ + τ • e₃) e₃)
      (fderiv ℝ F (q₀ + τ • e₃) e₁)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [eventually_mem_line hfam.isOpen hq e₃] with τ hτ
    refine (jacobiMap_gauss₁ hτ).trans ?_
    have hp : jacobiParam (E := E) θ b 0 (q₀ + τ • e₃) = ((t₀ + τ) • θ : E) := by
      simp [jacobiParam, hq₀, he₃]
    rw [hp, inner_eq_chartMetric_self, map_smul, smul_apply, smul_eq_mul,
      ← inner_eq_chartMetric_self, hθb, mul_zero]
  have hvel0 := hvel.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  have hjc : jacCov x F e₃ e₃ q₀ = 0 := by
    rw [jacCov, hfam.geodesic' hq]
    exact neg_add_cancel _
  rw [hjc] at hvel0
  simp only [map_zero, zero_apply, zero_add, map_add] at hvel0
  rw [hFq, hFS, hFP, christoffelBilin_comm hy' P S] at hvel0
  -- assemble
  have e1 := hDF (fderiv ℝ (fun q' ↦ fderiv ℝ F q' e₁) q₀ e₃)
  have e2 := hDF (christoffelBilin x y S P)
  show fderiv ℝ (fderiv ℝ f) y S P - fderiv ℝ f y (christoffelBilin x y S P) = 0
  linarith

end RicciGeometry
