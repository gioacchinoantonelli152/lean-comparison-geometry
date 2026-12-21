module

public import IntermediateCurvature.Geometry.JacobiVariation

/-!
# Jacobi fields of the exponential map along a radial geodesic

Let `M` be a Hausdorff Riemannian manifold modelled on `𝓘(ℝ, E)`, `p : M`, `θ : T_pM ≅ E`, and
`γ(t) = exp_p(t θ)`. For `w ∈ T_pM` the **Jacobi field** of the radial variation is
`J_w(t) = D exp_p(t θ)[t w]` (`jacobiVec`), the velocity is `γ'(t) = D exp_p(t θ)[θ]`
(`radialVel`), and `jacobiGramEntry p θ a b t = g(J_a(t), J_b(t))`.

The covariant derivative of `J_w` at `t₀` (`jacobiCovDeriv`) is computed in the preferred chart at
`γ(t₀)` (whose coordinate frame is the identity at `γ(t₀)`, so the value is a genuine vector of
`T_{γ(t₀)}M`): `D_t J_w(t₀) = (d/dt)|_{t₀} Ĵ_w + Γ(γ', J_w)`.

Main result, **`jacobi_local`**, for `t₀` in the maximal domain of `γ` and `a b ∈ T_pM`, with
`R = curvVec (γ t₀)` (= `riemannCurvature`), `v = γ'(t₀)`, `V_w = D_t J_w(t₀)`:

1. `(g(J_a, J_b))'(t₀) = g(V_a, J_b) + g(J_a, V_b)`;
2. `(g(J_a, J_b))''(t₀) = -g(R(J_a, v)v, J_b) + 2 g(V_a, V_b) - g(J_a, R(J_b, v)v)`
   (the **Jacobi equation** `D_t² J + R(J, γ')γ' = 0`, used inside);
3. `g(V_a, J_b) = g(J_a, V_b)` (symmetry of the second fundamental form of geodesic spheres;
   from the Gauss lemma applied to the two-parameter variation);
4. `g(v, V_a) = g_p(θ, a)`.

The proof uses the three-parameter variation `(s₁, s₂, t) ↦ exp_p(t (θ + s₁ a + s₂ b))` in the
chart at `γ(t₀)` (`jacobiMap`), which is a smooth chart family of geodesics
(`isChartGeodesicFamily_jacobiMap`), and the abstract calculus of `JacobiVariation.lean`.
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

local instance instNACGBilinJE : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinJE : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### The parameter map -/

section Param

variable (θ a b : E)

/-- `jacobiParam θ a b (s₁, s₂, t) = t • (θ + s₁ • a + s₂ • b)`. -/
def jacobiParam (q : ℝ × ℝ × ℝ) : E := q.2.2 • (θ + q.1 • a + q.2.1 • b)

omit [FiniteDimensional ℝ E] in
lemma contDiff_jacobiParam : ContDiff ℝ ∞ (jacobiParam θ a b) :=
  (contDiff_snd.comp contDiff_snd).smul ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
    ((contDiff_fst.comp contDiff_snd).smul contDiff_const))

omit [FiniteDimensional ℝ E] in
@[simp] lemma jacobiParam_time (t : ℝ) : jacobiParam θ a b ((0 : ℝ), (0 : ℝ), t) = t • θ := by
  simp [jacobiParam]

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_affine (X D : E) : HasDerivAt (fun τ : ℝ ↦ X + τ • D) D 0 :=
  (((hasDerivAt_id (0 : ℝ)).smul_const D).const_add X).congr_deriv (one_smul ℝ D)

omit [FiniteDimensional ℝ E] in
lemma jacobiParam_line₁ (q : ℝ × ℝ × ℝ) (τ : ℝ) :
    jacobiParam θ a b (q + τ • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) =
      jacobiParam θ a b q + τ • (q.2.2 • a) := by
  simp only [jacobiParam, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_one, mul_zero, add_zero]
  module

omit [FiniteDimensional ℝ E] in
lemma jacobiParam_line₂ (q : ℝ × ℝ × ℝ) (τ : ℝ) :
    jacobiParam θ a b (q + τ • ((0 : ℝ), (1 : ℝ), (0 : ℝ))) =
      jacobiParam θ a b q + τ • (q.2.2 • b) := by
  simp only [jacobiParam, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_one, mul_zero, add_zero]
  module

omit [FiniteDimensional ℝ E] in
lemma jacobiParam_line₃ (q : ℝ × ℝ × ℝ) (τ : ℝ) :
    jacobiParam θ a b (q + τ • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) =
      jacobiParam θ a b q + τ • (θ + q.1 • a + q.2.1 • b) := by
  simp only [jacobiParam, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_one, mul_zero, add_zero]
  module

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_jacobiParam_line₁ (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ ↦ jacobiParam θ a b (q + τ • ((1 : ℝ), (0 : ℝ), (0 : ℝ))))
      (q.2.2 • a) 0 := by
  have h : (fun τ : ℝ ↦ jacobiParam θ a b (q + τ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) =
      fun τ ↦ jacobiParam θ a b q + τ • (q.2.2 • a) := funext (jacobiParam_line₁ θ a b q)
  rw [h]
  exact hasDerivAt_affine _ _

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_jacobiParam_line₂ (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ ↦ jacobiParam θ a b (q + τ • ((0 : ℝ), (1 : ℝ), (0 : ℝ))))
      (q.2.2 • b) 0 := by
  have h : (fun τ : ℝ ↦ jacobiParam θ a b (q + τ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)))) =
      fun τ ↦ jacobiParam θ a b q + τ • (q.2.2 • b) := funext (jacobiParam_line₂ θ a b q)
  rw [h]
  exact hasDerivAt_affine _ _

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_jacobiParam_line₃ (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ ↦ jacobiParam θ a b (q + τ • ((0 : ℝ), (0 : ℝ), (1 : ℝ))))
      (θ + q.1 • a + q.2.1 • b) 0 := by
  have h : (fun τ : ℝ ↦ jacobiParam θ a b (q + τ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) =
      fun τ ↦ jacobiParam θ a b q + τ • (θ + q.1 • a + q.2.1 • b) :=
    funext (jacobiParam_line₃ θ a b q)
  rw [h]
  exact hasDerivAt_affine _ _

end Param

/-! ### The variation in a chart -/

section Variation

variable [T2Space M] (θ a b : E) (p x₀ : M)

/-- The domain of the three-parameter variation in the chart at `x₀`. -/
def jacobiDom : Set (ℝ × ℝ × ℝ) :=
  {q | (⟨p, jacobiParam θ a b q⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M ∧
    expMap (E := E) p (jacobiParam θ a b q) ∈ (chartAt E x₀).source}

/-- The three-parameter variation `(s₁, s₂, t) ↦ exp_p(t (θ + s₁ a + s₂ b))` in the chart at
`x₀`. -/
def jacobiMap (q : ℝ × ℝ × ℝ) : E :=
  extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p (jacobiParam θ a b q))

variable {θ a b p x₀}

lemma isOpen_jacobiDom : IsOpen (jacobiDom θ a b p x₀) := by
  have hΩo : IsOpen ({u : E | (⟨p, u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M} ∩
      (fun u : E ↦ expMap (E := E) p u) ⁻¹' (chartAt E x₀).source) :=
    (contMDiffOn_expMap_fiber p).continuousOn.isOpen_inter_preimage
      (isOpen_expDomain_fiber p) (chartAt E x₀).open_source
  exact hΩo.preimage (contDiff_jacobiParam θ a b).continuous

lemma contDiffAt_jacobiMap {q : ℝ × ℝ × ℝ} (hq : q ∈ jacobiDom θ a b p x₀) :
    ContDiffAt ℝ ∞ (jacobiMap θ a b p x₀) q := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun v : E ↦ expMap (E := E) p v)
      (jacobiParam θ a b q) := contMDiffAt_expMap_fiber hq.1
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀)
      (expMap (E := E) p (jacobiParam θ a b q)) := contMDiffAt_extChartAt' hq.2
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ (jacobiParam θ a b) q :=
    contMDiffAt_iff_contDiffAt.mpr (contDiff_jacobiParam θ a b).contDiffAt
  exact contMDiffAt_iff_contDiffAt.mp ((h2.comp (jacobiParam θ a b q) h1).comp q h3)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] in
lemma jacobiMap_mem_target {q : ℝ × ℝ × ℝ} (hq : q ∈ jacobiDom θ a b p x₀) :
    jacobiMap θ a b p x₀ q ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
  (extChartAt 𝓘(ℝ, E) x₀).map_source (by rw [extChartAt_source]; exact hq.2)

/-- **Identification of the directional derivatives** of the variation: if `ℓ'` is the derivative
of `τ ↦ jacobiParam (q + τ d)` at `0`, then `∂_d (φ ∘ exp_p ∘ jacobiParam)(q)` is the coordinate
expression of `D exp_p(u)[ℓ']`, `u = jacobiParam q`. -/
theorem fderiv_jacobiMap {q d : ℝ × ℝ × ℝ} (hq : q ∈ jacobiDom θ a b p x₀) {u ℓ' : E}
    (hu : jacobiParam θ a b q = u)
    (hd : HasDerivAt (fun τ : ℝ ↦ jacobiParam θ a b (q + τ • d)) ℓ' 0) :
    fderiv ℝ (jacobiMap θ a b p x₀) q d =
      tangentCoordChange 𝓘(ℝ, E) (expMap (E := E) p u) x₀ (expMap (E := E) p u)
        (dExp p u ℓ') := by
  subst hu
  have h1 := hasDerivAt_along_line (d := d)
    (((contDiffAt_jacobiMap hq).differentiableAt (by simp)).hasFDerivAt)
  have h2 := hasDerivAt_chartCurve_of_hasMFDerivAt'' (x₀ := x₀)
    (γ := fun τ : ℝ ↦ expMap (E := E) p (jacobiParam θ a b (q + τ • d)))
    (z := expMap (E := E) p (jacobiParam θ a b q)) (by simp)
    (hasMFDerivAt_expMap_comp hq.1
      (show jacobiParam θ a b (q + (0 : ℝ) • d) = jacobiParam θ a b q by rw [zero_smul, add_zero])
      hd) hq.2
  exact h1.unique h2

/-- The variation is a smooth chart family of geodesics (time direction `(0, 0, 1)`). -/
theorem isChartGeodesicFamily_jacobiMap :
    IsChartGeodesicFamily (ℝ × ℝ × ℝ) x₀ (jacobiMap θ a b p x₀) (jacobiDom θ a b p x₀)
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) where
  isOpen := isOpen_jacobiDom
  contDiffAt := fun _ hq ↦ contDiffAt_jacobiMap hq
  mem_target := fun _ hq ↦ jacobiMap_mem_target hq
  geodesic := by
    intro q hq
    set F := jacobiMap θ a b p x₀ with hF
    set e : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), (1 : ℝ)) with he
    set v : E := θ + q.1 • a + q.2.1 • b with hv
    set ℓ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (q.1, q.2.1, t) with hℓdef
    have hℓ : ∀ t, HasDerivAt ℓ e t := fun t ↦
      (hasDerivAt_const t q.1).prodMk ((hasDerivAt_const t q.2.1).prodMk (hasDerivAt_id t))
    have hℓq : ℓ q.2.2 = q := rfl
    have ht : q.2.2 ∈ geodesicDomain p v := smul_mem_expDomain_iff.mp hq.1
    have g := isGeodesicOn_expMap_smul p v q.2.2 ht x₀ hq.2
    have hcc : chartCurve E x₀ (fun t : ℝ ↦ expMap (E := E) p (t • v : E)) = fun t ↦ F (ℓ t) :=
      rfl
    have hev : ∀ᶠ t in 𝓝 q.2.2, ℓ t ∈ jacobiDom θ a b p x₀ :=
      (hℓ q.2.2).continuousAt.preimage_mem_nhds (isOpen_jacobiDom.mem_nhds hq)
    have hd : deriv (chartCurve E x₀ (fun t : ℝ ↦ expMap (E := E) p (t • v : E))) =ᶠ[𝓝 q.2.2]
        fun t ↦ fderiv ℝ F (ℓ t) e := by
      filter_upwards [hev] with t ht'
      rw [hcc]
      exact (hasDerivAt_comp_line hℓ
        ((contDiffAt_jacobiMap ht').differentiableAt (by simp)).hasFDerivAt).deriv
    have g2 := g.2
    rw [hd.self_of_nhds] at g2
    have hS : HasFDerivAt (fun q ↦ fderiv ℝ F q e) (fderiv ℝ (fun q ↦ fderiv ℝ F q e) q) q := by
      have h1 : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ F q e) q :=
        ((contDiffAt_jacobiMap hq).fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const
      exact (h1.differentiableAt (by simp)).hasFDerivAt
    have h3 := hasDerivAt_comp_line hℓ (t := q.2.2) hS
    exact h3.unique (g2.congr_of_eventuallyEq hd.symm)

/-- **Gauss lemma for the variation**: `G(∂_t F, ∂_{s₂} F) = g_p(jacobiParam q, b)`. -/
theorem jacobiMap_gauss₂ {q : ℝ × ℝ × ℝ} (hq : q ∈ jacobiDom θ a b p x₀) :
    chartMetric x₀ (jacobiMap θ a b p x₀ q)
        (fderiv ℝ (jacobiMap θ a b p x₀) q ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
        (fderiv ℝ (jacobiMap θ a b p x₀) q ((0 : ℝ), (1 : ℝ), (0 : ℝ))) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (jacobiParam (E := E) θ a b q) b := by
  set u := jacobiParam θ a b q with hu
  have h3 := fderiv_jacobiMap hq hu.symm (d := ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    (hasDerivAt_jacobiParam_line₃ θ a b q)
  have h2 := fderiv_jacobiMap hq hu.symm (d := ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    (hasDerivAt_jacobiParam_line₂ θ a b q)
  rw [h3, h2]
  have hz : expMap (E := E) p u ∈ (chartAt E x₀).source := hq.2
  have hφ : jacobiMap θ a b p x₀ q = extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p u) := rfl
  rw [hφ]
  refine (inner_eq_chartMetric hz _ _).symm.trans ?_
  have hg := inner_dExp_gauss hq.1 b
  have hlin : dExp p u (q.2.2 • b) = q.2.2 • dExp p u b := map_smul _ _ _
  have hlin' : dExp p u u = q.2.2 • dExp p u (θ + q.1 • a + q.2.1 • b) := map_smul _ _ _
  rw [hlin, real_inner_smul_right, ← real_inner_smul_left, ← hlin']
  exact hg

/-- **Gauss lemma for the variation**: `G(∂_t F, ∂_{s₁} F) = g_p(jacobiParam q, a)`. -/
theorem jacobiMap_gauss₁ {q : ℝ × ℝ × ℝ} (hq : q ∈ jacobiDom θ a b p x₀) :
    chartMetric x₀ (jacobiMap θ a b p x₀ q)
        (fderiv ℝ (jacobiMap θ a b p x₀) q ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
        (fderiv ℝ (jacobiMap θ a b p x₀) q ((1 : ℝ), (0 : ℝ), (0 : ℝ))) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (jacobiParam (E := E) θ a b q) a := by
  set u := jacobiParam θ a b q with hu
  have h3 := fderiv_jacobiMap hq hu.symm (d := ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    (hasDerivAt_jacobiParam_line₃ θ a b q)
  have h1 := fderiv_jacobiMap hq hu.symm (d := ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
    (hasDerivAt_jacobiParam_line₁ θ a b q)
  rw [h3, h1]
  have hz : expMap (E := E) p u ∈ (chartAt E x₀).source := hq.2
  have hφ : jacobiMap θ a b p x₀ q = extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p u) := rfl
  rw [hφ]
  refine (inner_eq_chartMetric hz _ _).symm.trans ?_
  have hg := inner_dExp_gauss hq.1 a
  have hlin : dExp p u (q.2.2 • a) = q.2.2 • dExp p u a := map_smul _ _ _
  have hlin' : dExp p u u = q.2.2 • dExp p u (θ + q.1 • a + q.2.1 • b) := map_smul _ _ _
  rw [hlin, real_inner_smul_right, ← real_inner_smul_left, ← hlin']
  exact hg

end Variation

/-! ### Jacobi fields along the radial geodesic -/

section Jacobi

variable [T2Space M]

/-- The Jacobi field `J_w(t) = D exp_p(t θ)[t w] ∈ T_{exp_p(tθ)}M` of the radial variation. -/
abbrev jacobiVec (p : M) (θ w : E) (t : ℝ) : E := dExp p (t • θ) (t • w)

/-- The velocity `γ'(t) = D exp_p(t θ)[θ]` of the radial geodesic `γ(t) = exp_p(t θ)`. -/
abbrev radialVel (p : M) (θ : E) (t : ℝ) : E := dExp p (t • θ) θ

/-- The Gram entry `g(J_a(t), J_b(t))` (inner product of `T_{exp_p(tθ)}M`). -/
def jacobiGramEntry (p : M) (θ a b : E) (t : ℝ) : ℝ :=
  @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))) _ (jacobiVec (E := E) p θ a t)
    (jacobiVec (E := E) p θ b t)

/-- The coordinates of `J_w(t)` in the preferred chart at `γ(t₀)`. -/
def jacobiCoord (p : M) (θ w : E) (t₀ t : ℝ) : E :=
  tangentCoordChange 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E)) (expMap (E := E) p (t₀ • θ : E))
    (expMap (E := E) p (t • θ : E)) (jacobiVec (E := E) p θ w t)

/-- The covariant derivative `D_t J_w(t₀) ∈ T_{γ(t₀)}M`, computed in the preferred chart at
`γ(t₀)` (whose coordinate frame is the identity at `γ(t₀)`). -/
def jacobiCovDeriv (p : M) (θ w : E) (t₀ : ℝ) : E :=
  deriv (jacobiCoord (E := E) p θ w t₀) t₀ +
    christoffelBilin (expMap (E := E) p (t₀ • θ : E))
      (extChartAt 𝓘(ℝ, E) (expMap (E := E) p (t₀ • θ : E)) (expMap (E := E) p (t₀ • θ : E)))
      (radialVel (E := E) p θ t₀) (jacobiVec (E := E) p θ w t₀)

variable {p : M} {θ : E} {t₀ : ℝ}

/-- **Local structure of the Gram matrix of Jacobi fields** at `t₀` (see the module docstring):
first and second derivatives (with the Jacobi equation), symmetry, and orthogonality to `γ'`. -/
theorem jacobi_local (ht₀ : t₀ ∈ geodesicDomain p θ) (a b : E) :
    HasDerivAt (jacobiGramEntry (E := E) p θ a b)
      (@inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t₀ • θ : E))) _
          (jacobiCovDeriv (E := E) p θ a t₀) (jacobiVec (E := E) p θ b t₀) +
        @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t₀ • θ : E))) _
          (jacobiVec (E := E) p θ a t₀) (jacobiCovDeriv (E := E) p θ b t₀)) t₀ ∧
    HasDerivAt (deriv (jacobiGramEntry (E := E) p θ a b))
      (-@inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t₀ • θ : E))) _
          (curvVec (expMap (E := E) p (t₀ • θ : E)) (jacobiVec (E := E) p θ a t₀) (radialVel (E := E) p θ t₀)
            (radialVel (E := E) p θ t₀)) (jacobiVec (E := E) p θ b t₀) +
        2 * @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t₀ • θ : E))) _
          (jacobiCovDeriv (E := E) p θ a t₀) (jacobiCovDeriv (E := E) p θ b t₀) -
        @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t₀ • θ : E))) _ (jacobiVec (E := E) p θ a t₀)
          (curvVec (expMap (E := E) p (t₀ • θ : E)) (jacobiVec (E := E) p θ b t₀) (radialVel (E := E) p θ t₀)
            (radialVel (E := E) p θ t₀))) t₀ ∧
    @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t₀ • θ : E))) _
        (jacobiCovDeriv (E := E) p θ a t₀) (jacobiVec (E := E) p θ b t₀) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t₀ • θ : E))) _
        (jacobiVec (E := E) p θ a t₀) (jacobiCovDeriv (E := E) p θ b t₀) ∧
    @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t₀ • θ : E))) _
        (radialVel (E := E) p θ t₀) (jacobiCovDeriv (E := E) p θ a t₀) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ a := by
  set x₀ := expMap (E := E) p (t₀ • θ : E) with hx₀
  set F := jacobiMap θ a b p x₀ with hF
  set U := jacobiDom θ a b p x₀ with hU
  set e₁ : ℝ × ℝ × ℝ := ((1 : ℝ), (0 : ℝ), (0 : ℝ)) with he₁
  set e₂ : ℝ × ℝ × ℝ := ((0 : ℝ), (1 : ℝ), (0 : ℝ)) with he₂
  set e₃ : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), (1 : ℝ)) with he₃
  have h : IsChartGeodesicFamily (ℝ × ℝ × ℝ) x₀ F U e₃ := isChartGeodesicFamily_jacobiMap
  set ℓ : ℝ → ℝ × ℝ × ℝ := fun t ↦ ((0 : ℝ), (0 : ℝ), t) with hℓdef
  have hℓ : ∀ t, HasDerivAt ℓ e₃ t := fun t ↦
    (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
  set q₀ := ℓ t₀ with hq₀
  have hℓt : ∀ t, jacobiParam θ a b (ℓ t) = t • θ := fun t ↦ jacobiParam_time θ a b t
  have hmemℓ : ∀ t, ℓ t ∈ U ↔ t ∈ geodesicDomain p θ ∧
      expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source := by
    intro t
    have key : ∀ u : E, u = t • θ →
        (((⟨p, u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M ∧
          expMap (E := E) p u ∈ (chartAt E x₀).source) ↔ t ∈ geodesicDomain p θ ∧
          expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source) := by
      rintro u rfl
      exact ⟨fun h ↦ ⟨smul_mem_expDomain_iff.mp h.1, h.2⟩,
        fun h ↦ ⟨smul_mem_expDomain_iff.mpr h.1, h.2⟩⟩
    exact key _ (hℓt t)
  have hq₀U : q₀ ∈ U := (hmemℓ t₀).mpr ⟨ht₀, mem_chart_source E x₀⟩
  have hev : ∀ᶠ t in 𝓝 t₀, ℓ t ∈ U :=
    (hℓ t₀).continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hq₀U)
  -- identification of the coordinate fields along `ℓ`
  have hJ : ∀ t, ℓ t ∈ U → ∀ (w : E) (d : ℝ × ℝ × ℝ),
      HasDerivAt (fun τ : ℝ ↦ jacobiParam θ a b (ℓ t + τ • d)) (t • w) 0 →
      fderiv ℝ F (ℓ t) d = jacobiCoord (E := E) p θ w t₀ t := by
    intro t ht w d hd
    exact fderiv_jacobiMap ht (jacobiParam_time θ a b t) hd
  have hJa : ∀ t, ℓ t ∈ U → fderiv ℝ F (ℓ t) e₁ = jacobiCoord (E := E) p θ a t₀ t := fun t ht ↦
    hJ t ht a e₁ (hasDerivAt_jacobiParam_line₁ θ a b (ℓ t))
  have hJb : ∀ t, ℓ t ∈ U → fderiv ℝ F (ℓ t) e₂ = jacobiCoord (E := E) p θ b t₀ t := fun t ht ↦
    hJ t ht b e₂ (hasDerivAt_jacobiParam_line₂ θ a b (ℓ t))
  have hVel : ∀ t, ℓ t ∈ U → fderiv ℝ F (ℓ t) e₃ =
      tangentCoordChange 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E)) x₀ (expMap (E := E) p (t • θ : E))
        (radialVel (E := E) p θ t) := fun t ht ↦
    fderiv_jacobiMap ht (jacobiParam_time θ a b t) (by
      have h3 := hasDerivAt_jacobiParam_line₃ θ a b (ℓ t)
      have hθ : θ + (ℓ t).1 • a + (ℓ t).2.1 • b = θ := by simp [hℓdef]
      rwa [hθ] at h3)
  -- values at the centre `t₀`
  have hcc : ∀ X : E, tangentCoordChange 𝓘(ℝ, E) x₀ x₀ x₀ X = X := fun X ↦
    tangentCoordChange_self (mem_extChartAt_source x₀)
  have hF0 : F q₀ = extChartAt 𝓘(ℝ, E) x₀ x₀ :=
    congrArg (extChartAt 𝓘(ℝ, E) x₀) (congrArg (expMap (E := E) p) (hℓt t₀))
  have hS₁ : fderiv ℝ F q₀ e₁ = jacobiVec (E := E) p θ a t₀ := (hJa t₀ hq₀U).trans (hcc _)
  have hS₂ : fderiv ℝ F q₀ e₂ = jacobiVec (E := E) p θ b t₀ := (hJb t₀ hq₀U).trans (hcc _)
  have hP : fderiv ℝ F q₀ e₃ = radialVel (E := E) p θ t₀ := (hVel t₀ hq₀U).trans (hcc _)
  -- the covariant derivatives
  have hcov : ∀ (w : E) (d : ℝ × ℝ × ℝ),
      (∀ t, ℓ t ∈ U → fderiv ℝ F (ℓ t) d = jacobiCoord (E := E) p θ w t₀ t) →
      fderiv ℝ F q₀ d = jacobiVec (E := E) p θ w t₀ →
      jacCov x₀ F e₃ d q₀ = jacobiCovDeriv (E := E) p θ w t₀ := by
    intro w d hw hw0
    have h1 := h.hasDerivAt_fderiv_line hℓ hq₀U d
    have hloc : (fun t ↦ fderiv ℝ F (ℓ t) d) =ᶠ[𝓝 t₀] jacobiCoord (E := E) p θ w t₀ := by
      filter_upwards [hev] with t ht
      exact hw t ht
    rw [jacCov, ← (h1.congr_of_eventuallyEq hloc.symm).deriv, hF0, hP, hw0]
    rfl
  have hV₁ := hcov a e₁ hJa hS₁
  have hV₂ := hcov b e₂ hJb hS₂
  -- the Gram entry near `t₀`
  have hgram : ∀ t, ℓ t ∈ U → jacobiGramEntry (E := E) p θ a b t =
      chartMetric x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) e₁) (fderiv ℝ F (ℓ t) e₂) := by
    intro t ht
    have hz : expMap (E := E) p (t • θ : E) ∈ (chartAt E x₀).source := ((hmemℓ t).mp ht).2
    rw [hJa t ht, hJb t ht]
    have hFt : F (ℓ t) = extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p (t • θ : E)) :=
      congrArg (extChartAt 𝓘(ℝ, E) x₀) (congrArg (expMap (E := E) p) (hℓt t))
    rw [hFt]
    exact inner_eq_chartMetric hz _ _
  have hgramEv : jacobiGramEntry (E := E) p θ a b =ᶠ[𝓝 t₀]
      fun t ↦ chartMetric x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) e₁) (fderiv ℝ F (ℓ t) e₂) := by
    filter_upwards [hev] with t ht
    exact hgram t ht
  have hy₀ : F q₀ ∈ (extChartAt 𝓘(ℝ, E) x₀).target := h.mem_target q₀ hq₀U
  have hcm : ∀ X Y : E, chartMetric x₀ (F q₀) X Y =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) x₀) _ X Y := fun X Y ↦ by
    rw [hF0, chartMetric_center]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- first derivative
    have h1 := (h.hasDerivAt_gram hℓ hq₀U e₁ e₂).congr_of_eventuallyEq hgramEv
    convert h1 using 1
    rw [hV₁, hV₂, hS₁, hS₂, hcm, hcm]
  · -- second derivative
    have hderivEv : deriv (jacobiGramEntry (E := E) p θ a b) =ᶠ[𝓝 t₀]
        fun t ↦ chartMetric x₀ (F (ℓ t)) (jacCov x₀ F e₃ e₁ (ℓ t)) (fderiv ℝ F (ℓ t) e₂) +
          chartMetric x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) e₁) (jacCov x₀ F e₃ e₂ (ℓ t)) := by
      filter_upwards [hev.eventually_nhds] with t ht
      have hloc : jacobiGramEntry (E := E) p θ a b =ᶠ[𝓝 t]
          fun t ↦ chartMetric x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) e₁) (fderiv ℝ F (ℓ t) e₂) := by
        filter_upwards [ht] with s hs
        exact hgram s hs
      exact ((h.hasDerivAt_gram hℓ ht.self_of_nhds e₁ e₂).congr_of_eventuallyEq hloc).deriv
    have h2 := (h.hasDerivAt_gramDeriv hℓ hq₀U e₁ e₂).congr_of_eventuallyEq hderivEv
    rw [← hq₀, hV₁, hV₂, hS₁, hS₂, hP] at h2
    have r1 : @inner ℝ (TangentSpace 𝓘(ℝ, E) x₀) _
        (curvVec x₀ (jacobiVec (E := E) p θ a t₀) (radialVel (E := E) p θ t₀)
          (radialVel (E := E) p θ t₀)) (jacobiVec (E := E) p θ b t₀) =
        chartMetric x₀ (F q₀) (chartRiemann x₀ (F q₀) (jacobiVec (E := E) p θ a t₀)
          (radialVel (E := E) p θ t₀) (radialVel (E := E) p θ t₀)) (jacobiVec (E := E) p θ b t₀) := by
      rw [hF0]
      exact inner_curvVec_eq_chartRiemann _ _ _ _
    have r2 : @inner ℝ (TangentSpace 𝓘(ℝ, E) x₀) _ (jacobiVec (E := E) p θ a t₀)
        (curvVec x₀ (jacobiVec (E := E) p θ b t₀) (radialVel (E := E) p θ t₀)
          (radialVel (E := E) p θ t₀)) =
        chartMetric x₀ (F q₀) (jacobiVec (E := E) p θ a t₀) (chartRiemann x₀ (F q₀)
          (jacobiVec (E := E) p θ b t₀) (radialVel (E := E) p θ t₀) (radialVel (E := E) p θ t₀)) := by
      rw [chartMetric_symm, hF0]
      exact (real_inner_comm _ _).trans (inner_curvVec_eq_chartRiemann _ _ _ _)
    have r3 := hcm (jacobiCovDeriv (E := E) p θ a t₀) (jacobiCovDeriv (E := E) p θ b t₀)
    convert h2 using 1
    linarith
  · -- symmetry
    have hq₀2 : q₀.2.2 = t₀ := rfl
    set cp := chartMetric p (extChartAt 𝓘(ℝ, E) p p) with hcp
    have haff : ∀ c k : ℝ, HasDerivAt (fun τ : ℝ ↦ c + τ * k) k 0 := fun c k ↦
      (((hasDerivAt_id (0 : ℝ)).mul_const k).const_add c).congr_deriv (one_mul k)
    have hA₁ : HasDerivAt (fun τ : ℝ ↦ chartMetric x₀ (F (q₀ + τ • e₁)) (fderiv ℝ F (q₀ + τ • e₁) e₃)
        (fderiv ℝ F (q₀ + τ • e₁) e₂)) (t₀ * cp a b) 0 := by
      have hev1 : (fun τ : ℝ ↦ chartMetric x₀ (F (q₀ + τ • e₁)) (fderiv ℝ F (q₀ + τ • e₁) e₃)
          (fderiv ℝ F (q₀ + τ • e₁) e₂)) =ᶠ[𝓝 0] fun τ ↦
            cp (jacobiParam θ a b q₀) b + τ * (t₀ * cp a b) := by
        filter_upwards [eventually_mem_line h.isOpen hq₀U e₁] with τ hτ
        rw [jacobiMap_gauss₂ hτ, inner_eq_chartMetric_self, jacobiParam_line₁, hq₀2]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        rfl
      exact (haff _ _).congr_of_eventuallyEq hev1
    have hA₂ : HasDerivAt (fun τ : ℝ ↦ chartMetric x₀ (F (q₀ + τ • e₂)) (fderiv ℝ F (q₀ + τ • e₂) e₃)
        (fderiv ℝ F (q₀ + τ • e₂) e₁)) (t₀ * cp a b) 0 := by
      have hev2 : (fun τ : ℝ ↦ chartMetric x₀ (F (q₀ + τ • e₂)) (fderiv ℝ F (q₀ + τ • e₂) e₃)
          (fderiv ℝ F (q₀ + τ • e₂) e₁)) =ᶠ[𝓝 0] fun τ ↦
            cp (jacobiParam θ a b q₀) a + τ * (t₀ * cp a b) := by
        filter_upwards [eventually_mem_line h.isOpen hq₀U e₂] with τ hτ
        rw [jacobiMap_gauss₁ hτ, inner_eq_chartMetric_self, jacobiParam_line₂, hq₀2]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        rw [chartMetric_symm p _ b a]
      exact (haff _ _).congr_of_eventuallyEq hev2
    have hs := h.chartMetric_jacCov_symm_of hq₀U e₁ e₂ hA₁ hA₂
    rw [hV₁, hV₂, hS₁, hS₂, hcm, hcm] at hs
    exact hs
  · -- orthogonality to the velocity
    set cp := chartMetric p (extChartAt 𝓘(ℝ, E) p p) with hcp
    have hfun : ∀ t, ℓ t ∈ U → chartMetric x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) e₃)
        (fderiv ℝ F (ℓ t) e₁) = t * cp θ a := by
      intro t ht
      rw [jacobiMap_gauss₁ ht, inner_eq_chartMetric_self, hℓt t, map_smul, smul_apply,
        smul_eq_mul]
    have hev3 : (fun t ↦ chartMetric x₀ (F (ℓ t)) (fderiv ℝ F (ℓ t) e₃) (fderiv ℝ F (ℓ t) e₁))
        =ᶠ[𝓝 t₀] fun t ↦ t * cp θ a := by
      filter_upwards [hev] with t ht
      exact hfun t ht
    have h1 := h.hasDerivAt_gram hℓ hq₀U e₃ e₁
    have h2 := (h1.congr_of_eventuallyEq hev3.symm).unique
      ((hasDerivAt_id t₀).mul_const (cp θ a))
    have hzero : jacCov x₀ F e₃ e₃ q₀ = 0 := by
      rw [jacCov, h.geodesic' hq₀U]
      exact neg_add_cancel _
    rw [hzero, map_zero, zero_apply, zero_add, hV₁, hP, hcm, one_mul] at h2
    exact h2.trans (inner_eq_chartMetric_self p θ a).symm

end Jacobi

end IntermediateCurvature
