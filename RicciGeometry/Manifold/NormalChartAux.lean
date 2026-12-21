module

public import IntermediateCurvature.Analysis.HessianChart
public import IntermediateCurvature.Analysis.BochnerPointwise
public import IntermediateCurvature.Analysis.LaplacianDistance
public import IntermediateCurvature.Geometry.HopfRinowRiemannianComplete
public import IntermediateCurvature.Geometry.ChristoffelLC

/-!
# Normal charts, part A: definitions and the radial calculus

Proposition 3.9 of the lecture notes (pp. 14-16).  Definitions of the normal-chart data attached to a
normal ball `IsNormalBall E p r e` and an orthonormal basis `b` of `(T_pM, g_p)`: the radius `r`, the
coordinates `xⁱ`, the coordinate fields `∂ᵢ` and the radial field `∂_r`; basic formulas on `e`.

Reading: the exponential chart is `x = b.repr ∘ e.symm : U_p = e.target → ℝⁿ`; its inverse is
`x ↦ e (b.repr.symm x)`, so `∂ᵢ|_q = d e_{e⁻¹ q} (bᵢ)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- The radius `r(q) = d(p, q)`. -/
def normalRadius (p q : M) : ℝ := (edist p q).toReal

variable {ι : Type*} [Fintype ι] {p : M}

/-- The normal coordinate `xⁱ(q) = ⟨e⁻¹ q, bᵢ⟩_{g_p}` (the `i`-th coordinate of `b.repr (e.symm q)`). -/
def normalCoord (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p)) (e : OpenPartialHomeomorph E M)
    (i : ι) (q : M) : ℝ :=
  b.repr (e.symm q) i

/-- The coordinate vector field `∂ᵢ` of the normal chart: `∂ᵢ|_q = d e_{e⁻¹ q}(bᵢ)`. -/
def normalPartial (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (e : OpenPartialHomeomorph E M) (i : ι) (q : M) : TangentSpace 𝓘(ℝ, E) q :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm q) (b i) : E)

/-- The radial field `∂_r = (xⁱ / r) ∂ᵢ` of the normal chart. -/
def normalRadial (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (e : OpenPartialHomeomorph E M) (q : M) : TangentSpace 𝓘(ℝ, E) q :=
  ∑ i, (normalCoord b e i q / normalRadius p q) • normalPartial b e i q

variable {r : ℝ} {e : OpenPartialHomeomorph E M}

lemma mfderiv_eq_dExp (h : IsNormalBall E p r e) {u : E} (hu : u ∈ e.source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e u = dExp p u := by
  have hev : (fun v : E ↦ expMap (E := E) p v) =ᶠ[𝓝 u] e :=
    Filter.eventually_of_mem (e.open_source.mem_nhds hu) fun v hv ↦ (h.eq_expMap v hv).symm
  exact hev.mfderiv_eq.symm

lemma normalRadius_apply (h : IsNormalBall E p r e) {u : E} (hu : u ∈ e.source) :
    normalRadius p (e u) = @norm (TangentSpace 𝓘(ℝ, E) p) _ u := by
  have h1 := h.edist_expMap (h.source_eq ▸ hu)
  rw [normalRadius, h.eq_expMap u hu, h1, ENNReal.toReal_ofReal (tnorm_nonneg p u)]

lemma normalRadius_of_mem_target (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) :
    normalRadius p q = @norm (TangentSpace 𝓘(ℝ, E) p) _ (e.symm q) := by
  have := normalRadius_apply h (e.map_target hq)
  rwa [e.right_inv hq] at this

lemma sum_sq_normalCoord (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p)) (q : M) :
    ∑ i, normalCoord b e i q ^ 2 = (@norm (TangentSpace 𝓘(ℝ, E) p) _ (e.symm q)) ^ 2 := by
  have h1 := EuclideanSpace.norm_sq_eq (b.repr (e.symm q))
  have h2 : ‖b.repr (e.symm q)‖ = @norm (TangentSpace 𝓘(ℝ, E) p) _ (e.symm q) :=
    b.repr.norm_map (e.symm q)
  rw [h2] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [normalCoord, sq_abs]

lemma normalPartial_apply (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {u : E} (hu : u ∈ e.source) (i : ι) :
    (normalPartial b e i (e u) : E) = dExp p u (b i) := by
  rw [normalPartial, e.left_inv hu, mfderiv_eq_dExp h hu]
  rfl

lemma normalRadial_apply (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {u : E} (hu : u ∈ e.source) :
    (normalRadial b e (e u) : E) =
      dExp p u (((@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ • u : E)) := by
  have hr := normalRadius_apply h hu
  have hc : ∀ i, normalCoord b e i (e u) = b.repr u i := fun i ↦ by
    simp [normalCoord, e.left_inv hu]
  have e1 : (normalRadial b e (e u) : E) = ∑ i, (b.repr u i / @norm (TangentSpace 𝓘(ℝ, E) p) _ u) •
      dExp p u (b i) := by
    simp only [normalRadial, hc, hr]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [normalPartial_apply b h hu]; rfl
  rw [e1]
  have e2 : ((@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ • u : E) =
      ∑ i, (b.repr u i / @norm (TangentSpace 𝓘(ℝ, E) p) _ u) • b i := by
    simp only [div_eq_inv_mul, mul_smul]
    rw [← Finset.smul_sum]
    exact congrArg _ (b.sum_repr u).symm
  rw [e2]
  exact (Finset.sum_congr rfl fun i _ ↦ (map_smul (dExp p u) _ (b i)).symm).trans
    (map_sum (dExp p u) _ _).symm

lemma pos_of_mem_source (h : IsNormalBall E p r e) {u : E} (hu : u ∈ e.source) : 0 < r :=
  (tnorm_nonneg p u).trans_lt (mem_tangentBall_iff_norm.mp (h.source_eq ▸ hu))

lemma tnorm_congr {x y : M} (hxy : x = y) (X : E) :
    @norm (TangentSpace 𝓘(ℝ, E) x) _ X = @norm (TangentSpace 𝓘(ℝ, E) y) _ X := by
  subst hxy; rfl

lemma ne_zero_of_ne (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    e.symm q ≠ 0 := by
  intro h0
  have h3 : e (e.symm q) = q := e.right_inv hq
  rw [h0, h.apply_zero (pos_of_mem_source h (e.map_target hq))] at h3
  exact hqp h3.symm

/-- **Prop 3.9(1), `|∂_r| = 1`** on `U_p ∖ {p}` (`U_p = e.target`). -/
theorem norm_normalRadial (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    ‖normalRadial b e q‖ = 1 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.source, e u = q := ⟨e.symm q, e.map_target hq, e.right_inv hq⟩
  have hu0 : u ≠ 0 := by
    rintro rfl; exact hqp (h.apply_zero (pos_of_mem_source h hu))
  have hn0 : @norm (TangentSpace 𝓘(ℝ, E) p) _ u ≠ 0 := (tnorm_eq_zero p).not.mpr hu0
  have e1 := normalRadial_apply b h hu
  have e2 := norm_dExp_self (h.mem_expDomain u hu)
  have e4 : (dExp p u ((@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ • u : E) : E) =
      (@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ • (dExp p u u : E) := (dExp p u).map_smul _ u
  have hnn : 0 < @norm (TangentSpace 𝓘(ℝ, E) p) _ u :=
    lt_of_le_of_ne (tnorm_nonneg p u) (Ne.symm hn0)
  have k1 : @norm (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p u)) _
      ((@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ • (dExp p u u : E) : E) =
      |(@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹| *
        @norm (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p u)) _ (dExp p u u : E) :=
    tnorm_smul (E := E) (expMap (E := E) p u) _ _
  have e3 : @norm (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p u)) _
      ((normalRadial b e (e u) : TangentSpace 𝓘(ℝ, E) (e u)) : E) = 1 := by
    refine ((congrArg (fun X : E ↦ @norm (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p u)) _ X)
      (e1.trans e4)).trans k1).trans ?_
    rw [e2, abs_of_pos (inv_pos.mpr hnn), inv_mul_cancel₀ hn0]
  exact (tnorm_congr (E := E) (h.eq_expMap u hu) _).trans e3

/-- **Prop 3.9(1), `∂_r|_{exp_p(tv)} = (exp_p(tv))'(t)`**, for a unit vector `v` and `0 < t < r`
(`r` replaces the cut time `c_p(v)` inside a normal ball): the value of `∂_r` is `D exp_p(tv)[v]`. -/
theorem normalRadial_expMap_smul (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {v : E} (hv : @norm (TangentSpace 𝓘(ℝ, E) p) _ v = 1) {t : ℝ}
    (ht0 : 0 < t) (htr : t < r) :
    (normalRadial b e (expMap (E := E) p (t • v : E)) : E) = (dExp p (t • v) v : E) := by
  have hn : @norm (TangentSpace 𝓘(ℝ, E) p) _ (t • v : E) = t := tnorm_unit_smul p hv ht0.le
  have hu : (t • v : E) ∈ e.source :=
    h.source_eq ▸ mem_tangentBall_iff_norm.mpr (lt_of_eq_of_lt hn htr)
  have e1 := normalRadial_apply b h hu
  have e2 : ((@norm (TangentSpace 𝓘(ℝ, E) p) _ (t • v : E))⁻¹ • (t • v : E) : E) = v := by
    rw [hn, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  rw [e2] at e1
  exact (congrArg (fun q ↦ (normalRadial b e q : E)) (h.eq_expMap _ hu)).symm.trans e1

/-- The radius is smooth on `U_p ∖ {p}`: **Prop 3.9(2), `r ∈ C^∞(U_p ∖ {p})`**. -/
theorem contMDiffOn_normalRadius (h : IsNormalBall E p r e) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (normalRadius p) (e.target \ {p}) := by
  intro q hq'
  obtain ⟨hq, hqp⟩ := hq'
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm q :=
    h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hq)
  have hn : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun w : E ↦ @norm (TangentSpace 𝓘(ℝ, E) p) _ w)
      (e.symm q) := (contDiffAt_tnorm p (ne_zero_of_ne h hq hqp)).contMDiffAt
  refine (hn.comp q hsm).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hq] with z hz
  exact normalRadius_of_mem_target h hz

lemma fderiv_tnorm_apply (p : M) {u : E} (hu : u ≠ 0) (w : E) :
    fderiv ℝ (fun w : E ↦ @norm (TangentSpace 𝓘(ℝ, E) p) _ w) u w =
      (@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ u w := by
  set B := chartMetric p (extChartAt 𝓘(ℝ, E) p p) with hB
  have heq : (fun w : E ↦ @norm (TangentSpace 𝓘(ℝ, E) p) _ w) = fun w ↦ √(B w w) :=
    funext fun w ↦ tnorm_eq_sqrt_chartMetric p w
  have h1 : HasFDerivAt (fun w : E ↦ B w w) ((B u).comp (ContinuousLinearMap.id ℝ E) + B.flip u) u :=
    B.hasFDerivAt.clm_apply (hasFDerivAt_id u)
  have hpos : B u u ≠ 0 := by
    have h2 : B u u = @norm (TangentSpace 𝓘(ℝ, E) p) _ u ^ 2 := by
      rw [hB, ← inner_eq_chartMetric_self]
      exact @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) p) _ _ u
    rw [h2]; exact pow_ne_zero 2 (fun h0 ↦ hu ((tnorm_eq_zero p).mp h0))
  have h3 := h1.sqrt hpos
  rw [heq, h3.fderiv]
  have hs : √(B u u) = @norm (TangentSpace 𝓘(ℝ, E) p) _ u := (tnorm_eq_sqrt_chartMetric p u).symm
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hs]
  have hBu : B u w = @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ u w :=
    (inner_eq_chartMetric_self p u w).symm
  have hBw : B w u = @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ u w := by
    rw [hB, chartMetric_symm p (extChartAt 𝓘(ℝ, E) p p) w u]; exact hBu
  rw [hBu, hBw]
  have hnn : @norm (TangentSpace 𝓘(ℝ, E) p) _ u ≠ 0 := (tnorm_eq_zero p).not.mpr hu
  field_simp
  ring

/-- **Prop 3.9(2), `∂_r = ∇r`** on `U_p ∖ {p}`. -/
theorem rgrad_normalRadius (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    rgrad (E := E) (normalRadius p) q = normalRadial b e q := by
  refine (eq_rgrad_iff.mpr ?_).symm
  have hq' := hq
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.source, e u = q := ⟨e.symm q, e.map_target hq, e.right_inv hq⟩
  intro v
  have hu0 : u ≠ 0 := by
    rintro rfl; exact hqp (h.apply_zero (pos_of_mem_source h hu))
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e u :=
    PartialDiffeomorph.isLocalDiffeomorphAt (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (n := ∞)
      h.toPartialDiffeomorph hu
  obtain ⟨L, hL⟩ := hloc.isInvertible_mfderiv (by simp)
  have hw : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e u (L.symm v) : E) = v := by
    rw [← hL]; exact L.apply_symm_apply v
  set w : E := (L.symm v : E) with hwdef
  have hmd_e : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e u :=
    (h.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hu)).mdifferentiableAt (by simp)
  have hopen : IsOpen (e.target \ {p}) := e.open_target.sdiff isClosed_singleton
  have hmd_r : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (normalRadius p) (e u) :=
    ((contMDiffOn_normalRadius h).contMDiffAt (hopen.mem_nhds ⟨hq', hqp⟩)).mdifferentiableAt
      (by simp)
  have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (normalRadius p ∘ e) u =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (normalRadius p) (e u)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e u) :=
    mfderiv_comp u hmd_r hmd_e
  have hev : (fun z : E ↦ @norm (TangentSpace 𝓘(ℝ, E) p) _ z) =ᶠ[𝓝 u] (normalRadius p ∘ e) :=
    Filter.eventually_of_mem (e.open_source.mem_nhds hu) fun z hz ↦
      (normalRadius_apply h hz).symm
  have hT : HasFDerivAt (fun z : E ↦ @norm (TangentSpace 𝓘(ℝ, E) p) _ z)
      (fderiv ℝ (fun z : E ↦ @norm (TangentSpace 𝓘(ℝ, E) p) _ z) u) u :=
    ((contDiffAt_tnorm p hu0).differentiableAt (by simp)).hasFDerivAt
  have hTm := (hasMFDerivAt_iff_hasFDerivAt.mpr hT).congr_of_eventuallyEq hev.symm
  have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (normalRadius p) (e u))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e u w) =
      fderiv ℝ (fun z : E ↦ @norm (TangentSpace 𝓘(ℝ, E) p) _ z) u w :=
    congrArg (fun A : E →L[ℝ] ℝ ↦ A w) (hcomp.symm.trans hTm.mfderiv)
  rw [fderiv_tnorm_apply p hu0 w] at h1
  have hv : (v : E) = dExp p u w := by
    rw [← hw, mfderiv_eq_dExp h hu]
    rfl
  have e1 := normalRadial_apply b h hu
  have e2 := inner_dExp_gauss (h.mem_expDomain u hu) w
  have e3 : @inner ℝ (TangentSpace 𝓘(ℝ, E) (e u)) _ (normalRadial b e (e u) : E) (v : E) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p u)) _
        ((@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ • (dExp p u u : E) : E) (dExp p u w : E) := by
    have e4' : (dExp p u ((@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ • u : E) : E) =
        (@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ • (dExp p u u : E) := (dExp p u).map_smul _ u
    exact (inner_tangentSpace_eq_of_eq (E := E) (h.eq_expMap u hu) _ _).trans
      (congrArg₂ (fun x y : E ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p u)) _ x y)
        (e1.trans e4') hv)
  have key : (d% (normalRadius p) (e u)) v =
      (@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ u w := by
    have e4 : (d% (normalRadius p) (e u)) v =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (normalRadius p) (e u)) v := rfl
    rw [e4, ← hw]; exact h1
  have e5 : @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p u)) _
      ((@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ • (dExp p u u : E) : E) (dExp p u w : E) =
      (@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ *
        @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p u)) _ (dExp p u u : E) (dExp p u w : E) :=
    @real_inner_smul_left (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p u)) _ _ _ _ _
  rw [key]
  exact e3.trans (e5.trans (congrArg (fun x ↦ (@norm (TangentSpace 𝓘(ℝ, E) p) _ u)⁻¹ * x) e2))

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

lemma mdifferentiableAt_normalRadial (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    MDiffAt (T% (normalRadial b e)) q := by
  have hopen : IsOpen (e.target \ {p}) := e.open_target.sdiff isClosed_singleton
  have hr : CMDiffAt 2 (normalRadius p) q :=
    ((contMDiffOn_normalRadius h).contMDiffAt (hopen.mem_nhds ⟨hq, hqp⟩)).of_le (by simp)
  have hG := mdifferentiableAt_rgrad (E := E) hr
  have hgr : normalRadial b e =ᶠ[𝓝 q] rgrad (E := E) (normalRadius p) := by
    filter_upwards [hopen.mem_nhds ⟨hq, hqp⟩] with z hz
    exact (rgrad_normalRadius b h hz.1 hz.2).symm
  exact hG.congr_of_eventuallyEq (eventuallyEq_totalSpace hgr)

/-- **Prop 3.9(1), `∇_{∂_r} ∂_r = 0`** on `U_p ∖ {p}`, for the Levi-Civita connection. -/
theorem leviCivita_normalRadial_self (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    cov (normalRadial b e) q (normalRadial b e q) = 0 := by
  have hY := mdifferentiableAt_normalRadial b h hq hqp
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.source, e u = q := ⟨e.symm q, e.map_target hq, e.right_inv hq⟩
  have hu0 : u ≠ 0 := by
    rintro rfl; exact hqp (h.apply_zero (pos_of_mem_source h hu))
  set n := @norm (TangentSpace 𝓘(ℝ, E) p) _ u with hn
  have hn0 : 0 < n := lt_of_le_of_ne (tnorm_nonneg p u) (Ne.symm ((tnorm_eq_zero p).not.mpr hu0))
  have hnr : n < r := mem_tangentBall_iff_norm.mp (h.source_eq ▸ hu)
  set v : E := n⁻¹ • u with hvdef
  have hv : @norm (TangentSpace 𝓘(ℝ, E) p) _ v = 1 := by
    rw [hvdef, tnorm_smul, abs_of_pos (inv_pos.mpr hn0), ← hn, inv_mul_cancel₀ hn0.ne']
  have hnv : (n • v : E) = u := by rw [hvdef, smul_inv_smul₀ hn0.ne']
  set γ : ℝ → M := fun s ↦ expMap (E := E) p (s • v : E) with hγ
  have hγq : γ n = e u := by
    rw [hγ]; show expMap (E := E) p (n • v : E) = _
    rw [hnv]; exact (h.eq_expMap u hu).symm
  have hsrc : ∀ s : ℝ, 0 < s → s < r → (s • v : E) ∈ e.source := fun s hs0 hsr ↦
    h.source_eq ▸ mem_tangentBall_iff_norm.mpr (by rw [tnorm_unit_smul p hv hs0.le]; exact hsr)
  have hdom : ∀ s : ℝ, 0 < s → s < r → s ∈ geodesicDomain p v := fun s hs0 hsr ↦
    smul_mem_expDomain_iff.mp (h.mem_expDomain _ (hsrc s hs0 hsr))
  have hint : IsMIntegralCurveAt γ (normalRadial b e) n := by
    filter_upwards [Ioo_mem_nhds hn0 hnr] with s hs
    have h1 := hasMFDerivAt_expMap_smul (hdom s hs.1 hs.2)
    have e' : normalRadial b e (γ s) = dExp p (s • v) v :=
      normalRadial_expMap_smul b h hv hs.1 hs.2
    show HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (normalRadial b e (γ s)))
    rw [e']; exact h1
  have hgeo : IsChartGeodesicAt E (γ n) γ n :=
    isGeodesicOn_expMap_smul p v n (hdom n hn0 hnr) (γ n) (mem_chart_source E (γ n))
  have hY' : MDiffAt (T% (normalRadial b e)) (γ n) := by rw [hγq]; exact hY
  have key : ∀ x : M, x = γ n → cov (normalRadial b e) x (normalRadial b e x) = 0 := by
    rintro x rfl
    exact (isChartGeodesicAt_iff_leviCivita hint hY').mp hgeo
  exact key _ hγq.symm

/-- **Prop 3.9(2), `∇²r(∇r, ·) = 0`** on `U_p ∖ {p}`, in the form `Hess r (∇r) = 0`. -/
theorem rhess_normalRadius_rgrad (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    rhess E (normalRadius p) q (rgrad (E := E) (normalRadius p) q) = 0 := by
  have hopen : IsOpen (e.target \ {p}) := e.open_target.sdiff isClosed_singleton
  have hr : CMDiffAt 2 (normalRadius p) q :=
    ((contMDiffOn_normalRadius h).contMDiffAt (hopen.mem_nhds ⟨hq, hqp⟩)).of_le (by simp)
  have hG := mdifferentiableAt_rgrad (E := E) hr
  have hY := mdifferentiableAt_normalRadial b h hq hqp
  have hgr : rgrad (E := E) (normalRadius p) =ᶠ[𝓝 q] normalRadial b e := by
    filter_upwards [hopen.mem_nhds ⟨hq, hqp⟩] with z hz
    exact rgrad_normalRadius b h hz.1 hz.2
  rw [rhess_apply, cov_congr hG hY hgr, rgrad_normalRadius b h hq hqp]
  exact leviCivita_normalRadial_self b h hq hqp

end RicciGeometry
