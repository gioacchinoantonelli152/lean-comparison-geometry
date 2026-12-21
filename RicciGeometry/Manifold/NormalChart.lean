module

public import RicciGeometry.Manifold.NormalChartAux
public import RicciGeometry.Manifold.NormalChartAux2
public import RicciGeometry.Manifold.NormalChartAux3

/-!
# Exponential normal charts: Proposition 3.9 (lecture notes, pp. 14-16)

Setting. `M` is a Riemannian manifold modelled on `E` (`TangentSpace 𝓘(ℝ, E) p = E`, the
metric `g_p` being the norm of the bundle), `p : M`, and `e : OpenPartialHomeomorph E M` is a normal
ball at `p` (`IsNormalBall E p r e`: `e = exp_p` on the Riemannian ball `B_r(0) ⊆ T_pM`, smooth with
smooth inverse), `b` an orthonormal basis of `(T_pM, g_p)`. The exponential normal chart of
Definition 3.8 is `x = b.repr ∘ e.symm : U_p = e.target → ℝⁿ`, its inverse `Φ x = e (b.repr.symm x)`;
`xⁱ = normalCoord b e i`, `r = normalRadius p`, `∂ᵢ = normalPartial b e i`, `∂_r = normalRadial b e`
and `g_ij = normalMetricCoeff b e i j`. Inside a normal ball the cut time `c_p(v)` of the notes is
replaced by the radius `r` (reading R-NB: all statements are on the normal ball `U_p = e.target`).

Items of Proposition 3.9 and their Lean names:
* (1) `∂_r = γ'`: `normalRadial_expMap_smul`, `hasMFDerivAt_expMap_smul_normalRadial`;
  `|∂_r| = 1`: `norm_normalRadial`; `∇_{∂_r}∂_r = 0`: `leviCivita_normalRadial_self`;
* (2) `r² = Σ (xⁱ)²`: `normalRadius_sq_eq_sum_sq`; `r ∈ C^∞(U_p ∖ {p})`: `contMDiffOn_normalRadius`;
  `∂_r = ∇r`: `rgrad_normalRadius`; `|∇r| = 1`: `norm_rgrad_normalRadius`;
  `∇²r(∇r, ·) = 0`: `rhess_normalRadius_rgrad`, `hessian_normalRadius_rgrad`;
* (3) `∂ᵢ|_p = eᵢ`: `normalPartial_self`; `Γ(p) = 0`, `∂g(p) = 0`, `g_ij = δ_ij + o(r)`,
  `∇²f|_p(∂ᵢ, ∂ⱼ) = ∂_ij f(p)`, `Δf(p) = Σ ∂_ii f(p)`: see below.
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle Manifold Set Filter Function Metric IntermediateCurvature Asymptotics
open scoped Manifold ContDiff Topology ENNReal

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} {r : ℝ} {e : OpenPartialHomeomorph E M}

/-- The metric coefficients `g_ij(q) = ⟨∂ᵢ|_q, ∂ⱼ|_q⟩` of the normal chart. -/
def normalMetricCoeff (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (e : OpenPartialHomeomorph E M) (i j : ι) (q : M) : ℝ :=
  inner ℝ (normalPartial b e i q) (normalPartial b e j q)

lemma pos_radius (h : IsNormalBall E p r e) : 0 < r :=
  pos_of_mem_source h (e.map_target h.mem_target)

/-- **Prop 3.9(3), `∂ᵢ|_p = eᵢ`.** -/
theorem normalPartial_self (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i : ι) : normalPartial b e i p = b i := by
  have hr := pos_radius h
  have hu0 := h.zero_mem_source hr
  have key : ∀ u : E, u = 0 → (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e u (b i) : E) = b i := by
    rintro u rfl
    rw [mfderiv_eq_dExp h hu0]
    exact congrFun (congrArg DFunLike.coe (mfderiv_expMap_zero (E := E) p)) _
  exact key _ (h.symm_apply_self hr)

/-- At the centre, `g_ij(p) = δ_ij`. -/
theorem normalMetricCoeff_self (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i j : ι) :
    normalMetricCoeff b e i j p = if i = j then 1 else 0 := by
  unfold normalMetricCoeff
  rw [normalPartial_self b h i, normalPartial_self b h j]
  exact b.inner_eq_ite i j

lemma normalMetricCoeff_apply (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {u : E} (hu : u ∈ e.source) (hz : e u ∈ (chartAt E p).source)
    (i j : ι) :
    normalMetricCoeff b e i j (e u) =
      chartMetric p (expChart (E := E) p u) (fderiv ℝ (expChart (E := E) p) u (b i))
        (fderiv ℝ (expChart (E := E) p) u (b j)) := by
  have hy := h.mem_expDomain u hu
  have hz' : e u = expMap (E := E) p u := h.eq_expMap u hu
  refine Eq.trans ?_ (inner_dExp_eq_chart hy hz' hz (b i) (b j))
  exact congrArg₂ (fun x y : E ↦ @inner ℝ (TangentSpace 𝓘(ℝ, E) (e u)) _ x y)
    (normalPartial_apply b h hu i) (normalPartial_apply b h hu j)

/-- `y ↦ g_ij(exp_p y)` has vanishing derivative at `0` (in the coordinates `T_pM = E`). -/
theorem hasFDerivAt_normalMetricCoeff_comp (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i j : ι) :
    HasFDerivAt (fun y : E ↦ normalMetricCoeff b e i j (e y)) (0 : E →L[ℝ] ℝ) 0 := by
  have hr := pos_radius h
  have h0 : (0 : E) ∈ e.source := h.zero_mem_source hr
  have hmem : e.source ∩ e ⁻¹' (chartAt E p).source ∈ 𝓝 (0 : E) := by
    refine inter_mem (e.open_source.mem_nhds h0) ?_
    refine (e.continuousAt h0).preimage_mem_nhds ?_
    exact (chartAt E p).open_source.mem_nhds
      (Set.mem_of_eq_of_mem (h.apply_zero hr) (mem_chart_source E p))
  have hev : ∀ᶠ y in 𝓝 (0 : E), y ∈ e.source ∧ e y ∈ (chartAt E p).source :=
    Filter.mem_of_superset hmem fun y hy ↦ hy
  exact (hasFDerivAt_chartMetric_expChart_zero (E := E) p (b i) (b j)).congr_of_eventuallyEq
    (hev.mono fun y hy ↦ normalMetricCoeff_apply b h hy.1 hy.2 i j)

/-- **Prop 3.9(3), `g_ij(q) = δ_ij + o(r(q))` as `q → p`.** -/
theorem normalMetricCoeff_isLittleO (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i j : ι) :
    (fun q ↦ normalMetricCoeff b e i j q - if i = j then 1 else 0) =o[𝓝 p] normalRadius p := by
  have hr := pos_radius h
  have hH := (hasFDerivAt_normalMetricCoeff_comp b h i j).isLittleO
  simp only [sub_zero, zero_apply] at hH
  have h00 : normalMetricCoeff b e i j (e 0) = if i = j then 1 else 0 := by
    rw [h.apply_zero hr]; exact normalMetricCoeff_self b h i j
  obtain ⟨K, hK, hKb⟩ := exists_norm_le_norm_tangentSpace (E := E) p
  have hbig : (fun y : E ↦ y) =O[𝓝 0] (fun y : E ↦ @norm (TangentSpace 𝓘(ℝ, E) p) _ y) :=
    IsBigO.of_bound K (Eventually.of_forall fun y ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (tnorm_nonneg p y)] using hKb y)
  have h1 : (fun y : E ↦ normalMetricCoeff b e i j (e y) - if i = j then 1 else 0) =o[𝓝 0]
      (fun y : E ↦ @norm (TangentSpace 𝓘(ℝ, E) p) _ y) := by
    refine (hH.congr_left fun y ↦ ?_).trans_isBigO hbig
    rw [h00]
  have hsymm : Tendsto e.symm (𝓝 p) (𝓝 0) := by
    have := (e.continuousAt_symm h.mem_target).tendsto
    rwa [h.symm_apply_self hr] at this
  have h2 := h1.comp_tendsto hsymm
  refine h2.congr' ?_ ?_
  · filter_upwards [e.open_target.mem_nhds h.mem_target] with q hq
    simp only [Function.comp_apply, e.right_inv hq]
  · filter_upwards [e.open_target.mem_nhds h.mem_target] with q hq
    exact (normalRadius_of_mem_target h hq).symm

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-! ### Item (1) and (2): radial identities -/

/-- **Prop 3.9(2), `r² = Σ (xⁱ)²`** on `U_p`. -/
theorem normalRadius_sq_eq_sum_sq (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) :
    normalRadius p q ^ 2 = ∑ i, normalCoord b e i q ^ 2 := by
  rw [sum_sq_normalCoord, normalRadius_of_mem_target h hq]

/-- **Prop 3.9(2), `r = (Σ (xⁱ)²)^{1/2}`** on `U_p`. -/
theorem normalRadius_eq_sqrt (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) :
    normalRadius p q = Real.sqrt (∑ i, normalCoord b e i q ^ 2) := by
  rw [← normalRadius_sq_eq_sum_sq b h hq]
  exact (Real.sqrt_sq (ENNReal.toReal_nonneg (a := edist p q))).symm

/-- **Prop 3.9(1), `∂_r|_{exp_p(tv)} = (exp_p(tv))'(t)`**: for a unit vector `v` and `0 < t < r`
the curve `s ↦ exp_p(sv)` has, at time `t`, velocity `∂_r|_{exp_p(tv)}`. -/
theorem hasMFDerivAt_expMap_smul_normalRadial (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {v : E} (hv : @norm (TangentSpace 𝓘(ℝ, E) p) _ v = 1) {t : ℝ}
    (ht0 : 0 < t) (htr : t < r) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ ↦ expMap (E := E) p (s • v : E)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalRadial b e (expMap (E := E) p (t • v : E)))) := by
  have hu : (t • v : E) ∈ e.source :=
    h.source_eq ▸ mem_tangentBall_iff_norm.mpr
      (by rw [tnorm_unit_smul p hv ht0.le]; exact htr)
  have hdom : t ∈ geodesicDomain p v := smul_mem_expDomain_iff.mp (h.mem_expDomain _ hu)
  have e' : normalRadial b e (expMap (E := E) p (t • v : E)) = dExp p (t • v) v :=
    normalRadial_expMap_smul b h hv ht0 htr
  rw [e']
  exact hasMFDerivAt_expMap_smul hdom

/-- **Prop 3.9(2), `|∇r| = 1`** on `U_p ∖ {p}`. -/
theorem norm_rgrad_normalRadius (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p) :
    ‖rgrad (E := E) (normalRadius p) q‖ = 1 := by
  rw [rgrad_normalRadius b h hq hqp]
  exact norm_normalRadial b h hq hqp

/-- **Prop 3.9(2), `∇²r(∇r, ·) = 0` and `∇²r(·, ∇r) = 0`** on `U_p ∖ {p}`, with
`∇²r(X, Y) = ⟨∇_X ∇r, Y⟩`. -/
theorem hessian_normalRadius_rgrad (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {q : M} (hq : q ∈ e.target) (hqp : q ≠ p)
    (X : TangentSpace 𝓘(ℝ, E) q) :
    inner ℝ (rhess E (normalRadius p) q (rgrad (E := E) (normalRadius p) q)) X = 0 ∧
      inner ℝ (rhess E (normalRadius p) q X) (rgrad (E := E) (normalRadius p) q) = 0 := by
  have hopen : IsOpen (e.target \ {p}) := e.open_target.sdiff isClosed_singleton
  have hr : CMDiffAt 2 (normalRadius p) q :=
    ((contMDiffOn_normalRadius h).contMDiffAt (hopen.mem_nhds ⟨hq, hqp⟩)).of_le (by simp)
  have h0 := rhess_normalRadius_rgrad b h hq hqp
  have e1 := inner_rhess_eq_chart hr X (rgrad (E := E) (normalRadius p) q)
  have e2 := inner_rhess_eq_chart hr (rgrad (E := E) (normalRadius p) q) X
  have e3 := chartHess_symm hr X (rgrad (E := E) (normalRadius p) q)
  rw [h0, inner_zero_left] at e2
  exact ⟨by rw [h0, inner_zero_left], by rw [e1, e3, ← e2]⟩

/-! ### Item (3): the centre of the chart -/

lemma tangentCoordChange_normalPartial (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {z : M} (hz : z ∈ e.target) (hzs : z ∈ (chartAt E p).source)
    (j : ι) :
    tangentCoordChange 𝓘(ℝ, E) z p z (normalPartial b e j z : E) =
      fderiv ℝ (expChart (E := E) p) (e.symm z) (b j) := by
  have hu : e.symm z ∈ e.source := e.map_target hz
  have hz' : z = expMap (E := E) p (e.symm z) := (e.right_inv hz).symm.trans (h.eq_expMap _ hu)
  have e1 : (normalPartial b e j z : E) = dExp p (e.symm z) (b j) := by
    show (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm z) (b j) : E) = _
    rw [mfderiv_eq_dExp h hu]; rfl
  rw [e1]
  exact tangentCoordChange_dExp (h.mem_expDomain _ hu) hz' hzs (b j)

/-- The coordinate fields `∂ⱼ` are differentiable (as sections of `TM`) at the centre `p`. -/
theorem mdifferentiableAt_normalPartial_self (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (j : ι) : MDiffAt (T% (normalPartial b e j)) p := by
  have hr := pos_radius h
  have hτ0 : ContDiffAt ℝ ∞ (expChart (E := E) p) 0 := contDiffAt_expChart_zero p
  have hτ2 : ContDiffAt ℝ 2 (expChart (E := E) p) 0 := hτ0.of_le (by simp)
  have hD : ContDiffAt ℝ 1 (fun u : E ↦ fderiv ℝ (expChart (E := E) p) u (b j)) 0 :=
    (hτ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm p :=
    (h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds h.mem_target)).of_le (by simp)
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
      (fun z ↦ fderiv ℝ (expChart (E := E) p) (e.symm z) (b j)) p :=
    ContMDiffAt.comp_of_eq (g := fun u : E ↦ fderiv ℝ (expChart (E := E) p) u (b j))
      hD.contMDiffAt hs (h.symm_apply_self hr)
  have hmemT : e.target ∩ (chartAt E p).source ∈ 𝓝 p :=
    inter_mem (e.open_target.mem_nhds h.mem_target)
      ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (fun z ↦
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
        (⟨z, normalPartial b e j z⟩ : TangentBundle 𝓘(ℝ, E) M)).2) p := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hmemT] with z hz
    rw [TangentBundle.trivializationAt_apply]
    exact tangentCoordChange_normalPartial b h hz.1 hz.2 j
  have h3 := (Bundle.contMDiffAt_section_iff (IB := 𝓘(ℝ, E)) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (s := normalPartial b e j) (n := 1) p).mpr h2
  exact h3.mdifferentiableAt one_ne_zero

/-- **Prop 3.9(3), `Γ(p) = 0`**: `∇_{∂ᵢ}∂ⱼ|_p = 0` for the Levi-Civita connection. -/
theorem leviCivita_normalPartial_self (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i j : ι) :
    cov (normalPartial b e j) p (b i) = 0 := by
  have hr := pos_radius h
  set a := extChartAt 𝓘(ℝ, E) p p with ha
  have hy : a ∈ (extChartAt 𝓘(ℝ, E) p).target := mem_extChartAt_target p
  have hY := mdifferentiableAt_normalPartial_self b h j
  have hX : MDiffAt (T% (extend E (b i))) p :=
    (contMDiffAt_extend_two p (b i)).mdifferentiableAt two_ne_zero
  have key := leviCivitaConnection_eq_coord hX hY
  have hXp : extend E (b i) p = b i := extend_apply_self _ _
  have hYp : normalPartial b e j p = b j := normalPartial_self b h j
  rw [hXp, hYp] at key
  have hsa : (extChartAt 𝓘(ℝ, E) p).symm a = p := (extChartAt 𝓘(ℝ, E) p).left_inv
    (mem_extChartAt_source p)
  set σ : E → E := fun y ↦ e.symm ((extChartAt 𝓘(ℝ, E) p).symm y) with hσ
  have hσa : σ a = 0 := by
    show e.symm ((extChartAt 𝓘(ℝ, E) p).symm a) = 0
    rw [hsa]; exact h.symm_apply_self hr
  have hσc : ContDiffAt ℝ ∞ σ a := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p).symm a :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hy)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm ((extChartAt 𝓘(ℝ, E) p).symm a) := by
      rw [hsa]; exact h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds h.mem_target)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp a h1)
  have hmemS : (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' e.target ∈ 𝓝 a := by
    refine inter_mem ((isOpen_extChartAt_target p).mem_nhds hy) ?_
    have hc : ContinuousAt (extChartAt 𝓘(ℝ, E) p).symm a :=
      continuousAt_extChartAt_symm'' hy
    refine hc.preimage_mem_nhds ?_
    rw [hsa]; exact e.open_target.mem_nhds h.mem_target
  have hcv : coordVF p (normalPartial b e j) =ᶠ[𝓝 a]
      fun y ↦ fderiv ℝ (expChart (E := E) p) (σ y) (b j) := by
    filter_upwards [hmemS] with y hy'
    have hz := symm_mem_chart_source hy'.1
    have hφ : extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm y) = y :=
      (extChartAt 𝓘(ℝ, E) p).right_inv hy'.1
    exact (congrArg (coordVF p (normalPartial b e j)) hφ.symm).trans
      ((coordVF_eq_tangentCoordChange (normalPartial b e j) hz).trans
        (tangentCoordChange_normalPartial b h hy'.2 hz j))
  have hτσ : (fun y ↦ expChart (E := E) p (σ y)) =ᶠ[𝓝 a] id := by
    filter_upwards [hmemS] with y hy'
    show extChartAt 𝓘(ℝ, E) p (expMap (E := E) p (e.symm ((extChartAt 𝓘(ℝ, E) p).symm y))) = y
    rw [← h.eq_expMap _ (e.map_target hy'.2), e.right_inv hy'.2]
    exact (extChartAt 𝓘(ℝ, E) p).right_inv hy'.1
  have hτd : HasFDerivAt (expChart (E := E) p) (ContinuousLinearMap.id ℝ E) (σ a) := by
    rw [hσa]; exact hasFDerivAt_expChart_zero p
  have hσdiff : HasFDerivAt σ (fderiv ℝ σ a) a :=
    (hσc.differentiableAt (by simp)).hasFDerivAt
  have hcomp := hτd.comp a hσdiff
  have hid : HasFDerivAt (fun y ↦ expChart (E := E) p (σ y)) (ContinuousLinearMap.id ℝ E) a :=
    (hasFDerivAt_id a).congr_of_eventuallyEq hτσ
  have hfs : fderiv ℝ σ a = ContinuousLinearMap.id ℝ E := by
    have := hcomp.unique hid
    simpa using this
  rw [hfs] at hσdiff
  have hτ2 : ContDiffAt ℝ 2 (expChart (E := E) p) 0 :=
    (contDiffAt_expChart_zero (E := E) p).of_le (by simp)
  have hD : HasFDerivAt (fderiv ℝ (expChart (E := E) p))
      (fderiv ℝ (fderiv ℝ (expChart (E := E) p)) 0) (σ a) := by
    rw [hσa]
    exact ((hτ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hc := (hD.comp a hσdiff).clm_apply (hasFDerivAt_const (b j : E) a)
  have hfin := hc.congr_of_eventuallyEq hcv
  have hd : fderiv ℝ (coordVF p (normalPartial b e j)) a (b i) =
      - christoffelBilin p a (b i) (b j) := by
    rw [hfin.fderiv]
    refine Eq.trans ?_ (fderiv_fderiv_expChart_zero (E := E) p (b i) (b j))
    show (fderiv ℝ (expChart (E := E) p) (σ a)) 0 +
      (fderiv ℝ (fderiv ℝ (expChart (E := E) p)) 0) (b i) (b j) =
      (fderiv ℝ (fderiv ℝ (expChart (E := E) p)) 0) (b i) (b j)
    rw [map_zero, zero_add]
  rw [key, hd]
  exact neg_add_cancel _

/-- The Christoffel symbols `Γ^k_ij(p)` of the normal chart at its centre: `∇_{∂ᵢ}∂ⱼ|_p = Γ^k_ij(p) ∂ₖ|_p`
with `∂ₖ|_p = b k` (`normalPartial_self`). -/
def normalChristoffelCenter (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (e : OpenPartialHomeomorph E M) (i j k : ι) : ℝ :=
  b.repr (cov (normalPartial b e j) p (b i)) k

/-- **Prop 3.9(3), `Γ^k_ij(p) = 0`** for all `i, j, k`. -/
theorem normalChristoffelCenter_eq_zero (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i j k : ι) : normalChristoffelCenter b e i j k = 0 := by
  unfold normalChristoffelCenter
  rw [leviCivita_normalPartial_self b h i j]
  simp

/-- The inverse of the exponential normal chart, `Φ x = exp_p (Σ xⁱ bᵢ)`, `Φ = e ∘ b.repr.symm`. -/
def normalParam (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (e : OpenPartialHomeomorph E M) (x : EuclideanSpace ℝ ι) : M :=
  e (b.repr.symm x)

/-- The frame `b`, `x ↦ Σ xⁱ bᵢ`, as a continuous linear map `ℝⁿ → T_pM = E`. -/
def normalFrame (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p)) :
    EuclideanSpace ℝ ι →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (b.repr.symm.toLinearEquiv.toLinearMap)

lemma normalFrame_single (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p)) (i : ι) :
    normalFrame b (EuclideanSpace.single i 1) = b i :=
  b.repr_symm_single i

/-- **Prop 3.9(3), `∂_k g_ij(p) = 0`**: the partial derivatives of the metric coefficients, as
functions of the normal coordinates `x ∈ ℝⁿ`, vanish at the centre. -/
theorem fderiv_normalMetricCoeff_param (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) (i j k : ι) :
    fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ normalMetricCoeff b e i j (normalParam b e x)) 0
      (EuclideanSpace.single k 1) = 0 := by
  have hH := hasFDerivAt_normalMetricCoeff_comp b h i j
  have hH0 : HasFDerivAt (fun y : E ↦ normalMetricCoeff b e i j (e y)) (0 : E →L[ℝ] ℝ)
      (normalFrame b 0) := by
    rw [map_zero]; exact hH
  have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ normalMetricCoeff b e i j (normalParam b e x))
      ((0 : E →L[ℝ] ℝ).comp (normalFrame b)) 0 :=
    hH0.comp (0 : EuclideanSpace ℝ ι) (normalFrame b).hasFDerivAt
  rw [hfd.fderiv]
  simp

/-- **Prop 3.9(3), `∇²f|_p(∂ᵢ, ∂ⱼ) = ∂_ij f(p)`**, for `f` of class `C²` at `p` (the notes take
`f ∈ C^∞(M)`). -/
theorem hessian_normalFrame (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {f : M → ℝ} (hf : CMDiffAt 2 f p) (i j : ι) :
    inner ℝ (rhess E f p (b i)) (b j) =
      fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ f (normalParam b e x))) 0
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hr := pos_radius h
  have hg : ContDiffAt ℝ 2 (fun y : E ↦ f (e y)) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 e 0 :=
      (h.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (h.zero_mem_source hr))).of_le
        (by simp)
    exact contMDiffAt_iff_contDiffAt.mp (ContMDiffAt.comp_of_eq hf h1 (h.apply_zero hr))
  have key := fderiv_fderiv_comp_clm hg (normalFrame b) (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  rw [normalFrame_single, normalFrame_single] at key
  rw [inner_rhess_eq_fderiv_fderiv_comp h hf (b i) (b j)]
  exact key.symm

/-- **Prop 3.9(3), `Δf(p) = Σᵢ ∂_ii f(p)`**, for `f` of class `C²` at `p`. -/
theorem rlap_eq_sum_normalFrame (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p))
    (h : IsNormalBall E p r e) {f : M → ℝ} (hf : CMDiffAt 2 f p) :
    rlap E f p = ∑ i, fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ f (normalParam b e x))) 0
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [rlap_eq (E := E), rdiv_eq_sum_inner (rgrad (E := E) f) p b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]
  exact hessian_normalFrame b h hf i i

end RicciGeometry
