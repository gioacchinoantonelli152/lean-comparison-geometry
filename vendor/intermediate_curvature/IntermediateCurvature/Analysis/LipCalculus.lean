module

public import IntermediateCurvature.Analysis.Cutoff
public import IntermediateCurvature.Analysis.ChengYauCalculus
public import IntermediateCurvature.Geometry.SegmentDomain
public import IntermediateCurvature.PDE.Dirichlet2
public import IntermediateCurvature.Foundations.RiemannianVolumeCover
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Calculus of Lipschitz functions on a Riemannian manifold

* `distFn q = d(q, ·)` (as a real function), `lipschitzWith_distFn`;
* `norm_rgrad_le_of_lipschitzWith`: `‖∇f‖ ≤ K` at every point for a `K`-Lipschitz `f` (the gradient
  is the junk value `0` where `f` is not differentiable); proof along the geodesic
  `t ↦ exp_y(t w)`, whose speed is `‖w‖` (`edist_expMap_le`);
* `hasDerivAt_comp_expMap_smul`: derivative of `f` along a radial geodesic;
* `rgrad_distFn_eq_of_mem_segDom`: at a differentiability point `γ(T)` of `d_q` on a minimizing
  unit-speed ray `γ(t) = exp_q(t θ)`, `∇d_q = γ'(T)`; hence `norm_rgrad_distFn_eq_one` and, along
  rays, `hasDerivAt_comp_ray`: `(ψ ∘ γ)'(t) = ⟪∇d_q, ∇ψ⟫(γ t)`;
* **Rademacher on `M`** (`ae_mdifferentiableAt_of_lipschitzWith`): a Lipschitz function is
  differentiable `μ`-a.e. for the Riemannian volume (charts + Mathlib's Rademacher theorem);
* `ae_norm_rgrad_distFn`: `‖∇d_q‖ = 1` a.e. (`n ≥ 1`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### The distance function -/

section Dist

variable {M : Type*} [EMetricSpace M]

/-- The distance function `d(q, ·)` to `q`, as a real-valued function. -/
def distFn (q : M) (y : M) : ℝ := (edist q y).toReal

theorem distFn_nonneg (q y : M) : 0 ≤ distFn q y := ENNReal.toReal_nonneg

theorem distFn_self (q : M) : distFn q q = 0 := by simp [distFn]

theorem lipschitzWith_distFn [ConnectedSpace M] (q : M) : LipschitzWith 1 (distFn q) := by
  refine LipschitzWith.of_edist_le fun x y ↦ ?_
  have hx := edist_ne_top_of_connectedSpace q x
  have hy := edist_ne_top_of_connectedSpace q y
  have hxy := edist_ne_top_of_connectedSpace x y
  have hyx := edist_ne_top_of_connectedSpace y x
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hy, hyx⟩) (edist_triangle q y x)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hxy⟩) (edist_triangle q x y)
  rw [ENNReal.toReal_add hy hyx, edist_comm y x] at h1
  rw [ENNReal.toReal_add hx hxy] at h2
  simp only [distFn]
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem continuous_distFn [ConnectedSpace M] (q : M) : Continuous (distFn q) :=
  (lipschitzWith_distFn q).continuous

end Dist

/-! ### Pointwise gradient calculus -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- Derivative of a function along the radial geodesic `t ↦ exp_p(t v)`. -/
theorem hasDerivAt_comp_expMap_smul {p : M} {v : E} {t : ℝ} {f : M → ℝ}
    (hf : MDiffAt f (expMap (E := E) p (t • v : E))) :
    HasDerivAt (fun s : ℝ ↦ f (expMap (E := E) p (s • v : E)))
      (mvfderiv 𝓘(ℝ, E) f (expMap (E := E) p (t • v : E)) (dExp p (t • v) v)) t := by
  have hγ := hasMFDerivAt_expMap_smul (p := p) (u := v) (t := t)
    (by rw [geodesicDomain_eq_univ]; trivial)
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

/-- **Gradient bound for Lipschitz functions** (at every point). -/
theorem norm_rgrad_le_of_lipschitzWith {K : ℝ≥0} {f : M → ℝ} (hf : LipschitzWith K f) (y : M) :
    ‖rgrad (E := E) f y‖ ≤ K := by
  by_cases hd : MDiffAt f y
  · have key : ∀ w : E, |mvfderiv 𝓘(ℝ, E) f y w| ≤ K * @norm (TangentSpace 𝓘(ℝ, E) y) _ w := by
      intro w
      have hd' : MDiffAt f (expMap (E := E) y ((0 : ℝ) • w : E)) := by rwa [expMap_zero_smul]
      have h := hasDerivAt_comp_expMap_smul hd'
      have hw : dExp y ((0 : ℝ) • w) w = w := by
        rw [zero_smul]; exact congrArg (fun L : E →L[ℝ] E ↦ L w) (mfderiv_expMap_zero (E := E) y)
      rw [hw, expMap_zero_smul] at h
      have hb := h.le_of_lip' (C := K * @norm (TangentSpace 𝓘(ℝ, E) y) _ w)
        (mul_nonneg K.coe_nonneg (tnorm_nonneg y w)) (Eventually.of_forall fun s ↦ ?_)
      · rwa [Real.norm_eq_abs] at hb
      simp only [Real.norm_eq_abs, sub_zero, expMap_zero_smul]
      have h1 := hf.edist_le_mul (expMap (E := E) y (s • w : E)) y
      have h2 := edist_expMap_le (E := E) y (s • w : E)
      rw [edist_comm, tnorm_smul] at h2
      have h3 : edist (f (expMap (E := E) y (s • w : E))) (f y) ≤
          ENNReal.ofReal (K * (|s| * @norm (TangentSpace 𝓘(ℝ, E) y) _ w)) := by
        refine h1.trans ?_
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        gcongr
      rw [edist_dist, Real.dist_eq] at h3
      have h4 := (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg K.coe_nonneg (mul_nonneg (abs_nonneg s) (tnorm_nonneg y w)))).mp h3
      calc |f (expMap (E := E) y (s • w : E)) - f y|
          ≤ K * (|s| * @norm (TangentSpace 𝓘(ℝ, E) y) _ w) := h4
        _ = K * @norm (TangentSpace 𝓘(ℝ, E) y) _ w * |s| := by ring
    exact norm_rgrad_le_of_forall K.coe_nonneg fun w ↦ key w
  · have h0 : rgrad (E := E) f y = 0 := by
      rw [rgrad, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hd]
      simp
    rw [h0, norm_zero]; exact K.coe_nonneg

omit [CompleteSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The gradient vanishes outside the topological support. -/
theorem rgrad_eq_zero_of_notMem_tsupport {f : M → ℝ} {y : M} (hy : y ∉ tsupport f) :
    rgrad (E := E) f y = 0 := by
  rw [rgrad, mvfderiv_eq_zero_of_notMem_tsupport hy, map_zero]

variable [ConnectedSpace M]

/-- **Gradient of the distance on a minimizing ray.** If `θ` is a unit vector, `T > 0`,
`T θ ∈ segDom` and `d_q` is differentiable at `y = exp_q(T θ)`, then `∇d_q(y) = γ'(T)`. -/
theorem rgrad_distFn_eq_of_mem_segDom {q : M} {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1) {T : ℝ} (hT : 0 < T)
    (hseg : (T • θ : E) ∈ segDom E q)
    (hd : MDiffAt (distFn q) (expMap (E := E) q (T • θ : E))) :
    rgrad (E := E) (distFn q) (expMap (E := E) q (T • θ : E)) = dExp q (T • θ) θ := by
  set y := expMap (E := E) q (T • θ : E) with hy
  have hv : @norm (TangentSpace 𝓘(ℝ, E) y) _ (dExp q (T • θ) θ) = 1 :=
    (norm_dExp_smul_self (by rw [geodesicDomain_eq_univ]; trivial)).trans hθ
  have h1 := hasDerivAt_comp_expMap_smul hd
  have h2 : HasDerivWithinAt (fun s : ℝ ↦ distFn q (expMap (E := E) q (s • θ : E))) 1
      (Icc 0 T) T := by
    have hEq : ∀ s ∈ Icc 0 T, distFn q (expMap (E := E) q (s • θ : E)) = s := fun s hs ↦ by
      rw [distFn, edist_expMap_smul_eq_of_mem_segDom hθ hseg hs, ENNReal.toReal_ofReal hs.1]
    exact (hasDerivWithinAt_id T (Icc 0 T)).congr hEq (hEq T ⟨hT.le, le_rfl⟩)
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 T) T := uniqueDiffOn_Icc hT T ⟨hT.le, le_rfl⟩
  have h3 := huniq.eq_deriv _ h1.hasDerivWithinAt h2
  have hinner : ⟪rgrad (E := E) (distFn q) y, dExp q (T • θ) θ⟫ = 1 := by
    rw [inner_rgrad]; exact h3
  have hle : ‖rgrad (E := E) (distFn q) y‖ ≤ 1 := by
    have := norm_rgrad_le_of_lipschitzWith (E := E) (lipschitzWith_distFn q) y
    simpa using this
  have hge : 1 ≤ ‖rgrad (E := E) (distFn q) y‖ := by
    have := real_inner_le_norm (rgrad (E := E) (distFn q) y) (dExp q (T • θ) θ)
    rwa [hinner, hv, mul_one] at this
  have hn1 : ‖rgrad (E := E) (distFn q) y‖ = 1 := le_antisymm hle hge
  have := inner_eq_norm_mul_iff_real.mp (by rw [hinner, hn1, hv, mul_one])
  rwa [hn1, hv, one_smul, one_smul] at this

/-- Derivative along a minimizing ray: `(ψ ∘ γ)'(t) = ⟪∇d_q, ∇ψ⟫(γ t)` where both are
differentiable. -/
theorem hasDerivAt_comp_ray {q : M} {θ : E} (hθ : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1)
    {t : ℝ} (ht : 0 < t) (hseg : (t • θ : E) ∈ segDom E q) {ψ : M → ℝ}
    (hd : MDiffAt (distFn q) (expMap (E := E) q (t • θ : E)))
    (hψ : MDiffAt ψ (expMap (E := E) q (t • θ : E))) :
    HasDerivAt (fun s : ℝ ↦ ψ (expMap (E := E) q (s • θ : E)))
      ⟪rgrad (E := E) (distFn q) (expMap (E := E) q (t • θ : E)),
        rgrad (E := E) ψ (expMap (E := E) q (t • θ : E))⟫ t := by
  rw [rgrad_distFn_eq_of_mem_segDom hθ ht hseg hd, inner_rgrad_right]
  exact hasDerivAt_comp_expMap_smul hψ

/-- `‖∇d_q‖ = 1` at every differentiability point `y ≠ q`. -/
theorem norm_rgrad_distFn_eq_one {q y : M} (hy : y ≠ q) (hd : MDiffAt (distFn q) y) :
    ‖rgrad (E := E) (distFn q) y‖ = 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_mem_segDom_expMap_eq (E := E) q y
  set T := @norm (TangentSpace 𝓘(ℝ, E) q) _ v with hTdef
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hy
    have := expMap_zero_smul (E := E) q (0 : E)
    rwa [zero_smul] at this
  have hT : 0 < T := lt_of_le_of_ne (tnorm_nonneg q v) (Ne.symm fun h ↦ hv0 ((tnorm_eq_zero q).mp h))
  set θ : E := T⁻¹ • v with hθdef
  have hTθ : (T • θ : E) = v := by rw [hθdef, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have hθ : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1 := by
    rw [hθdef, tnorm_smul, abs_of_pos (inv_pos.mpr hT), inv_mul_cancel₀ hT.ne']
  rw [← hTθ] at hd hv ⊢
  rw [rgrad_distFn_eq_of_mem_segDom hθ hT hv hd]
  exact (norm_dExp_smul_self (by rw [geodesicDomain_eq_univ]; trivial)).trans hθ

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [ConnectedSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- Chain rule along a differentiable curve: `(f ∘ γ)'(t) = df_{γ t}(γ'(t))`. -/
theorem hasDerivAt_comp_curve {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) {f : M → ℝ} (hf : MDiffAt f (γ t)) :
    HasDerivAt (f ∘ γ) (mvfderiv 𝓘(ℝ, E) f (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1)) t := by
  have h := hf.hasMFDerivAt.comp t hγ.hasMFDerivAt
  have h1 : HasFDerivAt (f ∘ γ)
      (((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) :
        ℝ →L[ℝ] ℝ)) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp h
  exact h1.hasDerivAt

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [CompleteSpace M] in
/-- **Lipschitz bound from a gradient bound**: a `C¹` function with `‖∇f‖ ≤ K` is `K`-Lipschitz
for the Riemannian distance (FTC along almost-minimizing `C¹` paths). -/
theorem lipschitzWith_of_norm_rgrad_le {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f) {K : ℝ≥0}
    (hK : ∀ y, ‖rgrad (E := E) f y‖ ≤ K) : LipschitzWith K f := by
  intro x y
  -- the bound along one `C¹` path
  have key : ∀ γ : ℝ → M, γ 0 = x → γ 1 = y → ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) →
      edist (f x) (f y) ≤ K * pathELength 𝓘(ℝ, E) γ 0 1 := by
    intro γ h0 h1 hγ
    have hg : ContDiffOn ℝ 1 (f ∘ γ) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn hγ)
    have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hg zero_le_one
    rw [Function.comp_apply, Function.comp_apply, h0, h1, ← edist_eq_enorm_sub, edist_comm] at h
    refine h.trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      ← restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t :=
      ((hγ t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
        one_ne_zero
    have hft : MDiffAt f (γ t) := (hf (γ t)).mdifferentiableAt one_ne_zero
    rw [(hasDerivAt_comp_curve hγt hft).deriv]
    set v := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1
    have hb : |mvfderiv 𝓘(ℝ, E) f (γ t) v| ≤ K * ‖v‖ :=
      (abs_mvfderiv_le_norm_rgrad f (γ t) v).trans
        (mul_le_mul_of_nonneg_right (hK (γ t)) (norm_nonneg _))
    rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hb
  -- pass to the infimum over paths
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) x y]
  have hfin : riemannianEDist 𝓘(ℝ, E) x y ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) x y]
    exact edist_ne_top_of_connectedSpace x y
  have hlim : Tendsto (fun r : ℝ≥0∞ ↦ (K : ℝ≥0∞) * r) (𝓝[>] (riemannianEDist 𝓘(ℝ, E) x y))
      (𝓝 (K * riemannianEDist 𝓘(ℝ, E) x y)) :=
    (ENNReal.Tendsto.const_mul tendsto_id (Or.inr ENNReal.coe_ne_top)).mono_left
      nhdsWithin_le_nhds
  have : (𝓝[>] (riemannianEDist 𝓘(ℝ, E) x y)).NeBot := nhdsGT_neBot_of_exists_gt
    ⟨⊤, lt_top_iff_ne_top.mpr hfin⟩
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  exact (key γ h0 h1 hγ).trans (by gcongr)

end Pointwise

/-! ### Rademacher's theorem on `M` -/

section Measure

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- **Rademacher's theorem on a Riemannian manifold**: a Lipschitz function is differentiable
almost everywhere for the Riemannian volume. -/
theorem ae_mdifferentiableAt_of_lipschitzWith (hμ : IsRiemannianVolume n M μ) {K : ℝ≥0}
    {f : M → ℝ} (hf : LipschitzWith K f) : ∀ᵐ y ∂μ, MDiffAt f y := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have h := PDE.ae_of_forall_nhds (μ := μ) (U := univ) (P := fun y ↦ MDiffAt f y) ?_
  · filter_upwards [h] with y hy using hy trivial
  intro z _
  obtain ⟨ρ, hρ, hsub, -, hmet⟩ := exists_ball_chart_good (E := 𝔼 n) z (univ_mem (f := 𝓝 z))
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) z with hφ
  set B := ball (φ z) ρ with hB
  refine ⟨φ.source ∩ φ ⁻¹' B, inter_mem (extChartAt_source_mem_nhds z)
    ((continuousAt_extChartAt z).preimage_mem_nhds (ball_mem_nhds _ hρ)), ?_⟩
  obtain ⟨K', hK', hK'v⟩ := exists_tnorm_le (E := 𝔼 n) (M := M) z
  set C : ℝ≥0 := ⟨√2 * K', by positivity⟩ with hC
  have hlip : LipschitzOnWith (K * C) (f ∘ φ.symm) B := by
    intro a ha b hb
    have h1 := edist_extChartAt_symm_le hsub (fun a ha v ↦ (hmet a ha v).1) ha hb
    have h2 : ENNReal.ofReal (√2 * cutNorm z (b - a)) ≤ C * edist a b := by
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity), norm_sub_rev]
      refine ENNReal.ofReal_le_ofReal ?_
      show √2 * cutNorm z (b - a) ≤ √2 * K' * ‖b - a‖
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK'v _) (Real.sqrt_nonneg _)
    calc edist ((f ∘ φ.symm) a) ((f ∘ φ.symm) b) ≤ K * edist (φ.symm a) (φ.symm b) :=
          hf.edist_le_mul _ _
      _ ≤ K * (C * edist a b) := by gcongr; exact h1.trans h2
      _ = ((K * C : ℝ≥0) : ℝ≥0∞) * edist a b := by rw [ENNReal.coe_mul, mul_assoc]
  have hR := hlip.ae_differentiableWithinAt_of_mem (μ := (volume : Measure (𝔼 n)))
  have h' := PDE.ae_source_of_ae_chart hμ z (P := fun x ↦ φ x ∈ B → MDiffAt f x) ?_
  · filter_upwards [h'] with x hx hxV _ using hx hxV.1 hxV.2
  filter_upwards [hR] with u hu hut huB
  rw [φ.right_inv hut] at huB
  have hdiff : DifferentiableAt ℝ (f ∘ φ.symm) u :=
    (hu huB).differentiableAt (isOpen_ball.mem_nhds huB)
  have hx : φ.symm u ∈ φ.source := φ.map_target hut
  have hF : MDiffAt ((f ∘ φ.symm) ∘ φ) (φ.symm u) := by
    have h1 : MDiffAt φ (φ.symm u) :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))])
    have h2 : DifferentiableAt ℝ (f ∘ φ.symm) (φ (φ.symm u)) := by rwa [φ.right_inv hut]
    exact h2.comp_mdifferentiableAt h1
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds' hx] with x' hx'
  simp only [comp_apply, φ.left_inv hx']

/-- `‖∇d_q‖ = 1` almost everywhere (`n ≥ 1`). -/
theorem ae_norm_rgrad_distFn [CompleteSpace M] (hn : 0 < n) (hμ : IsRiemannianVolume n M μ)
    (q : M) : ∀ᵐ y ∂μ, ‖rgrad (E := 𝔼 n) (distFn q) y‖ = 1 := by
  have : Nontrivial (𝔼 n) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hn
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) q with hφ
  have hq : ∀ᵐ y ∂μ, y ∈ φ.source → y ≠ q := by
    refine PDE.ae_source_of_ae_chart hμ q ?_
    rw [ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_) (measure_singleton (φ q))
    simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hu
    rw [mem_singleton_iff, ← hu.2, φ.right_inv hu.1]
  filter_upwards [hq, ae_mdifferentiableAt_of_lipschitzWith hμ (lipschitzWith_distFn q)] with y hy hd
  have hyq : y ≠ q := by
    by_cases hs : y ∈ φ.source
    · exact hy hs
    · rintro rfl; exact hs (mem_extChartAt_source y)
  exact norm_rgrad_distFn_eq_one hyq hd

end Measure

end IntermediateCurvature
