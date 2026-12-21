module

public import IntermediateCurvature.Geometry.LocalMinimality

/-!
# Hopf–Rinow, Riemannian part (HR3), I: uniform estimates and the corner lemma

Let `M` be a Hausdorff Riemannian manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional).

Main results:
* `exists_norm_le_norm_tangentSpace`, `eventually_norm_tangentCoordChange_le`: comparison of the
  model norm of `E` with the Riemannian norms of `T_yM`, uniformly for `y` near `x`;
* `exists_forall_mem_expDomain` (**uniform domain of `exp`**): every `x` has a neighbourhood `U`
  and `δ > 0` such that `exp_y w` is defined for all `y ∈ U`, `‖w‖ < δ`;
* `eventually_norm_dExp_le`: `‖D exp_q(u)[X]‖ ≤ (1 + η) ‖X‖` for `u` near `0`;
* `riemannianEDist_expMap_smul_le`: radial geodesic segments have length `‖v‖ (s₂ - s₁)`;
* `exists_riemannianEDist_lt_two_mul` (**corner lemma**, first variation at a corner): if
  `θ₁, θ₂` are unit vectors at `q` with `‖θ₁ - θ₂‖ < 2` (i.e. `θ₂ ≠ -θ₁`), then
  `d(exp_q(a θ₁), exp_q(a θ₂)) < 2a` for all small `a > 0`;
* `eq_neg_of_forall_le_riemannianEDist`: the contrapositive used for broken geodesics.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace IntermediateCurvature

/-- In a real inner product space, two unit vectors with `θ₂ ≠ -θ₁` satisfy `‖θ₁ - θ₂‖ < 2`. -/
theorem norm_sub_lt_two_of_ne_neg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {θ₁ θ₂ : F} (h₁ : ‖θ₁‖ = 1) (h₂ : ‖θ₂‖ = 1) (hne : θ₂ ≠ -θ₁) : ‖θ₁ - θ₂‖ < 2 := by
  have hadd := norm_add_sq_real θ₁ θ₂
  have hsub := norm_sub_sq_real θ₁ θ₂
  have hpos : 0 < ‖θ₁ + θ₂‖ := norm_pos_iff.mpr fun h ↦ hne (eq_neg_of_add_eq_zero_right h)
  have h4 : ‖θ₁ - θ₂‖ ^ 2 < 2 ^ 2 := by
    rw [h₁, h₂] at hadd hsub
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h4

/-- `‖r₁ • x + r₂ • y‖ ≤ |r₁| ‖x‖ + |r₂| ‖y‖`. -/
theorem norm_smul_add_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x y : F)
    (r₁ r₂ : ℝ) : ‖r₁ • x + r₂ • y‖ ≤ |r₁| * ‖x‖ + |r₂| * ‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- In a real inner product space, unit vectors with `‖θ₁ - θ₂‖ = 2` are opposite. -/
theorem eq_neg_of_norm_sub_eq_two {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {θ₁ θ₂ : F} (h₁ : ‖θ₁‖ = 1) (h₂ : ‖θ₂‖ = 1) (h : ¬ ‖θ₁ - θ₂‖ < 2) : θ₂ = -θ₁ := by
  by_contra hne
  exact h (norm_sub_lt_two_of_ne_neg h₁ h₂ hne)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- Instance shortcuts for nested continuous-linear-map spaces (as in `Geometry/Christoffel`).
local instance instNACGBilinHR : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinHR : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGTrilinHR : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSTrilinHR : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### Model norm versus Riemannian norms -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The model norm of `E` is bounded by a multiple of the Riemannian norm of `T_xM`. -/
theorem exists_norm_le_norm_tangentSpace (x : M) :
    ∃ K > (0 : ℝ), ∀ X : E, ‖X‖ ≤ K * @norm (TangentSpace 𝓘(ℝ, E) x) _ X := by
  set c : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E := (tangentSpaceCastModel 𝓘(ℝ, E) x :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] E) with hc
  refine ⟨‖c‖ + 1, by positivity, fun X ↦ ?_⟩
  have h := c.le_opNorm ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm X)
  have h2 : c ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm X) = X :=
    (tangentSpaceCastModel 𝓘(ℝ, E) x).apply_symm_apply X
  rw [h2] at h
  have h3 : ‖(tangentSpaceCastModel 𝓘(ℝ, E) x).symm X‖ = @norm (TangentSpace 𝓘(ℝ, E) x) _ X :=
    rfl
  rw [h3] at h
  nlinarith [@norm_nonneg (TangentSpace 𝓘(ℝ, E) x) _ X]

/-- **Uniform comparison of norms near a point**: the chart coordinates (in the chart at `x`)
of `w ∈ T_yM` are bounded by `C ‖w‖`, uniformly for `y` near `x`. -/
theorem eventually_norm_tangentCoordChange_le (x : M) :
    ∃ C > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ w : E,
      ‖tangentCoordChange 𝓘(ℝ, E) y x y w‖ ≤ C * @norm (TangentSpace 𝓘(ℝ, E) y) _ w := by
  obtain ⟨K, hK, hKX⟩ := exists_norm_le_norm_tangentSpace (E := E) x
  set G := chartMetric (E := E) x with hGdef
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  have hG : ContinuousAt (fun y ↦ G (φ y)) x :=
    ((contDiffAt_chartMetric (mem_extChartAt_target x)).continuousAt).comp
      (continuousAt_extChartAt x)
  have hc : 0 < 1 / (2 * K ^ 2) := by positivity
  have hev : ∀ᶠ y in 𝓝 x, dist (G (φ y)) (G (φ x)) < 1 / (2 * K ^ 2) :=
    hG.eventually (ball_mem_nhds _ hc)
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [hev, (chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy hys w
  set a := tangentCoordChange 𝓘(ℝ, E) y x y w with ha
  have h1 : @norm (TangentSpace 𝓘(ℝ, E) y) _ w ^ 2 = G (φ y) a a :=
    (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) y) _ _ w).symm.trans
      (inner_eq_chartMetric hys w w)
  have h2 : G (φ x) a a = @norm (TangentSpace 𝓘(ℝ, E) x) _ a ^ 2 :=
    (inner_eq_chartMetric_self x a a).symm.trans
      (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) x) _ _ a)
  have h3 := hKX a
  have h4 : |(G (φ y) - G (φ x)) a a| ≤ ‖G (φ y) - G (φ x)‖ * ‖a‖ * ‖a‖ := by
    have := (G (φ y) - G (φ x)).le_opNorm₂ a a
    rwa [Real.norm_eq_abs] at this
  rw [dist_eq_norm] at hy
  have h5 : (G (φ y) - G (φ x)) a a = G (φ y) a a - G (φ x) a a := by
    simp only [sub_apply]
  rw [h5, abs_le] at h4
  have hna := norm_nonneg a
  have hnx := @norm_nonneg (TangentSpace 𝓘(ℝ, E) x) _ a
  have hny := @norm_nonneg (TangentSpace 𝓘(ℝ, E) y) _ w
  -- `‖a‖² ≤ 2 K² ‖w‖²`
  have h6 : ‖a‖ ^ 2 ≤ 2 * K ^ 2 * @norm (TangentSpace 𝓘(ℝ, E) y) _ w ^ 2 := by
    have e1 : ‖a‖ ^ 2 ≤ K ^ 2 * @norm (TangentSpace 𝓘(ℝ, E) x) _ a ^ 2 := by
      have := pow_le_pow_left₀ hna h3 2
      rwa [mul_pow] at this
    have e2 : ‖G (φ y) - G (φ x)‖ * ‖a‖ * ‖a‖ ≤ 1 / (2 * K ^ 2) * ‖a‖ ^ 2 := by
      rw [mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_right hy.le (by positivity)
    have hK2 : 0 < K ^ 2 := by positivity
    have e3 : ‖a‖ ^ 2 / K ^ 2 ≤ @norm (TangentSpace 𝓘(ℝ, E) x) _ a ^ 2 := by
      rw [div_le_iff₀ hK2]
      linarith
    have e4 : 1 / (2 * K ^ 2) * ‖a‖ ^ 2 = ‖a‖ ^ 2 / K ^ 2 / 2 := by
      field_simp
    have e5 : ‖a‖ ^ 2 / K ^ 2 / 2 ≤ @norm (TangentSpace 𝓘(ℝ, E) y) _ w ^ 2 := by
      linarith [h4.1]
    have e6 : ‖a‖ ^ 2 = (‖a‖ ^ 2 / K ^ 2 / 2) * (2 * K ^ 2) := by
      field_simp
    rw [e6]
    nlinarith
  have h7 : ‖a‖ ^ 2 ≤ (2 * K * @norm (TangentSpace 𝓘(ℝ, E) y) _ w) ^ 2 := by
    have : (2 : ℝ) * K ^ 2 ≤ 4 * K ^ 2 := by nlinarith
    nlinarith
  exact (pow_le_pow_iff_left₀ hna (by positivity) two_ne_zero).mp h7

variable [T2Space M]

/-- **Uniform domain of the exponential map**: every `x` has a neighbourhood `U` and a `δ > 0`
such that `exp_y w` is defined for all `y ∈ U` and `w ∈ T_yM` with `‖w‖ < δ`. -/
theorem exists_forall_mem_expDomain (x : M) :
    ∃ U ∈ 𝓝 x, ∃ δ > (0 : ℝ), ∀ y ∈ U, ∀ w : E, @norm (TangentSpace 𝓘(ℝ, E) y) _ w < δ →
      (⟨y, w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M := by
  set Φ := extChartAt 𝓘(ℝ, E).tangent (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M) with hΦ
  have h0 : (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M := zero_mem_expDomain x
  have hc : ContinuousAt Φ.symm (Φ ⟨x, 0⟩) := continuousAt_extChartAt_symm _
  have hΦ0 : Φ.symm (Φ ⟨x, 0⟩) = ⟨x, 0⟩ := Φ.left_inv (mem_extChartAt_source _)
  have hnhds : Φ.symm ⁻¹' expDomain E M ∈ 𝓝 (Φ ⟨x, 0⟩) :=
    hc.preimage_mem_nhds (by rw [hΦ0]; exact (isOpen_expDomain (E := E) (M := M)).mem_nhds h0)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hΦx : Φ ⟨x, 0⟩ = (extChartAt 𝓘(ℝ, E) x x, 0) := by
    rw [hΦ, extChartAt_tangent_apply]
    exact Prod.ext rfl (map_zero _)
  obtain ⟨C, hC, hev⟩ := eventually_norm_tangentCoordChange_le (E := E) x
  refine ⟨_, (hev.and ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))).and
    ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds (extChartAt 𝓘(ℝ, E) x x) hη)),
    η / C, div_pos hη hC, ?_⟩
  rintro y ⟨⟨hyC, hys⟩, hyb⟩ w hw
  have hmem : Φ ⟨y, w⟩ ∈ ball (Φ ⟨x, 0⟩) η := by
    rw [hΦx, hΦ, extChartAt_tangent_apply, mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    refine ⟨hyb, ?_⟩
    calc ‖tangentCoordChange 𝓘(ℝ, E) y x y w‖ ≤ C * @norm (TangentSpace 𝓘(ℝ, E) y) _ w := hyC w
      _ < C * (η / C) := mul_lt_mul_of_pos_left hw hC
      _ = η := by field_simp
  have h1 := hball hmem
  have hsrc : (⟨y, w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Φ.source :=
    (mem_extChartAt_tangent_source_iff _ _).mpr hys
  rwa [Set.mem_preimage, Φ.left_inv hsrc] at h1

/-! ### `D exp_q` is almost an isometry near `0` -/

omit [FiniteDimensional ℝ E] in
/-- Perturbation estimate for the quadratic form of a bilinear form under a linear map. -/
theorem bilin_comp_sub_le (G₁ G₀ : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] E) (X : E) (hA : ‖A‖ ≤ 2) :
    G₁ (A X) (A X) - G₀ X X ≤
      (4 * ‖G₁ - G₀‖ + 3 * ‖G₀‖ * ‖A - ContinuousLinearMap.id ℝ E‖) * ‖X‖ ^ 2 := by
  set D := A - ContinuousLinearMap.id ℝ E with hDdef
  have hX := norm_nonneg X
  have hAX : ‖A X‖ ≤ 2 * ‖X‖ := (A.le_opNorm X).trans (mul_le_mul_of_nonneg_right hA hX)
  have hDX : ‖D X‖ ≤ ‖D‖ * ‖X‖ := D.le_opNorm X
  have hAXe : A X = X + D X := by
    rw [hDdef, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
  have hsplit : G₁ (A X) (A X) - G₀ X X =
      (G₁ - G₀) (A X) (A X) + G₀ X (D X) + G₀ (D X) (A X) := by
    have e1 : G₀ (A X) (A X) = G₀ X (A X) + G₀ (D X) (A X) := by
      rw [← add_apply, ← map_add, ← hAXe]
    have e2 : G₀ X (A X) = G₀ X X + G₀ X (D X) := by
      rw [hAXe, map_add]
    rw [sub_apply, sub_apply, e1, e2]
    ring
  have b1 : (G₁ - G₀) (A X) (A X) ≤ ‖G₁ - G₀‖ * ‖A X‖ * ‖A X‖ := by
    have := (G₁ - G₀).le_opNorm₂ (A X) (A X)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have b2 : G₀ X (D X) ≤ ‖G₀‖ * ‖X‖ * ‖D X‖ := by
    have := G₀.le_opNorm₂ X (D X)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have b3 : G₀ (D X) (A X) ≤ ‖G₀‖ * ‖D X‖ * ‖A X‖ := by
    have := G₀.le_opNorm₂ (D X) (A X)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have c1 : ‖G₁ - G₀‖ * ‖A X‖ * ‖A X‖ ≤ ‖G₁ - G₀‖ * (2 * ‖X‖) * (2 * ‖X‖) := by gcongr
  have c2 : ‖G₀‖ * ‖X‖ * ‖D X‖ ≤ ‖G₀‖ * ‖X‖ * (‖D‖ * ‖X‖) := by gcongr
  have c3 : ‖G₀‖ * ‖D X‖ * ‖A X‖ ≤ ‖G₀‖ * (‖D‖ * ‖X‖) * (2 * ‖X‖) := by gcongr
  rw [hsplit]
  calc _ ≤ ‖G₁ - G₀‖ * (2 * ‖X‖) * (2 * ‖X‖) + ‖G₀‖ * ‖X‖ * (‖D‖ * ‖X‖) +
        ‖G₀‖ * (‖D‖ * ‖X‖) * (2 * ‖X‖) := by linarith
    _ = _ := by ring

/-- `‖D exp_q(u)[X]‖ ≤ (1 + η) ‖X‖` for all `X`, for `u` near `0` (and `exp_q u` is defined). -/
theorem eventually_norm_dExp_le (q : M) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ (u : E) in 𝓝 (0 : E), (⟨q, u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M ∧
      ∀ X : E, ‖dExp q u X‖ ≤ (1 + η) * @norm (TangentSpace 𝓘(ℝ, E) q) _ X := by
  set F := expChart (E := E) q with hF
  set G := chartMetric (E := E) q with hG
  set Ω : Set E := {u : E | (⟨q, u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M} ∩
    (fun u : E ↦ expMap (E := E) q u) ⁻¹' (chartAt E q).source with hΩ
  have hΩo : IsOpen Ω := (contMDiffOn_expMap_fiber q).continuousOn.isOpen_inter_preimage
    (isOpen_expDomain_fiber q) (chartAt E q).open_source
  have hexp0 : expMap (E := E) q (0 : E) = q := expMap_zero q
  have h0Ω : (0 : E) ∈ Ω := by
    refine ⟨zero_mem_expDomain q, ?_⟩
    show expMap (E := E) q (0 : E) ∈ (chartAt E q).source
    rw [hexp0]
    exact mem_chart_source E q
  have hFd : ∀ u ∈ Ω, ContDiffAt ℝ ∞ F u := fun u hu ↦ contDiffAt_expChart hu.1 hu.2
  -- `‖D exp_q(u)[X]‖² = G(F u)(DF(u) X, DF(u) X)`
  have hkey : ∀ u ∈ Ω, ∀ X : E,
      ‖dExp q u X‖ ^ 2 = G (F u) (fderiv ℝ F u X) (fderiv ℝ F u X) := by
    intro u hu X
    have hz : expMap (E := E) q u ∈ (chartAt E q).source := hu.2
    have hcs : HasDerivAt (fun s : ℝ ↦ u + s • X) X 0 :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const X).const_add u).congr_deriv (one_smul ℝ X)
    have h1 : HasDerivAt (fun s : ℝ ↦ F (u + s • X)) (tangentCoordChange 𝓘(ℝ, E)
        (expMap (E := E) q u) q (expMap (E := E) q u) (dExp q u X)) 0 :=
      hasDerivAt_chartCurve_of_hasMFDerivAt'' (x₀ := q)
        (show expMap (E := E) q (u + (0 : ℝ) • X) = expMap (E := E) q u by rw [zero_smul, add_zero])
        (hasMFDerivAt_expMap_comp hu.1 (show u + (0 : ℝ) • X = u by rw [zero_smul, add_zero]) hcs)
        hz
    have h2 : HasDerivAt (fun s : ℝ ↦ F (u + s • X)) (fderiv ℝ F u X) 0 := by
      have := ((hFd u hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hcs (by rw [zero_smul, add_zero])
      exact this
    have h3 := h2.unique h1
    rw [h3]
    exact (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) (expMap (E := E) q u)) _ _
      (dExp q u X)).symm.trans (inner_eq_chartMetric hz _ _)
  have hF0 : F 0 = extChartAt 𝓘(ℝ, E) q q := by
    show extChartAt 𝓘(ℝ, E) q (expMap (E := E) q (0 : E)) = _
    rw [hexp0]
  have hy0 : F 0 ∈ (extChartAt 𝓘(ℝ, E) q).target := by
    rw [hF0]
    exact mem_extChartAt_target q
  have hGF : ContinuousAt (fun u ↦ G (F u)) 0 :=
    (contDiffAt_chartMetric hy0).continuousAt.comp (hFd 0 h0Ω).continuousAt
  have hDF : ContinuousAt (fderiv ℝ F) 0 :=
    ((hFd 0 h0Ω).fderiv_right (m := 1) (by simp)).continuousAt
  have hD0 : fderiv ℝ F 0 = ContinuousLinearMap.id ℝ E := (hasFDerivAt_expChart_zero q).fderiv
  set G₀ := G (F 0) with hG₀
  have hG₀X : ∀ X : E, G₀ X X = @norm (TangentSpace 𝓘(ℝ, E) q) _ X ^ 2 := fun X ↦ by
    rw [hG₀, hF0]
    exact (inner_eq_chartMetric_self q X X).symm.trans
      (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) q) _ _ X)
  obtain ⟨K, hK, hKX⟩ := exists_norm_le_norm_tangentSpace (E := E) q
  set ε := 2 * η / K ^ 2 with hε
  have hεpos : 0 < ε := by positivity
  set ε₁ := ε / 8 with hε₁
  set ε₂ := min 1 (ε / (6 * (‖G₀‖ + 1))) with hε₂
  have hε₂pos : 0 < ε₂ := lt_min one_pos (by positivity)
  have hev1 : ∀ᶠ u in 𝓝 (0 : E), dist (G (F u)) G₀ < ε₁ :=
    hGF.eventually (ball_mem_nhds _ (by positivity))
  have hev2 : ∀ᶠ u in 𝓝 (0 : E), dist (fderiv ℝ F u) (fderiv ℝ F 0) < ε₂ :=
    hDF.eventually (ball_mem_nhds _ hε₂pos)
  filter_upwards [hev1, hev2, hΩo.mem_nhds h0Ω] with u hu1 hu2 hu
  refine ⟨hu.1, fun X ↦ ?_⟩
  have hu1' : dist (G (F u)) G₀ < ε₁ := hu1
  have hu2' : dist (fderiv ℝ F u) (fderiv ℝ F 0) < ε₂ := hu2
  rw [dist_eq_norm] at hu1' hu2'
  rw [hD0] at hu2'
  set A := fderiv ℝ F u with hAdef
  have hD1 : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 1 := hu2'.le.trans (min_le_left _ _)
  have hD2 : ‖A - ContinuousLinearMap.id ℝ E‖ * (6 * (‖G₀‖ + 1)) ≤ ε := by
    have h := hu2'.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  have hA : ‖A‖ ≤ 2 := by
    have hAD : A = (A - ContinuousLinearMap.id ℝ E) + ContinuousLinearMap.id ℝ E := by
      rw [sub_add_cancel]
    calc ‖A‖ = ‖(A - ContinuousLinearMap.id ℝ E) + ContinuousLinearMap.id ℝ E‖ := by rw [← hAD]
      _ ≤ ‖A - ContinuousLinearMap.id ℝ E‖ + ‖ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hD1 ContinuousLinearMap.norm_id_le
      _ = 2 := by norm_num
  have hX := norm_nonneg X
  have hest := bilin_comp_sub_le (G (F u)) G₀ A X hA
  -- combine
  have hsq : ‖dExp q u X‖ ^ 2 ≤ ((1 + η) * @norm (TangentSpace 𝓘(ℝ, E) q) _ X) ^ 2 := by
    rw [hkey u hu X]
    have hXq := @norm_nonneg (TangentSpace 𝓘(ℝ, E) q) _ X
    have hKX2 : ‖X‖ ^ 2 ≤ K ^ 2 * @norm (TangentSpace 𝓘(ℝ, E) q) _ X ^ 2 := by
      have := pow_le_pow_left₀ hX (hKX X) 2
      rwa [mul_pow] at this
    have hG0 := norm_nonneg G₀
    have hDn := norm_nonneg (A - ContinuousLinearMap.id ℝ E)
    have h3 : 3 * ‖G₀‖ * ‖A - ContinuousLinearMap.id ℝ E‖ ≤ ε / 2 := by nlinarith
    have h4 : (4 * ‖G (F u) - G₀‖ + 3 * ‖G₀‖ * ‖A - ContinuousLinearMap.id ℝ E‖) * ‖X‖ ^ 2 ≤
        ε * ‖X‖ ^ 2 := by
      have : 4 * ‖G (F u) - G₀‖ ≤ ε / 2 := by rw [hε₁] at hu1'; linarith
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h5' : ε * ‖X‖ ^ 2 ≤ 2 * η * @norm (TangentSpace 𝓘(ℝ, E) q) _ X ^ 2 := by
      have hK2 : 0 < K ^ 2 := by positivity
      calc ε * ‖X‖ ^ 2 ≤ ε * (K ^ 2 * @norm (TangentSpace 𝓘(ℝ, E) q) _ X ^ 2) :=
            mul_le_mul_of_nonneg_left hKX2 hεpos.le
        _ = 2 * η * @norm (TangentSpace 𝓘(ℝ, E) q) _ X ^ 2 := by
            rw [hε]; field_simp
    have h5 : ε * ‖X‖ ^ 2 ≤ 2 * η * G₀ X X := by rw [hG₀X]; exact h5'
    have h6 : G (F u) (A X) (A X) ≤ (1 + 2 * η) * G₀ X X := by linarith
    rw [hG₀X] at h6
    calc G (F u) (A X) (A X) ≤ (1 + 2 * η) * @norm (TangentSpace 𝓘(ℝ, E) q) _ X ^ 2 := h6
      _ ≤ ((1 + η) * @norm (TangentSpace 𝓘(ℝ, E) q) _ X) ^ 2 := by
          nlinarith [sq_nonneg (η * @norm (TangentSpace 𝓘(ℝ, E) q) _ X)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (by linarith) (@norm_nonneg (TangentSpace 𝓘(ℝ, E) q) _ X)) two_ne_zero).mp hsq

/-! ### Lengths of radial segments -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
/-- A curve whose speed is at most `L` on `(a, b)` has length at most `L (b - a)`. -/
theorem pathELength_le_of_norm_le {γ : ℝ → M} {a b L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ ≤ L) :
    pathELength 𝓘(ℝ, E) γ a b ≤ ENNReal.ofReal (L * (b - a)) := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ₑ ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal L :=
        setLIntegral_mono' measurableSet_Ioo fun t ht ↦
          (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (h t ht))
    _ = ENNReal.ofReal (L * (b - a)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hL]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
lemma enorm_mfderiv_le_ofReal_norm {γ : ℝ → M} {t : ℝ} :
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ₑ = ENNReal.ofReal ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ :=
  (ofReal_norm _).symm

/-- The velocity of the radial curve, as an `mfderiv`. -/
lemma mfderiv_expMap_smul_apply {p : M} {v : E} {t : ℝ} (ht : t ∈ geodesicDomain p v) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ expMap (E := E) p (t • v : E)) t 1 = dExp p (t • v) v := by
  rw [(hasMFDerivAt_expMap_smul ht).mfderiv]
  exact one_smul ℝ (dExp p (t • v) v)

/-- **Radial segments**: `d(exp_p(s₁ v), exp_p(s₂ v)) ≤ ‖v‖ (s₂ - s₁)` for `s₁ ≤ s₂` in the
domain of `γ_{p,v}`. -/
theorem riemannianEDist_expMap_smul_le {p : M} {v : E} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (h₁ : s₁ ∈ geodesicDomain p v) (h₂ : s₂ ∈ geodesicDomain p v) :
    riemannianEDist 𝓘(ℝ, E) (expMap (E := E) p (s₁ • v : E)) (expMap (E := E) p (s₂ • v : E)) ≤
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v * (s₂ - s₁)) := by
  have hsub : Icc s₁ s₂ ⊆ geodesicDomain p v := (ordConnected_geodesicDomain p v).out h₁ h₂
  refine (riemannianEDist_le_pathELength
    (((contMDiffOn_expMap_smul_curve p v).mono hsub).of_le (by simp)) rfl rfl hs).trans ?_
  refine pathELength_le_of_norm_le (norm_nonneg _) fun t ht ↦ ?_
  have htD := hsub (Ioo_subset_Icc_self ht)
  rw [mfderiv_expMap_smul_apply htD]
  exact (norm_dExp_smul_self htD).le

/-! ### The corner lemma -/

/-- **Corner lemma** (first variation at a corner): if `θ₁, θ₂ ∈ T_qM` are unit vectors with
`‖θ₁ - θ₂‖ < 2` (equivalently `θ₂ ≠ -θ₁`), then `d(exp_q(a θ₁), exp_q(a θ₂)) < 2a` for all small
`a > 0`: a broken geodesic with a corner is not locally minimizing. -/
theorem exists_riemannianEDist_lt_two_mul (q : M) {θ₁ θ₂ : E}
    (hθ₁ : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ₁ = 1) (hθ₂ : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ₂ = 1)
    (h : @norm (TangentSpace 𝓘(ℝ, E) q) _ (θ₁ - θ₂) < 2) :
    ∃ a₀ > (0 : ℝ), ∀ a, 0 < a → a < a₀ →
      riemannianEDist 𝓘(ℝ, E) (expMap (E := E) q (a • θ₁ : E)) (expMap (E := E) q (a • θ₂ : E)) <
        ENNReal.ofReal (2 * a) := by
  set n := @norm (TangentSpace 𝓘(ℝ, E) q) _ (θ₁ - θ₂) with hn
  have hn0 : 0 ≤ n := @norm_nonneg (TangentSpace 𝓘(ℝ, E) q) _ _
  set η := (2 - n) / (2 * (n + 1)) with hη
  have hηpos : 0 < η := div_pos (by linarith) (by positivity)
  have hηn : (1 + η) * n < 2 := by
    rw [hη]
    have hn1 : 0 < 2 * (n + 1) := by positivity
    rw [← sub_pos]
    have : 2 - (1 + (2 - n) / (2 * (n + 1))) * n = (2 - n) * (n + 2) / (2 * (n + 1)) := by
      field_simp
      ring
    rw [this]
    exact div_pos (mul_pos (by linarith) (by linarith)) hn1
  have hev := eventually_norm_dExp_le (E := E) (M := M) q hηpos
  obtain ⟨δ, hδ, hball⟩ := (Metric.nhds_basis_ball (x := (0 : TangentSpace 𝓘(ℝ, E) q))).mem_iff.mp
    hev
  refine ⟨δ, hδ, fun a ha haδ ↦ ?_⟩
  set c : ℝ → E := fun s ↦ a • θ₁ + s • (a • (θ₂ - θ₁)) with hc
  have hcd : ∀ s, HasDerivAt c (a • (θ₂ - θ₁)) s := fun s ↦
    (((hasDerivAt_id' s).smul_const (a • (θ₂ - θ₁))).const_add (a • θ₁)).congr_deriv
      (one_smul ℝ _)
  have hcomb : ∀ s, c s = (a * (1 - s)) • θ₁ + (a * s) • θ₂ := fun s ↦ by
    simp only [hc, smul_sub, smul_smul, sub_smul, mul_sub, mul_one, mul_comm s a]
    abel
  have hcn : ∀ s ∈ Icc (0 : ℝ) 1, @norm (TangentSpace 𝓘(ℝ, E) q) _ (c s) ≤ a := by
    intro s hs
    have h1 := norm_smul_add_smul_le (F := TangentSpace 𝓘(ℝ, E) q) θ₁ θ₂ (a * (1 - s)) (a * s)
    rw [hθ₁, hθ₂, abs_of_nonneg (mul_nonneg ha.le (by linarith [hs.2])),
      abs_of_nonneg (mul_nonneg ha.le hs.1)] at h1
    calc @norm (TangentSpace 𝓘(ℝ, E) q) _ (c s) = _ := congrArg _ (hcomb s)
      _ ≤ _ := h1
      _ = a := by ring
  have hcb : ∀ s ∈ Icc (0 : ℝ) 1, (⟨q, c s⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M ∧
      ∀ X : E, ‖dExp q (c s) X‖ ≤ (1 + η) * @norm (TangentSpace 𝓘(ℝ, E) q) _ X := by
    intro s hs
    refine hball ?_
    show @dist (TangentSpace 𝓘(ℝ, E) q) _ (c s) 0 < δ
    have h1 : @dist (TangentSpace 𝓘(ℝ, E) q) _ (c s) 0 = @norm (TangentSpace 𝓘(ℝ, E) q) _ (c s) :=
      dist_zero_right _
    exact (h1.trans_le (hcn s hs)).trans_lt haδ
  set γ : ℝ → M := fun s ↦ expMap (E := E) q (c s) with hγ
  have hγd : ∀ s ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (dExp q (c s) (a • (θ₂ - θ₁)))) := fun s hs ↦
    hasMFDerivAt_expMap_comp (hcb s hs).1 rfl (hcd s)
  have hγs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) := by
    intro s hs
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (fun v : E ↦ expMap (E := E) q v) (c s) :=
      (contMDiffAt_expMap_fiber (hcb s hs).1).of_le (by simp)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c s :=
      contMDiffAt_iff_contDiffAt.mpr
        (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    exact (h1.comp s h2).contMDiffWithinAt
  have hlen : pathELength 𝓘(ℝ, E) γ 0 1 ≤ ENNReal.ofReal ((1 + η) * (a * n) * (1 - 0)) := by
    refine pathELength_le_of_norm_le (by positivity) fun s hs ↦ ?_
    have hsI := Ioo_subset_Icc_self hs
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1 = dExp q (c s) (a • (θ₂ - θ₁)) := by
      rw [(hγd s hsI).mfderiv]
      exact one_smul ℝ _
    rw [hm]
    have hn' : @norm (TangentSpace 𝓘(ℝ, E) q) _ (a • (θ₂ - θ₁)) = a * n := by
      have e1 := norm_smul (α := ℝ) (β := TangentSpace 𝓘(ℝ, E) q) a (θ₂ - θ₁)
      have e2 := norm_sub_rev (E := TangentSpace 𝓘(ℝ, E) q) θ₂ θ₁
      rw [Real.norm_eq_abs, abs_of_pos ha] at e1
      exact e1.trans (congrArg (a * ·) e2)
    calc ‖dExp q (c s) (a • (θ₂ - θ₁))‖ ≤ (1 + η) * @norm (TangentSpace 𝓘(ℝ, E) q) _
          (a • (θ₂ - θ₁)) := (hcb s hsI).2 _
      _ = (1 + η) * (a * n) := by rw [hn']
  have hc0 : c 0 = a • θ₁ := by simp [hc]
  have hc1 : c 1 = a • θ₂ := by simp only [hc, one_smul, smul_sub]; abel
  have hd := riemannianEDist_le_pathELength hγs rfl rfl zero_le_one
  have hγ0 : γ 0 = expMap (E := E) q (a • θ₁ : E) := congrArg (expMap (E := E) q) hc0
  have hγ1 : γ 1 = expMap (E := E) q (a • θ₂ : E) := congrArg (expMap (E := E) q) hc1
  rw [← hγ0, ← hγ1]
  refine (hd.trans hlen).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
  nlinarith

/-- **No corners on minimizing broken geodesics**: if `θ₁, θ₂ ∈ T_qM` are unit vectors and
`d(exp_q(a θ₁), exp_q(a θ₂)) ≥ 2a` for all small `a > 0`, then `θ₂ = -θ₁`. -/
theorem eq_neg_of_forall_le_riemannianEDist (q : M) {θ₁ θ₂ : E}
    (hθ₁ : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ₁ = 1) (hθ₂ : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ₂ = 1)
    (h : ∃ a₀ > (0 : ℝ), ∀ a, 0 < a → a < a₀ → ENNReal.ofReal (2 * a) ≤
      riemannianEDist 𝓘(ℝ, E) (expMap (E := E) q (a • θ₁ : E)) (expMap (E := E) q (a • θ₂ : E))) :
    θ₂ = -θ₁ := by
  obtain ⟨a₀, ha₀, h⟩ := h
  refine eq_neg_of_norm_sub_eq_two (F := TangentSpace 𝓘(ℝ, E) q) hθ₁ hθ₂ fun hlt ↦ ?_
  obtain ⟨a₁, ha₁, h'⟩ := exists_riemannianEDist_lt_two_mul q hθ₁ hθ₂ hlt
  set a := min a₀ a₁ / 2 with ha
  have hapos : 0 < a := by positivity
  have h1 : a < a₀ := by have := min_le_left a₀ a₁; linarith
  have h2 : a < a₁ := by have := min_le_right a₀ a₁; linarith
  exact absurd (h a hapos h1) (not_le.mpr (h' a hapos h2))

end IntermediateCurvature
