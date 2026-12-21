module

public import IntermediateCurvature.Geometry.JacobiExp
public import IntermediateCurvature.Geometry.JacobiAlgebra

/-!
# Bishop–Gromov comparison along a radial geodesic

Let `M` be a Hausdorff Riemannian manifold modelled on `𝓘(ℝ, E)`, `finrank E = m + 1`, `m > 0`,
`p : M`, `θ ∈ T_pM` a unit vector and `w : Fin m → T_pM` an orthonormal basis of `θ^⊥`. Along
`γ(t) = exp_p(t θ)` the Jacobi fields `J_i(t) = D exp_p(tθ)[t w_i]` have Gram matrix
`jacobiGram p θ w t` (`G_ij = g(J_i, J_j)`), and the **polar volume density** is
`jacobiDensity p θ w t = √det G(t)`; it equals `t^m · |det D exp_p(tθ)|` computed in orthonormal
bases (`jacobiGram_eq_smul`, `jacobiDensity_eq`: `G = t² Ĝ` with `Ĝ_ij = g(D exp_p(tθ) w_i, D exp_p(tθ) w_j)`,
the Gram matrix of the images of the orthonormal frame `w`; `D exp_p(tθ) θ = γ'` is a unit vector
orthogonal to them by the Gauss lemma).

Main results (the curvature is `curvTensor` = `riemannCurvature`, Ricci is
`AlgCurvatureTensor.ricci`; `sn κ` from `ModelSpace.lean`): if `[0, T)` lies in the domain of `γ`,
`det G > 0` on `(0, T)` (no conjugate points) and `Ric(γ', γ') ≥ m κ` on `(0, T)`, then

* **`antitoneOn_jacobiDensity_div_sn_pow`**: `t ↦ √det G(t) / sn_κ(t)^m` is nonincreasing on
  `(0, T)`;
* **`jacobiDensity_le_sn_pow`**: `√det G(t) ≤ sn_κ(t)^m` on `(0, T)`.

Route (frame-free): `u = ½ tr(G⁻¹ G')`
satisfies the scalar Riccati inequality `u' + u²/m + m κ ≤ 0` (`JacobiExp.jacobi_local` + the
pointwise algebra `riccati_pointwise`), `(√det G)' = √det G · u`, and at `t → 0⁺`:
`√det G → 0`, `t u → m`, `√det G / t^m → 1` (smoothness of `Ĝ` at `0` in the chart at `p`,
`Ĝ(0) = 1`); the scalar comparison `riccati_comparison` / `le_sn_pow_of_riccati` concludes.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M]

local instance instNACGBilinJR : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinJR : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### The exponential map in a chart -/

section ChartExp

lemma contDiffAt_chart_expMap {p x₀ : M} {v : E}
    (hv : (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M)
    (hx : expMap (E := E) p v ∈ (chartAt E x₀).source) :
    ContDiffAt ℝ ∞ (fun u : E ↦ extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p u)) v := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun u : E ↦ expMap (E := E) p u) v :=
    contMDiffAt_expMap_fiber hv
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀) (expMap (E := E) p v) :=
    contMDiffAt_extChartAt' hx
  exact contMDiffAt_iff_contDiffAt.mp (h2.comp v h1)

/-- The derivative of `φ_{x₀} ∘ exp_p` is the coordinate expression of `D exp_p`. -/
lemma fderiv_chart_expMap {p x₀ : M} {v : E}
    (hv : (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M)
    (hx : expMap (E := E) p v ∈ (chartAt E x₀).source) (w : E) :
    fderiv ℝ (fun u : E ↦ extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) p u)) v w =
      tangentCoordChange 𝓘(ℝ, E) (expMap (E := E) p v) x₀ (expMap (E := E) p v)
        (dExp p v w) := by
  have h1 := hasDerivAt_along_line (d := w)
    (((contDiffAt_chart_expMap hv hx).differentiableAt (by simp)).hasFDerivAt)
  have h2 := hasDerivAt_chartCurve_of_hasMFDerivAt'' (x₀ := x₀)
    (γ := fun τ : ℝ ↦ expMap (E := E) p (v + τ • w)) (z := expMap (E := E) p v) (by simp)
    (hasMFDerivAt_expMap_comp hv (show v + (0 : ℝ) • w = v by rw [zero_smul, add_zero])
      (hasDerivAt_affine v w)) hx
  exact h1.unique h2

end ChartExp

/-! ### Gram matrices -/

section Gram

variable {m : ℕ}

/-- `Ĝ_ab(t) = g(D exp_p(tθ)[a], D exp_p(tθ)[b])`. -/
def jacobiGramUnitEntry (p : M) (θ a b : E) (t : ℝ) : ℝ :=
  @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))) _ (dExp p (t • θ : E) a)
    (dExp p (t • θ : E) b)

/-- The Gram matrix `G_ij(t) = g(J_{w_i}(t), J_{w_j}(t))` of the Jacobi fields
`J_w(t) = D exp_p(tθ)[t w]`. -/
def jacobiGram (p : M) (θ : E) (w : Fin m → E) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j ↦ jacobiGramEntry (E := E) p θ (w i) (w j) t

/-- `Ĝ_ij(t) = g(D exp_p(tθ)[w_i], D exp_p(tθ)[w_j])`. -/
def jacobiGramUnit (p : M) (θ : E) (w : Fin m → E) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j ↦ jacobiGramUnitEntry (E := E) p θ (w i) (w j) t

/-- The **polar volume density** `√det G(t)` along the radial geodesic `t ↦ exp_p(tθ)`. -/
def jacobiDensity (p : M) (θ : E) (w : Fin m → E) (t : ℝ) : ℝ :=
  √(jacobiGram (E := E) p θ w t).det

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] in
lemma jacobiGramEntry_eq (p : M) (θ a b : E) (t : ℝ) :
    jacobiGramEntry (E := E) p θ a b t = t ^ 2 * jacobiGramUnitEntry (E := E) p θ a b t := by
  have ha : dExp p (t • θ : E) (t • a) = t • dExp p (t • θ : E) a := map_smul _ _ _
  have hb : dExp p (t • θ : E) (t • b) = t • dExp p (t • θ : E) b := map_smul _ _ _
  simp only [jacobiGramEntry, jacobiGramUnitEntry, jacobiVec]
  rw [ha, hb, real_inner_smul_left, real_inner_smul_right]
  ring

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] in
lemma jacobiGram_eq_smul (p : M) (θ : E) (w : Fin m → E) (t : ℝ) :
    jacobiGram (E := E) p θ w t = (t ^ 2) • jacobiGramUnit (E := E) p θ w t := by
  ext i j
  simp [jacobiGram, jacobiGramUnit, jacobiGramEntry_eq]

/-- `Ĝ(0) = (g_p(w_i, w_j))`. -/
lemma jacobiGramUnitEntry_zero (p : M) (θ a b : E) :
    jacobiGramUnitEntry (E := E) p θ a b 0 = @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a b := by
  have h0 : ((0 : ℝ) • θ : E) = 0 := zero_smul ℝ θ
  have key : ∀ u : E, u = 0 →
      @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p u)) _ (dExp p u a) (dExp p u b) =
        @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ a b := by
    rintro u rfl
    have h1 : dExp p (0 : E) = ContinuousLinearMap.id ℝ E := mfderiv_expMap_zero p
    rw [h1]
    exact inner_tangentSpace_eq_of_eq (expMap_zero p) a b
  exact key _ h0

/-- `Ĝ_ab` is smooth at `t = 0` (computed in the chart at `p`). -/
theorem contDiffAt_jacobiGramUnitEntry (p : M) (θ a b : E) :
    ContDiffAt ℝ ∞ (jacobiGramUnitEntry (E := E) p θ a b) 0 := by
  set f : E → E := fun u : E ↦ extChartAt 𝓘(ℝ, E) p (expMap (E := E) p u) with hf
  set Ω : Set E := {u : E | (⟨p, u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M} ∩
    (fun u : E ↦ expMap (E := E) p u) ⁻¹' (chartAt E p).source with hΩ
  have hΩo : IsOpen Ω := (contMDiffOn_expMap_fiber p).continuousOn.isOpen_inter_preimage
    (isOpen_expDomain_fiber p) (chartAt E p).open_source
  have hl : Continuous fun t : ℝ ↦ (t • θ : E) := continuous_id.smul continuous_const
  have h0Ω : ((0 : ℝ) • θ : E) ∈ Ω := by
    rw [zero_smul]
    refine ⟨zero_mem_expDomain p, ?_⟩
    show expMap (E := E) p (0 : TangentSpace 𝓘(ℝ, E) p) ∈ (chartAt E p).source
    rw [expMap_zero]; exact mem_chart_source E p
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (t • θ : E) ∈ Ω :=
    hl.continuousAt.preimage_mem_nhds (hΩo.mem_nhds h0Ω)
  have hloc : jacobiGramUnitEntry (E := E) p θ a b =ᶠ[𝓝 0] fun t ↦
      chartMetric p (f (t • θ)) (fderiv ℝ f (t • θ) a) (fderiv ℝ f (t • θ) b) := by
    filter_upwards [hev] with t ht
    rw [fderiv_chart_expMap ht.1 ht.2, fderiv_chart_expMap ht.1 ht.2]
    exact inner_eq_chartMetric ht.2 _ _
  refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
  have hfs : ContDiffAt ℝ ∞ f ((0 : ℝ) • θ) := contDiffAt_chart_expMap h0Ω.1 h0Ω.2
  have hls : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t • θ : E)) 0 :=
    (contDiff_id.smul contDiff_const).contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun t : ℝ ↦ f (t • θ)) 0 :=
    ContDiffAt.comp (g := f) (f := fun t : ℝ ↦ (t • θ : E)) (0 : ℝ) hfs hls
  have hy : f ((0 : ℝ) • θ) ∈ (extChartAt 𝓘(ℝ, E) p).target :=
    (extChartAt 𝓘(ℝ, E) p).map_source (by rw [extChartAt_source]; exact h0Ω.2)
  have hG : ContDiffAt ℝ ∞ (fun t : ℝ ↦ chartMetric p (f (t • θ))) 0 :=
    ContDiffAt.comp (g := chartMetric p) (f := fun t : ℝ ↦ f (t • θ)) (0 : ℝ)
      (contDiffAt_chartMetric hy) hc
  have hD : ContDiffAt ℝ ∞ (fun t : ℝ ↦ fderiv ℝ f (t • θ)) 0 :=
    ContDiffAt.comp (g := fderiv ℝ f) (f := fun t : ℝ ↦ (t • θ : E)) (0 : ℝ)
      (hfs.fderiv_right (m := ∞) (by simp)) hls
  exact (hG.clm_apply (hD.clm_apply contDiffAt_const)).clm_apply
    (hD.clm_apply contDiffAt_const)

end Gram

/-! ### The Riccati data along the radial geodesic -/

section Riccati

variable {m : ℕ} {p : M} {θ : E} {w : Fin m → E}

/-- The derivative `G'(t)` of the Gram matrix of the Jacobi fields (entrywise). -/
def jacobiGramDeriv (p : M) (θ : E) (w : Fin m → E) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j ↦ deriv (jacobiGramEntry (E := E) p θ (w i) (w j)) t

/-- `u(t) = ½ tr(G(t)⁻¹ G'(t)) = (log √det G)'(t)`, the mean curvature of the geodesic sphere. -/
def jacobiMeanCurv (p : M) (θ : E) (w : Fin m → E) (t : ℝ) : ℝ :=
  1 / 2 * ((jacobiGram (E := E) p θ w t)⁻¹ * jacobiGramDeriv (E := E) p θ w t).trace

/-- The matrix `G''(t)` predicted by the Jacobi equation. -/
def jacobiGramDeriv2 (p : M) (θ : E) (w : Fin m → E) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j ↦
    -@inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))) _
        (curvTensor (expMap (E := E) p (t • θ : E)) (jacobiVec (E := E) p θ (w i) t)
          (radialVel (E := E) p θ t) (radialVel (E := E) p θ t)) (jacobiVec (E := E) p θ (w j) t) +
      2 * @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))) _
        (jacobiCovDeriv (E := E) p θ (w i) t) (jacobiCovDeriv (E := E) p θ (w j) t) -
      @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))) _
        (jacobiVec (E := E) p θ (w i) t)
        (curvTensor (expMap (E := E) p (t • θ : E)) (jacobiVec (E := E) p θ (w j) t)
          (radialVel (E := E) p θ t) (radialVel (E := E) p θ t))

/-- The derivative of `u`: `u' = ½ tr(-G⁻¹ G' G⁻¹ G' + G⁻¹ G'')`. -/
def jacobiMeanCurvDeriv (p : M) (θ : E) (w : Fin m → E) (t : ℝ) : ℝ :=
  1 / 2 * ((-((jacobiGram (E := E) p θ w t)⁻¹ * jacobiGramDeriv (E := E) p θ w t *
      (jacobiGram (E := E) p θ w t)⁻¹)) * jacobiGramDeriv (E := E) p θ w t +
    (jacobiGram (E := E) p θ w t)⁻¹ * jacobiGramDeriv2 (E := E) p θ w t).trace

lemma hasDerivAt_jacobiGram {t : ℝ} (ht : t ∈ geodesicDomain p θ) (i j : Fin m) :
    HasDerivAt (fun s ↦ jacobiGram (E := E) p θ w s i j) (jacobiGramDeriv (E := E) p θ w t i j)
      t := by
  have h := (jacobi_local (E := E) ht (w i) (w j)).1
  show HasDerivAt (jacobiGramEntry (E := E) p θ (w i) (w j))
    (deriv (jacobiGramEntry (E := E) p θ (w i) (w j)) t) t
  exact h.differentiableAt.hasDerivAt

lemma jacobiGramDeriv_apply {t : ℝ} (ht : t ∈ geodesicDomain p θ) (i j : Fin m) :
    jacobiGramDeriv (E := E) p θ w t i j =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))) _
          (jacobiCovDeriv (E := E) p θ (w i) t) (jacobiVec (E := E) p θ (w j) t) +
        @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))) _
          (jacobiVec (E := E) p θ (w i) t) (jacobiCovDeriv (E := E) p θ (w j) t) :=
  (jacobi_local (E := E) ht (w i) (w j)).1.deriv

lemma hasDerivAt_jacobiGramDeriv {t : ℝ} (ht : t ∈ geodesicDomain p θ) (i j : Fin m) :
    HasDerivAt (fun s ↦ jacobiGramDeriv (E := E) p θ w s i j)
      (jacobiGramDeriv2 (E := E) p θ w t i j) t :=
  (jacobi_local (E := E) ht (w i) (w j)).2.1

/-- `(√det G)' = √det G · u` where `det G > 0`. -/
theorem hasDerivAt_jacobiDensity {t : ℝ} (ht : t ∈ geodesicDomain p θ)
    (hdet : 0 < (jacobiGram (E := E) p θ w t).det) :
    HasDerivAt (jacobiDensity (E := E) p θ w)
      (jacobiDensity (E := E) p θ w t * jacobiMeanCurv (E := E) p θ w t) t := by
  have hd := hasDerivAt_det_of_isUnit (A := jacobiGram (E := E) p θ w)
    (hasDerivAt_jacobiGram ht) (isUnit_iff_ne_zero.mpr hdet.ne')
  have hs := hd.sqrt hdet.ne'
  refine hs.congr_deriv ?_
  have hsq := Real.mul_self_sqrt hdet.le
  have hpos : 0 < √(jacobiGram (E := E) p θ w t).det := Real.sqrt_pos.mpr hdet
  simp only [jacobiDensity, jacobiMeanCurv]
  rw [div_eq_iff (by positivity)]
  linear_combination
    (-((jacobiGram (E := E) p θ w t)⁻¹ * jacobiGramDeriv (E := E) p θ w t).trace) * hsq

/-- `u' = jacobiMeanCurvDeriv`. -/
theorem hasDerivAt_jacobiMeanCurv {t : ℝ} (ht : t ∈ geodesicDomain p θ)
    (hdet : (jacobiGram (E := E) p θ w t).det ≠ 0) :
    HasDerivAt (jacobiMeanCurv (E := E) p θ w) (jacobiMeanCurvDeriv (E := E) p θ w t) t := by
  have hinv := hasDerivAt_matrix_inv (A := jacobiGram (E := E) p θ w)
    (hasDerivAt_jacobiGram ht) hdet
  have hmul := hasDerivAt_matrix_mul hinv (hasDerivAt_jacobiGramDeriv (w := w) ht)
  exact (hasDerivAt_matrix_trace hmul).const_mul (1 / 2)

/-- **The Riccati inequality** `u' + u² / m + Ric(γ', γ') ≤ 0` at `t ≠ 0` with `det G(t) ≠ 0`,
for a unit `θ` and `w` orthogonal to `θ` (`finrank E = m + 1`). -/
theorem jacobiMeanCurv_riccati (hm : 0 < m) (hdim : Module.finrank ℝ E = m + 1)
    (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0)
    {t : ℝ} (ht : t ∈ geodesicDomain p θ) (ht0 : t ≠ 0)
    (hdet : (jacobiGram (E := E) p θ w t).det ≠ 0) :
    jacobiMeanCurvDeriv (E := E) p θ w t + jacobiMeanCurv (E := E) p θ w t ^ 2 / m +
      (curvTensor (expMap (E := E) p (t • θ : E))).ricci (radialVel (E := E) p θ t)
        (radialVel (E := E) p θ t) ≤ 0 := by
  set x := expMap (E := E) p (t • θ : E) with hx
  set e : TangentSpace 𝓘(ℝ, E) x := radialVel (E := E) p θ t with he_def
  set J : Fin m → TangentSpace 𝓘(ℝ, E) x := fun i ↦ jacobiVec (E := E) p θ (w i) t with hJ
  set W : Fin m → TangentSpace 𝓘(ℝ, E) x := fun i ↦ jacobiCovDeriv (E := E) p θ (w i) t
    with hW
  have hloc := fun i j ↦ jacobi_local (E := E) ht (w i) (w j)
  -- the velocity is a unit vector
  have he : ‖e‖ = 1 := by
    have h1 := inner_dExp_smul_self (E := E) ht
    rw [hθ] at h1
    have h3 : ‖e‖ ^ 2 = 1 := by
      rw [← @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) x) _ _ e]
      exact h1
    rw [← Real.sqrt_sq (norm_nonneg e), h3, Real.sqrt_one]
  -- the Jacobi fields are orthogonal to the velocity (Gauss lemma)
  have hJe : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (J i) e = 0 := by
    intro i
    have hv : (⟨p, t • θ⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M :=
      smul_mem_expDomain_iff.mpr ht
    have hg := inner_dExp_gauss hv (t • w i)
    have hl : dExp p (t • θ : E) (t • θ) = t • dExp p (t • θ : E) θ := map_smul _ _ _
    rw [hl, real_inner_smul_left] at hg
    have hr : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (t • θ) (t • w i) =
        t * (t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i)) := by
      rw [inner_eq_chartMetric_self, inner_eq_chartMetric_self, map_smul, map_smul]
      simp only [smul_apply, smul_eq_mul]
    rw [hr, hwθ, mul_zero, mul_zero] at hg
    rw [real_inner_comm]
    exact (mul_eq_zero.mp hg).resolve_left ht0
  have hWe : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (W i) e = 0 := fun i ↦ by
    rw [real_inner_comm]
    exact (hloc i i).2.2.2.trans (hwθ i)
  have hsym : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (W i) (J j) =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (J i) (W j) := fun i j ↦ (hloc i j).2.2.1
  have hgram : jacobiGram (E := E) p θ w t = gram ℝ J := by
    ext i j; rfl
  have hG1 : jacobiGramDeriv (E := E) p θ w t = of fun i j ↦
      @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (W i) (J j) +
        @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (J i) (W j) := by
    ext i j; exact jacobiGramDeriv_apply ht i j
  have hdet' : (gram ℝ J).det ≠ 0 := hgram ▸ hdet
  have key := riccati_pointwise (V := TangentSpace 𝓘(ℝ, E) x) hm hdim (curvTensor x) he J W
    hJe hWe hdet' hsym
  have htr : ∀ A B C : Matrix (Fin m) (Fin m) ℝ,
      (-(A * B * A) * B + A * C).trace = (A * C).trace - (A * B * (A * B)).trace := by
    intro A B C
    rw [trace_add, Matrix.neg_mul, trace_neg]
    simp only [Matrix.mul_assoc]
    ring
  simp only [jacobiMeanCurvDeriv, jacobiMeanCurv]
  rw [htr, hgram, hG1, mul_sub]
  exact key

end Riccati

/-! ### Behaviour at `t → 0⁺` -/

section Limits

variable {m : ℕ} {p : M} {θ : E} {w : Fin m → E}

lemma jacobiGramUnit_zero
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0) :
    jacobiGramUnit (E := E) p θ w 0 = 1 := by
  ext i j
  rw [jacobiGramUnit, of_apply, jacobiGramUnitEntry_zero, hw, Matrix.one_apply]

lemma continuousAt_jacobiGramUnit : ContinuousAt (jacobiGramUnit (E := E) p θ w) 0 :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (contDiffAt_jacobiGramUnitEntry p θ (w i) (w j)).continuousAt

lemma continuousAt_det_jacobiGramUnit :
    ContinuousAt (fun t ↦ (jacobiGramUnit (E := E) p θ w t).det) 0 :=
  (continuous_id.matrix_det).continuousAt.comp continuousAt_jacobiGramUnit

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] in
/-- `√det G(t) = t^m √det Ĝ(t)` for `t ≥ 0`. -/
lemma jacobiDensity_eq {t : ℝ} (ht : 0 ≤ t) :
    jacobiDensity (E := E) p θ w t = t ^ m * √(jacobiGramUnit (E := E) p θ w t).det := by
  rw [jacobiDensity, jacobiGram_eq_smul, det_smul, Fintype.card_fin,
    Real.sqrt_mul (pow_nonneg (sq_nonneg t) m), ← pow_mul, mul_comm 2 m, pow_mul,
    Real.sqrt_sq (pow_nonneg ht m)]

lemma tendsto_jacobiDensity (hm : 0 < m) :
    Tendsto (jacobiDensity (E := E) p θ w) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t ↦ t ^ m * √(jacobiGramUnit (E := E) p θ w t).det) 0 :=
    (continuousAt_id.pow m).mul (Real.continuous_sqrt.continuousAt.comp
      continuousAt_det_jacobiGramUnit)
  have h0 : (0 : ℝ) ^ m * √(jacobiGramUnit (E := E) p θ w 0).det = 0 := by
    simp [zero_pow hm.ne']
  have h := hc.tendsto
  rw [h0] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (jacobiDensity_eq (le_of_lt ht)).symm

lemma tendsto_jacobiDensity_div_pow
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0) :
    Tendsto (fun t ↦ jacobiDensity (E := E) p θ w t / t ^ m) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun t ↦ √(jacobiGramUnit (E := E) p θ w t).det) 0 :=
    Real.continuous_sqrt.continuousAt.comp continuousAt_det_jacobiGramUnit
  have h0 : √(jacobiGramUnit (E := E) p θ w 0).det = 1 := by
    simp [jacobiGramUnit_zero hw]
  have h := hc.tendsto
  rw [h0] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htp : (0 : ℝ) < t := ht
  rw [jacobiDensity_eq htp.le, mul_div_cancel_left₀ _ (pow_ne_zero m htp.ne')]

/-- Inverse of a scalar multiple. -/
lemma inv_smul_matrix {A : Matrix (Fin m) (Fin m) ℝ} {c : ℝ} (hc : c ≠ 0) (hA : A.det ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)]

/-- `t u(t) → m` as `t → 0⁺`. -/
lemma tendsto_mul_jacobiMeanCurv
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0) :
    Tendsto (fun t ↦ t * jacobiMeanCurv (E := E) p θ w t) (𝓝[>] 0) (𝓝 m) := by
  set Ĝ := jacobiGramUnit (E := E) p θ w with hĜ
  -- derivatives of the entries of `Ĝ` near `0`
  have hC : ∀ i j, ∃ f' : ℝ → ℝ →L[ℝ] ℝ, (∃ u ∈ 𝓝 (0 : ℝ), ∀ x ∈ u,
      HasFDerivAt (jacobiGramUnitEntry (E := E) p θ (w i) (w j)) (f' x) x) ∧
      ContDiffAt ℝ 0 f' 0 := fun i j ↦
    contDiffAt_succ_iff_hasFDerivAt.mp
      ((contDiffAt_jacobiGramUnitEntry p θ (w i) (w j)).of_le (by simp))
  choose F hF using hC
  set D : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦ of fun i j ↦ F i j t 1 with hD
  have hDc : ContinuousAt D 0 :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      ((hF i j).2.continuousAt).clm_apply continuousAt_const
  have hderiv : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j,
      HasDerivAt (jacobiGramUnitEntry (E := E) p θ (w i) (w j)) (D t i j) t := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    obtain ⟨u, hu, h⟩ := (hF i j).1
    filter_upwards [hu] with x hx
    exact (h x hx).hasDerivAt
  have hĜ0 : Ĝ 0 = 1 := jacobiGramUnit_zero hw
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (Ĝ t).det ≠ 0 := by
    have h := continuousAt_det_jacobiGramUnit (E := E) (p := p) (θ := θ) (w := w)
    have h1 : (Ĝ 0).det ≠ 0 := by rw [hĜ0, det_one]; exact one_ne_zero
    exact h.eventually_ne h1
  -- the limit function
  set Ψ : ℝ → ℝ := fun t ↦ m + t / 2 * ((Ĝ t)⁻¹ * D t).trace with hΨ
  have hinv : ContinuousAt (fun t ↦ (Ĝ t)⁻¹) 0 := by
    have hr : ContinuousAt Ring.inverse (Ĝ 0).det := by
      rw [hĜ0, det_one, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    exact (continuousAt_matrix_inv (Ĝ 0) hr).comp continuousAt_jacobiGramUnit
  have hΨc : ContinuousAt Ψ 0 :=
    continuousAt_const.add ((continuousAt_id.div_const 2).mul
      ((continuous_id.matrix_trace).continuousAt.comp (hinv.mul hDc)))
  have hΨ0 : Ψ 0 = m := by simp [hΨ]
  have h := hΨc.tendsto
  rw [hΨ0] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hderiv, nhdsWithin_le_nhds hdet]
    with t ht hdt hdett
  have htp : (0 : ℝ) < t := ht
  -- `G' = 2t Ĝ + t² D`
  have hG' : jacobiGramDeriv (E := E) p θ w t = (2 * t) • Ĝ t + (t ^ 2) • D t := by
    ext i j
    have hfun : jacobiGramEntry (E := E) p θ (w i) (w j) =
        fun s ↦ s ^ 2 * jacobiGramUnitEntry (E := E) p θ (w i) (w j) s :=
      funext fun s ↦ jacobiGramEntry_eq p θ (w i) (w j) s
    have hd : HasDerivAt (fun s ↦ s ^ 2 * jacobiGramUnitEntry (E := E) p θ (w i) (w j) s)
        (2 * t * jacobiGramUnitEntry (E := E) p θ (w i) (w j) t + t ^ 2 * D t i j) t := by
      have := (hasDerivAt_pow 2 t).mul (hdt i j)
      convert this using 1
      push_cast
      ring
    rw [jacobiGramDeriv, of_apply, hfun, hd.deriv]
    simp [hĜ, jacobiGramUnit]
  have hGinv : (jacobiGram (E := E) p θ w t)⁻¹ = (t ^ 2)⁻¹ • (Ĝ t)⁻¹ := by
    rw [jacobiGram_eq_smul]
    exact inv_smul_matrix (pow_ne_zero 2 htp.ne') hdett
  have hII : ((Ĝ t)⁻¹ * Ĝ t).trace = m := by
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdett), trace_one, Fintype.card_fin]
  simp only [jacobiMeanCurv, hGinv, hG', Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
    trace_smul, trace_add, hII, smul_eq_mul, hΨ]
  field_simp

end Limits

/-! ### Main results -/

section Main

variable {m : ℕ} {p : M} {θ : E} {w : Fin m → E}

/-- **BG3 (Bishop–Gromov along a ray).** Let `finrank E = m + 1` with `m > 0`, `θ ∈ T_pM` a unit
vector, `w : Fin m → T_pM` orthonormal and orthogonal to `θ`, `[0, T)` in the domain of the
geodesic `γ(t) = exp_p(tθ)`, `det G > 0` on `(0, T)` (`G` the Gram matrix of the Jacobi fields
`D exp_p(tθ)[t w_i]`) and `Ric(γ', γ') ≥ m κ` on `(0, T)`. Then the polar volume density
`√det G(t)` divided by `sn_κ(t)^m` is nonincreasing on `(0, T)`, and `√det G(t) ≤ sn_κ(t)^m`
there; moreover `sn_κ > 0` on `(0, T)`. -/
theorem jacobiDensity_comparison (hm : 0 < m) (hdim : Module.finrank ℝ E = m + 1)
    (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1)
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0)
    {κ T : ℝ} (hT : ∀ t ∈ Ioo 0 T, t ∈ geodesicDomain p θ)
    (hdet : ∀ t ∈ Ioo 0 T, 0 < (jacobiGram (E := E) p θ w t).det)
    (hRic : ∀ t ∈ Ioo 0 T, (m : ℝ) * κ ≤
      (curvTensor (expMap (E := E) p (t • θ : E))).ricci (radialVel (E := E) p θ t)
        (radialVel (E := E) p θ t)) :
    (∀ t ∈ Ioo 0 T, 0 < sn κ t) ∧
      AntitoneOn (fun t ↦ jacobiDensity (E := E) p θ w t / sn κ t ^ m) (Ioo 0 T) ∧
      ∀ t ∈ Ioo 0 T, jacobiDensity (E := E) p θ w t ≤ sn κ t ^ m := by
  have hθ' : ∀ t ∈ Ioo 0 T, HasDerivAt (jacobiDensity (E := E) p θ w)
      (jacobiDensity (E := E) p θ w t * jacobiMeanCurv (E := E) p θ w t) t := fun t ht ↦
    hasDerivAt_jacobiDensity (hT t ht) (hdet t ht)
  have hu : ∀ t ∈ Ioo 0 T, HasDerivAt (jacobiMeanCurv (E := E) p θ w)
      (jacobiMeanCurvDeriv (E := E) p θ w t) t := fun t ht ↦
    hasDerivAt_jacobiMeanCurv (hT t ht) (hdet t ht).ne'
  have hric : ∀ t ∈ Ioo 0 T, jacobiMeanCurvDeriv (E := E) p θ w t +
      jacobiMeanCurv (E := E) p θ w t ^ 2 / m + m * κ ≤ 0 := fun t ht ↦ by
    have h := jacobiMeanCurv_riccati hm hdim hθ hwθ (hT t ht) ht.1.ne' (hdet t ht).ne'
    linarith [hRic t ht]
  have hpos : ∀ t ∈ Ioo 0 T, 0 < jacobiDensity (E := E) p θ w t := fun t ht ↦
    Real.sqrt_pos.mpr (hdet t ht)
  obtain ⟨hsn, hanti⟩ := riccati_comparison hm hθ' hu hric hpos (tendsto_jacobiDensity hm)
    (tendsto_mul_jacobiMeanCurv hw)
  exact ⟨hsn, hanti, le_sn_pow_of_riccati hm hθ' hu hric hpos (tendsto_jacobiDensity hm)
    (tendsto_mul_jacobiMeanCurv hw) (tendsto_jacobiDensity_div_pow hw)⟩

end Main

/-! ### The polar density is `t^m` times the Riemannian Jacobian of `exp_p` -/

section Jacobian

variable {m : ℕ} {p : M} {θ : E} {w : Fin m → E}

/-- Gauss lemma at `t ≠ 0`: `g(D exp_p(tθ)[θ], D exp_p(tθ)[v]) = g_p(θ, v)`. -/
lemma inner_dExp_radial {t : ℝ} (ht : t ∈ geodesicDomain p θ) (ht0 : t ≠ 0) (v : E) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))) _ (dExp p (t • θ : E) θ)
        (dExp p (t • θ : E) v) = @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ v := by
  have hv : (⟨p, t • θ⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M :=
    smul_mem_expDomain_iff.mpr ht
  have hg := inner_dExp_gauss hv v
  have hl : dExp p (t • θ : E) (t • θ) = t • dExp p (t • θ : E) θ := map_smul _ _ _
  rw [hl, real_inner_smul_left] at hg
  have hr : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (t • θ) v =
      t * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ v := by
    rw [inner_eq_chartMetric_self, inner_eq_chartMetric_self, map_smul]
    simp only [smul_apply, smul_eq_mul]
  rw [hr] at hg
  exact mul_left_cancel₀ ht0 hg

/-- **Riemannian Jacobian of `exp_p` along the ray.** For the orthonormal frame `(θ, w₁, …, w_m)`
of `T_pM`, the Gram matrix of its images under `D exp_p(tθ)` has determinant `det Ĝ(t)`; i.e.
`|det D exp_p(tθ)|` (in orthonormal bases) is `√det Ĝ(t)`. -/
theorem det_gram_dExp_frame (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0) {t : ℝ}
    (ht : t ∈ geodesicDomain p θ) (ht0 : t ≠ 0) :
    (gram ℝ (fun k : Fin (m + 1) ↦ (dExp p (t • θ : E) ((Fin.cons θ w : Fin (m + 1) → E) k) :
      TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))))).det =
      (jacobiGramUnit (E := E) p θ w t).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have h00 : gram ℝ (fun k : Fin (m + 1) ↦ (dExp p (t • θ : E) ((Fin.cons θ w : Fin (m + 1) → E) k) :
      TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E)))) 0 0 = 1 := by
    rw [gram_apply, Fin.cons_zero]
    exact (inner_dExp_smul_self (E := E) ht).trans hθ
  have h0j : ∀ j : Fin m, gram ℝ (fun k : Fin (m + 1) ↦ (dExp p (t • θ : E) ((Fin.cons θ w : Fin (m + 1) → E) k) :
      TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E)))) 0 j.succ = 0 := by
    intro j
    rw [gram_apply, Fin.cons_zero, Fin.cons_succ]
    exact (inner_dExp_radial ht ht0 (w j)).trans (hwθ j)
  simp only [h00, h0j, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, pow_zero, one_mul,
    Fin.val_zero, Fin.succAbove_zero]
  congr 1

/-- **The polar volume density is `t^m |det D exp_p(tθ)|`** (orthonormal bases):
`√det G(t) = t^m √det gram(D exp_p(tθ)(θ, w₁, …, w_m))` for `t > 0`. -/
theorem jacobiDensity_eq_jacobian (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0) {t : ℝ}
    (ht : t ∈ geodesicDomain p θ) (ht0 : 0 < t) :
    jacobiDensity (E := E) p θ w t = t ^ m *
      √(gram ℝ (fun k : Fin (m + 1) ↦ (dExp p (t • θ : E) ((Fin.cons θ w : Fin (m + 1) → E) k) :
        TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • θ : E))))).det := by
  rw [det_gram_dExp_frame hθ hwθ ht ht0.ne', jacobiDensity_eq ht0.le]

end Jacobian

end IntermediateCurvature
