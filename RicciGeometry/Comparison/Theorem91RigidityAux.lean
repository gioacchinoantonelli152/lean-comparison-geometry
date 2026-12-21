module

public import RicciGeometry.Comparison.LaplacianRigidity

/-!
# Auxiliary lemmas for the rigidity clause of Theorem 9.1

Lecture notes, Theorem 9.1 (p. 50), rigidity clause. Supporting results:

* `deriv_gram_eq_of_hess_eq`: if `∇²r(x)(J,J) = c (|J|² − ⟨∇r, J⟩²)` at `x = exp_p(t₀ θ) ∈ U_p ∖ {p}`
  for `J = J_b(t₀)`, `b ⊥ θ`, then `G_bb′(t₀) = 2 c G_bb(t₀)`;
* `jacobiGram_eq_of_gramDeriv_eq`: along a ray, `G′ = 2 (cs_κ/sn_κ) G` on `(0, T)`, with
  `sn_κ > 0` there, forces `G = sn_κ² · 1` (the tail of `jacobiGram_eq_of_meanCurv_eq`);
* `le_cutTime_of_ball_subset`: if `B_R(p) ∖ {p} ⊂ U_p`, then every unit `θ` has cut time `≥ R`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Ray rigidity from the Gram derivative**: if `G′ = 2 (cs_κ / sn_κ) G` and `sn_κ > 0` on
`(0, T)`, then `G = sn_κ² · 1` on `(0, T)`. -/
theorem jacobiGram_eq_of_gramDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [T2Space M] {m : ℕ} {p : M} {θ : E} {w : Fin m → E}
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0)
    {κ T : ℝ} (hT0 : 0 < T) (hT : ∀ t ∈ Ioo 0 T, t ∈ geodesicDomain p θ)
    (hsn : ∀ t ∈ Ioo 0 T, 0 < sn κ t)
    (hG' : ∀ t ∈ Ioo 0 T, ∀ i j, jacobiGramDeriv (E := E) p θ w t i j =
      2 * (cs κ t / sn κ t) * jacobiGram (E := E) p θ w t i j) :
    ∀ t ∈ Ioo 0 T, jacobiGram (E := E) p θ w t = (sn κ t ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  -- `G / sn²` is constant on `(0, T)`
  have hconstG : ∀ i j, ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T,
      jacobiGram (E := E) p θ w s i j / sn κ s ^ 2 =
        jacobiGram (E := E) p θ w t i j / sn κ t ^ 2 := by
    intro i j
    have hd : ∀ t ∈ Ioo 0 T, HasDerivAt
        (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) 0 t := by
      intro t ht
      have h1 := (hasDerivAt_jacobiGram (w := w) (hT t ht) i j).div
        ((hasDerivAt_sn κ t).pow 2) (pow_ne_zero 2 (hsn t ht).ne')
      refine h1.congr_deriv ?_
      have := hG' t ht i j
      have hsnt := (hsn t ht).ne'
      rw [this]
      simp only [Nat.cast_ofNat, Pi.pow_apply, Nat.reduceSub, pow_one]
      field_simp
      ring
    intro s hs t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hd t ht).deriv) hs ht
  -- the constant is `δ_ij`
  intro t ht
  ext i j
  have hlim : Tendsto (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) (𝓝[>] 0)
      (𝓝 ((1 : Matrix (Fin m) (Fin m) ℝ) i j)) := by
    have hc : Tendsto (fun s ↦ jacobiGramUnit (E := E) p θ w s i j) (𝓝[>] 0)
        (𝓝 ((1 : Matrix (Fin m) (Fin m) ℝ) i j)) := by
      have h0 := (continuousAt_pi.mp (continuousAt_pi.mp
        (continuousAt_jacobiGramUnit (E := E) (p := p) (θ := θ) (w := w)) i) j).tendsto
      rw [jacobiGramUnit_zero hw] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hsn' : Tendsto (fun s ↦ sn κ s / s) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_sn_div_self κ).mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) ↦ hx.ne')
    have := hc.div (hsn'.pow 2) (by simp)
    rw [one_pow, div_one] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T from hT0)] with s hs
    have hsn0 : sn κ s ≠ 0 := (hsn s hs).ne'
    have hs0 : s ≠ 0 := hs.1.ne'
    simp only [Pi.div_apply, jacobiGram_eq_smul, Matrix.smul_apply, smul_eq_mul, div_pow]
    field_simp
  have hevc : (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) =ᶠ[𝓝[>] 0]
      fun _ ↦ jacobiGram (E := E) p θ w t i j / sn κ t ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T from hT0)] with s hs
    exact hconstG i j s hs t ht
  have hconstlim := (tendsto_const_nhds.congr' hevc.symm : Tendsto
    (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) (𝓝[>] 0)
    (𝓝 (jacobiGram (E := E) p θ w t i j / sn κ t ^ 2)))
  have hval := tendsto_nhds_unique hconstlim hlim
  have hsnt := (hsn t ht).ne'
  rw [Matrix.smul_apply, smul_eq_mul]
  rw [div_eq_iff (pow_ne_zero 2 hsnt)] at hval
  rw [hval]
  ring

section Hessian

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- **Hessian equality gives the Gram equation.** Let `θ` be a unit vector, `t₀ > 0` with
`t₀ θ ∈ seg°(p)`, `x = exp_p(t₀ θ)` and `b ⊥ θ`. If
`⟨∇²r(x) z, z⟩ = c (|z|² − ⟨∇r(x), z⟩²)` for `z = J_b(t₀)`, then `G_bb′(t₀) = 2 c G_bb(t₀)`. -/
theorem deriv_gram_eq_of_hess_eq [CompleteSpace M] [ConnectedSpace M] {p : M} {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hmem : (t₀ • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p) {c : ℝ} {b : 𝔼 (m + 1)}
    (hθb : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ b = 0)
    {x : M} (hx : x = expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1)))
    {z : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x}
    (hz : (z : 𝔼 (m + 1)) = jacobiVec (E := 𝔼 (m + 1)) p θ b t₀)
    (hc : ⟪rhess (𝔼 (m + 1)) (distFn p) x z, z⟫ =
      c * (‖z‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, z⟫ ^ 2)) :
    deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b) t₀ =
      2 * c * jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b t₀ := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨V, w, hLI, heq, -, hwθ, hdet, -⟩ := localData_of_mem_segInt hθ ht₀ hmem
  have hdet₀ := hdet t₀ ⟨ht₀, le_rfl⟩
  subst hx
  have hgrad := (rgrad_distFn_expMap hθ ht₀ hmem).2
  have hhess : ⟪rhess (𝔼 (m + 1)) (distFn p) (expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1))) z, z⟫ =
      chartHess (E := 𝔼 (m + 1)) (localRadius p V) (expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1))) z z := by
    rw [rhess_congr hLI.contMDiffAt_two heq]
    exact inner_rhess_eq_chart hLI.contMDiffAt_two _ _
  have hHJJ : chartHess (E := 𝔼 (m + 1)) (localRadius p V) (expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1))) z z =
      1 / 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b) t₀ := by
    rw [hz]; exact hLI.chartHess_jacobi hdim hwθ hdet₀ b hθb
  have hPJ : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1)))) _
      (radialVel (E := 𝔼 (m + 1)) p θ t₀) z = 0 := by
    rw [hz]; exact hLI.inner_radialVel_jacobiVec hθb
  have hJJ : ‖z‖ ^ 2 = jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b t₀ := by
    rw [← real_inner_self_eq_norm_sq, hz]; rfl
  rw [hhess, hHJJ, hgrad, hPJ, hJJ] at hc
  linarith

/-- **No cut points before `R`.** If `B_R(p) ∖ {p} ⊂ U_p = exp_p(seg°(p))`, every unit direction
has cut time `≥ R`. -/
theorem le_cutTime_of_ball_subset [CompleteSpace M] [ConnectedSpace M] {p : M} {R : ℝ}
    (hU : ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    {θ : 𝔼 (m + 1)} (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) :
    ENNReal.ofReal R ≤ cutTime p θ := by
  by_contra hlt
  rw [not_le] at hlt
  have hR : 0 < R := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp h)] at hlt
    exact absurd hlt (not_lt.mpr zero_le)
  set C := cutTime p θ with hC
  have hCtop : C ≠ ⊤ := ne_top_of_lt hlt
  set c : ℝ := C.toReal with hcdef
  have hCc : C = ENNReal.ofReal c := (ENNReal.ofReal_toReal hCtop).symm
  have hcR : c < R := by
    rw [hCc] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hlt
  -- `C > 0` from a normal ball
  obtain ⟨r0, hr0, e, he⟩ := exists_isNormalBall (E := 𝔼 (m + 1)) p
  have hCpos : 0 < c := by
    have h1 : ((r0 / 2) • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by
      have := he.edist_expMap (u := ((r0 / 2) • θ : 𝔼 (m + 1)))
        (mem_tangentBall_iff_norm.mpr (by
          rw [tnorm_unit_smul p hθ (by positivity)]; linarith))
      exact this
    have h2 : ENNReal.ofReal (r0 / 2) ≤ C :=
      le_iSup₂ (f := fun (t : ℝ) (_ : 0 ≤ t ∧ (t • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p) ↦
        ENNReal.ofReal t) (r0 / 2) ⟨by positivity, h1⟩
    by_contra hcn
    have hc0 : c ≤ 0 := not_lt.mp hcn
    rw [hCc, ENNReal.ofReal_of_nonpos hc0] at h2
    have := ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp h2)
    linarith
  -- `c θ ∈ segDom` by closedness
  have hseg : (c • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by
    have hcl : IsClosed {t : ℝ | (t • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p} :=
      (isClosed_segDom p).preimage (continuous_id.smul continuous_const)
    have hsub : Ioo 0 c ⊆ {t : ℝ | (t • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p} := fun t ht ↦
      segInt_subset_segDom ((smul_mem_segInt_iff ht.1).mpr (by
        rw [← hC, hCc]; exact (ENNReal.ofReal_lt_ofReal_iff hCpos).mpr ht.2))
    have : c ∈ closure (Ioo 0 c) := by rw [closure_Ioo hCpos.ne]; exact right_mem_Icc.mpr hCpos.le
    exact (closure_minimal hsub hcl) this
  set x := expMap (E := 𝔼 (m + 1)) p (c • θ : 𝔼 (m + 1)) with hx
  have hedx : edist p x = ENNReal.ofReal c := by
    rw [hseg, tnorm_unit_smul p hθ hCpos.le]
  have hxp : x ≠ p := by
    intro h
    rw [h, edist_self] at hedx
    exact absurd hedx.symm (by simpa using hCpos)
  obtain ⟨w, hw, hwx⟩ := hU x (by rw [hedx]; exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hcR) hxp
  have hwn : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w = c := by
    have h1 : edist p (expMap (E := 𝔼 (m + 1)) p w) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w) := segInt_subset_segDom hw
    have hwx' : expMap (E := 𝔼 (m + 1)) p w = x := hwx
    rw [hwx', hedx] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (tnorm_nonneg p w) hCpos.le).mp h1.symm)
  have hσ := eqOn_expMap_of_mem_segInt (p := p) hw (by rw [hwn]; exact hCpos)
    (σ := fun τ ↦ expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1)))
    (by show expMap (E := 𝔼 (m + 1)) p ((0 : ℝ) • θ) = p; exact expMap_zero_smul p θ)
    (fun s hs t ht ↦ by
      rw [hwn] at hs ht
      exact edist_expMap_smul_of_mem_segDom hθ hseg hs ht)
    (by simp only [hwn]; exact hx.symm.trans hwx.symm)
  have hτ : c / 2 ∈ Icc 0 (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w) := by
    rw [hwn]; exact ⟨by positivity, by linarith⟩
  have h1 := hσ _ hτ
  simp only [hwn] at h1
  have hm1 : ((c / 2) • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p :=
    (smul_mem_segInt_iff (by positivity)).mpr (by
      rw [← hC, hCc]; exact (ENNReal.ofReal_lt_ofReal_iff hCpos).mpr (by linarith))
  have hm2 : ((c / 2) • (c⁻¹ • w) : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := by
    rw [smul_smul]
    have : c / 2 * c⁻¹ = 1 / 2 := by field_simp
    rw [this]
    exact smul_mem_segInt hw ⟨by norm_num, by norm_num⟩
  have h2 := injOn_expMap_segInt (E := 𝔼 (m + 1)) p hm1 hm2 h1
  have h3 : θ = c⁻¹ • w := smul_right_injective _ (show c / 2 ≠ 0 by positivity) h2
  have h4 : w = c • θ := by rw [h3, smul_smul, mul_inv_cancel₀ hCpos.ne', one_smul]
  rw [h4] at hw
  have := (smul_mem_segInt_iff (p := p) (θ := θ) hCpos).mp hw
  rw [← hC, hCc] at this
  exact lt_irrefl _ this

end Hessian

end RicciGeometry
