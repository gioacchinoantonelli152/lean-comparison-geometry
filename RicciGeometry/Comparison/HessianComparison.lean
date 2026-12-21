module

public import RicciGeometry.Comparison.HessianComparisonSturm
public import RicciGeometry.Comparison.HessianComparisonChart
public import RicciGeometry.Comparison.LaplacianComparisonPointwise
public import RicciGeometry.Curvature.Sectional

/-!
# Hessian comparison (Theorem 9.1), direction `sect ≤ k`

Lecture notes, Theorem 9.1 (p. 50, stated without proof), with the corrections ruled by the author
on 2026-11-25 (`x = p` excluded; the two comparison statements separately;
the rigidity clause deferred). This file proves the direction

  `sect_x(∇r ∧ X) ≤ k` for `x ∈ U_p ∖ {p}`, `X ⊥ ∇r`, `|X| = 1`  ⟹
  `∇²r ≥ (sn_k′(r) / sn_k(r)) (g − dr ⊗ dr)` on `U_p ∩ B_{T_k}(p) ∖ {p}`

(`sn_k′ = cs_k`), as quadratic forms: for every `v ∈ T_xM`,
`(cs_k / sn_k)(r(x)) (|v|² − ⟨∇r(x), v⟩²) ≤ ⟨∇²r(x) v, v⟩`, with `∇²r = rhess` (the Levi-Civita
Hessian, an endomorphism of `T_xM`) and `sect` the notes' sectional curvature (p. 8,
`RicciGeometry.sect`). `U_p = exp_p(seg°(p))`, `B_{T_k}(p)` written `k ≤ 0 ∨ d(p, x) < π / √k`.

Proof: write `x = exp_p(t₀ θ)`; every `v ∈ T_xM` is `J_b(t₀) + c γ′(t₀)` with `b ⊥ θ`
(`D exp_p(t₀ θ)` is invertible before the cut point). `Hess r(γ′, ·) = 0` and
`Hess r(J_b, J_b) = ½ G′(t₀)`, `G = |J_b|²`, while `|v|² − ⟨∇r, v⟩² = G(t₀)`. The Jacobi equation,
the curvature bound along the ray and Cauchy–Schwarz give `2 G G″ ≥ (G′)² − 4 k G²`; the Sturm
comparison `sturm_sq_comparison` gives `½ G′ ≥ (cs_k / sn_k) G` at `t₀`.

* `localData_of_mem_segInt`, `rgrad_distFn_expMap` — `r` near `exp_p(t θ) ∈ U_p ∖ {p}`;
* `inner_curvVec_le_of_sect_le` — the radial bound in the form `⟨R(J, γ′)γ′, J⟩ ≤ k |J|²`;
* `jacobi_sturm_ge` — `½ G′(t₀) ≥ (cs_k / sn_k)(t₀) G(t₀)`;
* **`hessianComparison_ge`** (Theorem 9.1, direction `sect ≤ k`).

The hypothesis `[ConnectedSpace M]` (not printed in 9.1) is stated explicitly under the author's convention
("assume M connected when needed and state it"); it is used in the identification of `r` with
the local radius (`distFn_eventuallyEq_localRadius`, as in Theorem 7.5(A)).
-/

public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal Real RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- **Local data at `exp_p(t θ) ∈ U_p ∖ {p}`**: a local inverse `V` of `exp_p` with `r = ‖V ·‖_p`
near `exp_p(t θ)`, an orthonormal frame `w` of `θ^⊥`, and nondegeneracy of the Jacobi fields and of
`D exp_p` on `(0, t]`. -/
theorem localData_of_mem_segInt [CompleteSpace M] [ConnectedSpace M] {p : M} {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {t : ℝ} (ht : 0 < t)
    (hmem : (t • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p) :
    ∃ V : M → 𝔼 (m + 1), ∃ w : Fin m → 𝔼 (m + 1), LocalExpInverse p θ t V ∧
      distFn p =ᶠ[𝓝 (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))] localRadius p V ∧
      (∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) (w j) =
        if i = j then 1 else 0) ∧
      (∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ (w i) = 0) ∧
      (∀ τ ∈ Ioc 0 t, 0 < (jacobiGram (E := 𝔼 (m + 1)) p θ w τ).det) ∧
      (∀ τ ∈ Ioc 0 t, Injective (dExp p (τ • θ : 𝔼 (m + 1)))) := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨s, hs1, hsv⟩ := hmem
  have hT : ((s * t) • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by
    rw [← smul_smul]; exact hsv
  have hlt : t < s * t := lt_mul_left ht hs1
  obtain ⟨V, hVs, hVx, -, hVl⟩ := exists_expMap_localInverse
    (injective_dExp_of_segDom hdim hθ hT ⟨ht, hlt⟩)
  obtain ⟨w, hw, hwθ⟩ := exists_orthonormal_frame p hθ
  exact ⟨V, w, ⟨hθ, ht, hVs, hVx, hVl⟩, distFn_eventuallyEq_localRadius ⟨s, hs1, hsv⟩ hVl,
    hw, hwθ, fun τ hτ ↦ det_jacobiGram_pos hdim hθ hw hwθ hT ⟨hτ.1, hτ.2.trans_lt hlt⟩,
    fun τ hτ ↦ injective_dExp_of_segDom hdim hθ hT ⟨hτ.1, hτ.2.trans_lt hlt⟩⟩

/-- At `exp_p(t θ) ∈ U_p ∖ {p}`, `r` is smooth and `∇r = γ′(t)`. -/
theorem rgrad_distFn_expMap [CompleteSpace M] [ConnectedSpace M] {p : M} {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {t : ℝ} (ht : 0 < t)
    (hmem : (t • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p) :
    ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p)
        (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1))) ∧
      rgrad (E := 𝔼 (m + 1)) (distFn p) (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1))) =
        radialVel (E := 𝔼 (m + 1)) p θ t := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨V, w, hLI, heq, -, hwθ, hdet, -⟩ := localData_of_mem_segInt hθ ht hmem
  exact ⟨hLI.contMDiffAt.congr_of_eventuallyEq heq,
    (rgrad_congr heq).trans (hLI.rgrad_eq hdim hwθ (hdet t ⟨ht, le_rfl⟩))⟩

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- **The radial curvature bound on a Jacobi field**: if `sect_y(P ∧ X) ≤ k` for every unit
`X ⊥ P`, then `⟨R(J, P)P, J⟩ ≤ k |J|²` for every `J ⊥ P`. -/
theorem inner_curvVec_le_of_sect_le {y : M} {k : ℝ} {P J : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y}
    (hPJ : ⟪P, J⟫ = 0)
    (h : ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y, ⟪P, X⟫ = 0 → ‖X‖ = 1 → sect y P X ≤ k) :
    ⟪curvVec y J P P, J⟫ ≤ k * ⟪J, J⟫ := by
  by_cases hJ : J = 0
  · subst hJ
    simp
  have hc : 0 < ‖J‖ := norm_pos_iff.2 hJ
  set X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y := ‖J‖⁻¹ • J with hX
  have hXn : ‖X‖ = 1 := by
    rw [hX, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have hPX : ⟪P, X⟫ = 0 := by rw [hX, real_inner_smul_right, hPJ, mul_zero]
  have hs := h X hPX hXn
  have hJX : J = ‖J‖ • X := by rw [hX, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hpair : ⟪curvVec y J P P, J⟫ = ⟪curvVec y P J J, P⟫ := by
    have := (curvTensor (E := 𝔼 (m + 1)) y).pair_symm J P P J
    simpa only [curvTensor_apply] using this
  have hsect : sect y P X = ⟪curvVec y P X X, P⟫ := rfl
  have hJJ : ⟪J, J⟫ = ‖J‖ ^ 2 := real_inner_self_eq_norm_sq J
  rw [hpair, hJJ]
  conv_lhs => rw [hJX]
  rw [curvVec_smul_middle, curvVec_smul_right, real_inner_smul_left, real_inner_smul_left,
    ← hsect]
  have h2 : 0 ≤ ‖J‖ * ‖J‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs h2]

/-- **Sturm comparison along the ray** (direction `sect ≤ k`): if `⟨R(J_b, γ′)γ′, J_b⟩ ≤ k |J_b|²`
on `(0, t₀]`, `b ⊥ θ`, the Jacobi fields are nondegenerate and `sn_k > 0` on `(0, t₀]`, then
`(cs_k / sn_k)(t₀) |J_b(t₀)|² ≤ ½ (|J_b|²)′(t₀)`. -/
theorem jacobi_sturm_ge [CompleteSpace M] {p : M} {θ b : 𝔼 (m + 1)} {k t₀ : ℝ} (ht₀ : 0 < t₀)
    (hinj : ∀ τ ∈ Ioc 0 t₀, Injective (dExp p (τ • θ : 𝔼 (m + 1))))
    (hcurv : ∀ τ ∈ Ioc 0 t₀,
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1)))) _
        (curvVec (expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1)))
          (jacobiVec (E := 𝔼 (m + 1)) p θ b τ) (radialVel (E := 𝔼 (m + 1)) p θ τ)
          (radialVel (E := 𝔼 (m + 1)) p θ τ)) (jacobiVec (E := 𝔼 (m + 1)) p θ b τ) ≤
        k * jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b τ)
    (hsn : ∀ τ ∈ Ioc 0 t₀, 0 < sn k τ) :
    cs k t₀ / sn k t₀ * jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b t₀ ≤
      1 / 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b) t₀ := by
  have hdom : ∀ τ : ℝ, τ ∈ geodesicDomain p θ := fun τ ↦ by
    rw [geodesicDomain_eq_univ]; trivial
  by_cases hb : b = 0
  · have hG0 : jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b = fun _ ↦ 0 := by
      funext τ
      have hz0 : dExp p (τ • θ : 𝔼 (m + 1)) (τ • b) = 0 := by
        rw [hb, smul_zero]; exact (dExp p (τ • θ : 𝔼 (m + 1))).map_zero
      show ⟪dExp p (τ • θ : 𝔼 (m + 1)) (τ • b), dExp p (τ • θ : 𝔼 (m + 1)) (τ • b)⟫ = 0
      rw [hz0, inner_zero_left]
    rw [hG0]
    simp
  have hpos : ∀ τ ∈ Ioc 0 t₀, 0 < jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b τ := by
    intro τ hτ
    have hJ : dExp p (τ • θ : 𝔼 (m + 1)) (τ • b) ≠ 0 := by
      intro h0
      have h1 : dExp p (τ • θ : 𝔼 (m + 1)) (τ • b) = dExp p (τ • θ : 𝔼 (m + 1)) 0 := by
        rw [map_zero]; exact h0
      rcases smul_eq_zero.mp (hinj τ hτ h1) with h3 | h3
      · exact hτ.1.ne' h3
      · exact hb h3
    have : jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b τ =
        ‖dExp p (τ • θ : 𝔼 (m + 1)) (τ • b)‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    rw [this]
    exact pow_pos (norm_pos_iff.2 hJ) 2
  have hG00 : jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b 0 = 0 := by
    have hz0 : dExp p ((0 : ℝ) • θ : 𝔼 (m + 1)) ((0 : ℝ) • b) = 0 := by
      have h0 : ((0 : ℝ) • b : 𝔼 (m + 1)) = 0 := zero_smul _ _
      rw [h0]; exact (dExp p ((0 : ℝ) • θ : 𝔼 (m + 1))).map_zero
    show ⟪dExp p ((0 : ℝ) • θ : 𝔼 (m + 1)) ((0 : ℝ) • b),
      dExp p ((0 : ℝ) • θ : 𝔼 (m + 1)) ((0 : ℝ) • b)⟫ = 0
    rw [hz0, inner_zero_left]
  have hS := sturm_sq_comparison (G := jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b)
    (G1 := deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b))
    (G2 := deriv (deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b))) (k := k) ht₀
    hG00 (jacobi_local (hdom 0) b b).1.continuousAt.continuousWithinAt
    (fun τ _ ↦ (jacobi_local (hdom τ) b b).1.differentiableAt.hasDerivAt)
    (fun τ _ ↦ (jacobi_local (hdom τ) b b).2.1.differentiableAt.hasDerivAt) hpos
    (fun τ hτ ↦ by
      obtain ⟨h1, h2, -, -⟩ := jacobi_local (E := 𝔼 (m + 1)) (hdom τ) b b
      rw [h1.deriv, h2.deriv]
      set y := expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1))
      set J : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y := jacobiVec (E := 𝔼 (m + 1)) p θ b τ
      set D : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y := jacobiCovDeriv (E := 𝔼 (m + 1)) p θ b τ
      set R : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y :=
        curvVec y J (radialVel (E := 𝔼 (m + 1)) p θ τ) (radialVel (E := 𝔼 (m + 1)) p θ τ)
      have hGJ : jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b τ = ⟪J, J⟫ := rfl
      have hc : ⟪R, J⟫ ≤ k * ⟪J, J⟫ := hcurv τ hτ
      have hJD : ⟪J, D⟫ = ⟪D, J⟫ := real_inner_comm _ _
      have hJR : ⟪J, R⟫ = ⟪R, J⟫ := real_inner_comm _ _
      have hcs : ⟪D, J⟫ * ⟪D, J⟫ ≤ ⟪D, D⟫ * ⟪J, J⟫ := real_inner_mul_inner_self_le D J
      have hG0 : 0 ≤ ⟪J, J⟫ := (hpos τ hτ).le
      rw [hGJ, hJD, hJR]
      nlinarith [mul_le_mul_of_nonneg_left hc hG0])
    hsn
  have hsnt := hsn t₀ ⟨ht₀, le_rfl⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hsnt]
  linarith

/-- **Reduction to Jacobi fields.** Let `x = exp_p(v₀) ∈ U_p ∖ {p}`. Then `x = exp_p(t₀ θ)` with
`θ` unit, `t₀ = r(x) > 0`, `r` is smooth at `x`, and every `z ∈ T_xM` has a `b ⊥ θ` with
`⟨∇²r(x) z, z⟩ = ½ G′(t₀)` and `|z|² − ⟨∇r(x), z⟩² = G(t₀)`, `G = |J_b|²`. -/
theorem hessian_reduction [CompleteSpace M] [ConnectedSpace M] {p x : M}
    (hx : x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    (hxp : x ≠ p) :
    ∃ θ : 𝔼 (m + 1), ∃ t₀ : ℝ, @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1 ∧ 0 < t₀ ∧
      (t₀ • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p ∧
      x = expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1)) ∧ edist p x = ENNReal.ofReal t₀ ∧
      distFn p x = t₀ ∧ ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      ∀ z : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x, ∃ b : 𝔼 (m + 1),
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ b = 0 ∧
        ⟪rhess (𝔼 (m + 1)) (distFn p) x z, z⟫ =
          1 / 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b) t₀ ∧
        ‖z‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, z⟫ ^ 2 =
          jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b t₀ := by
  obtain ⟨v₀, hv, rfl⟩ := hx
  beta_reduce
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  set t₀ := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v₀ with ht₀def
  have hv0 : v₀ ≠ 0 := by
    rintro rfl
    exact hxp (expMap_zero p)
  have ht₀ : 0 < t₀ :=
    lt_of_le_of_ne (tnorm_nonneg p v₀) (Ne.symm ((tnorm_eq_zero p).not.mpr hv0))
  have hedist : edist p (expMap (E := 𝔼 (m + 1)) p v₀) = ENNReal.ofReal t₀ :=
    segInt_subset_segDom hv
  have hdist : distFn p (expMap (E := 𝔼 (m + 1)) p v₀) = t₀ := by
    rw [distFn, hedist, ENNReal.toReal_ofReal ht₀.le]
  set θ : 𝔼 (m + 1) := t₀⁻¹ • v₀ with hθdef
  have hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1 := by
    rw [hθdef, tnorm_smul, abs_inv, abs_of_pos ht₀, ← ht₀def, inv_mul_cancel₀ ht₀.ne']
  have hvθ : (t₀ • θ : 𝔼 (m + 1)) = v₀ := by
    rw [hθdef, smul_smul, mul_inv_cancel₀ ht₀.ne', one_smul]
  have hmem : (t₀ • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := by rw [hvθ]; exact hv
  have hθ' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ θ = 1 := by
    have h1 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ _ θ
    rw [hθ, one_pow] at h1
    exact h1
  refine ⟨θ, t₀, hθ, ht₀, hmem, congrArg (expMap (E := 𝔼 (m + 1)) p) hvθ.symm, hedist, hdist, ?_⟩
  rw [← hvθ]
  set x := expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1)) with hx
  obtain ⟨V, w, hLI, heq, -, hwθ, hdet, hinj⟩ := localData_of_mem_segInt hθ ht₀ hmem
  have hdet₀ := hdet t₀ ⟨ht₀, le_rfl⟩
  have hgrad := (rgrad_distFn_expMap hθ ht₀ hmem).2
  refine ⟨(rgrad_distFn_expMap hθ ht₀ hmem).1, fun z ↦ ?_⟩
  have hhess : ∀ a c : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
      ⟪rhess (𝔼 (m + 1)) (distFn p) x a, c⟫ =
        chartHess (E := 𝔼 (m + 1)) (localRadius p V) x a c := by
    intro a c
    rw [rhess_congr hLI.contMDiffAt_two heq]
    exact inner_rhess_eq_chart hLI.contMDiffAt_two a c
  -- decomposition `z = J_b(t₀) + c γ′(t₀)`, `b ⊥ θ`
  set L : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1)) := dExp p (t₀ • θ : 𝔼 (m + 1)) with hL
  have hsurj : Surjective L := by
    have hi : Injective L := hinj t₀ ⟨ht₀, le_rfl⟩
    exact (LinearMap.injective_iff_surjective (f := (L : (𝔼 (m + 1)) →ₗ[ℝ] (𝔼 (m + 1))))).mp hi
  obtain ⟨u, hu⟩ := hsurj z
  set c : ℝ := @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ u with hc
  set b : 𝔼 (m + 1) := t₀⁻¹ • (u - c • θ) with hb
  have hθb : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ b = 0 := by
    rw [inner_eq_chartMetric_self, hb]
    simp only [map_smul, map_sub, smul_eq_mul]
    rw [← inner_eq_chartMetric_self, ← inner_eq_chartMetric_self, hθ', ← hc]
    ring
  refine ⟨b, hθb, ?_⟩
  set J : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x := jacobiVec (E := 𝔼 (m + 1)) p θ b t₀ with hJ
  set P : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x := radialVel (E := 𝔼 (m + 1)) p θ t₀ with hP
  have hz : z = J + c • P := by
    have h1 : L (t₀ • b) + c • L θ = L u := by
      rw [hb, smul_smul, mul_inv_cancel₀ ht₀.ne', one_smul, map_sub, map_smul]
      abel
    rw [← hu]
    exact h1.symm
  have hPP : ⟪P, P⟫ = 1 := hLI.inner_radialVel_self
  have hPJ : ⟪P, J⟫ = 0 := hLI.inner_radialVel_jacobiVec hθb
  have hJP : ⟪J, P⟫ = 0 := (real_inner_comm P J).trans hPJ
  have hgrad' : rgrad (E := 𝔼 (m + 1)) (distFn p) x = P := hgrad
  have hHJJ : chartHess (E := 𝔼 (m + 1)) (localRadius p V) x J J =
      1 / 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b) t₀ :=
    hLI.chartHess_jacobi hdim hwθ hdet₀ b hθb
  have hHJP : chartHess (E := 𝔼 (m + 1)) (localRadius p V) x J P = 0 :=
    chartHess_jacobiVec_radialVel hLI hdim hwθ hdet₀ b hθb
  have hHPJ : chartHess (E := 𝔼 (m + 1)) (localRadius p V) x P J = 0 :=
    (chartHess_symm hLI.contMDiffAt_two P J).trans hHJP
  have hHPP : chartHess (E := 𝔼 (m + 1)) (localRadius p V) x P P = 0 := hLI.chartHess_radial
  refine ⟨?_, ?_⟩
  · rw [hz]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    simp only [hhess, hHJJ, hHJP, hHPJ, hHPP]
    ring
  · have hJJ : ⟪J, J⟫ = jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b t₀ := rfl
    rw [← real_inner_self_eq_norm_sq, hgrad', hz]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hPJ, hJP, hPP]
    rw [hJJ]
    ring

/-- **The ray to a point of `U_p`.** If `t₀ θ ∈ seg°(p)` (`θ` unit, `t₀ > 0`) and `τ ∈ (0, t₀]`,
then `exp_p(τ θ) ∈ U_p ∖ {p}`, `∇r(exp_p(τ θ)) = γ′(τ)` and `γ′(τ) ⊥ J_a(τ)` for `a ⊥ θ`. -/
theorem ray_data [CompleteSpace M] [ConnectedSpace M] {p : M} {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hmem : (t₀ • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p) {τ : ℝ} (hτ : τ ∈ Ioc 0 t₀) :
    expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1)) ∈
        (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ∧
      expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1)) ≠ p ∧
      rgrad (E := 𝔼 (m + 1)) (distFn p) (expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1))) =
        radialVel (E := 𝔼 (m + 1)) p θ τ ∧
      ∀ a : 𝔼 (m + 1), @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ a = 0 →
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1)))) _
          (radialVel (E := 𝔼 (m + 1)) p θ τ) (jacobiVec (E := 𝔼 (m + 1)) p θ a τ) = 0 := by
  have hτmem : (τ • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := by
    have h1 := smul_mem_segInt hmem (t := τ / t₀)
      ⟨div_nonneg hτ.1.le ht₀.le, (div_le_one ht₀).2 hτ.2⟩
    rwa [smul_smul, div_mul_cancel₀ τ ht₀.ne'] at h1
  have hyp : expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1)) ≠ p := by
    intro h
    have h1 := injOn_expMap_segInt (E := 𝔼 (m + 1)) p hτmem (zero_mem_segInt p)
      (h.trans (expMap_zero p).symm)
    rcases smul_eq_zero.mp h1 with h2 | h2
    · exact hτ.1.ne' h2
    · rw [h2, (tnorm_eq_zero p).mpr rfl] at hθ
      exact zero_ne_one hθ
  obtain ⟨V', w', hLI', -, -, -, -, -⟩ := localData_of_mem_segInt hθ hτ.1 hτmem
  exact ⟨⟨τ • θ, hτmem, rfl⟩, hyp, (rgrad_distFn_expMap hθ hτ.1 hτmem).2,
    fun a ha ↦ hLI'.inner_radialVel_jacobiVec ha⟩

/-- `r(x) < T_k` gives `sn_k > 0` on `(0, r(x)]`. -/
lemma sn_pos_of_edist_lt {k t₀ : ℝ} {p x : M} (hed : edist p x = ENNReal.ofReal t₀)
    (hxk : k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)) :
    ∀ τ ∈ Ioc 0 t₀, 0 < sn k τ := by
  intro τ hτ
  rcases le_or_gt k 0 with hk | hk
  · exact sn_pos_of_nonpos hk hτ.1
  · have h1 := hxk.resolve_left hk.not_ge
    rw [hed] at h1
    have h2 := (ENNReal.ofReal_lt_ofReal_iff'.mp h1).1
    exact sn_pos_of_lt hk hτ.1 (hτ.2.trans_lt h2)

/-- **Theorem 9.1 (Hessian comparison), direction `sect ≤ k`**, as ruled on 2026-11-25 (item 1.6:
`x ≠ p`; the two comparison statements separately; rigidity deferred). Let `(Mⁿ, g)`, `n = m + 1`,
be complete (and connected), `k ∈ ℝ`, `p ∈ M`, `r = d(p, ·)`, and assume
`sect_x(∇r ∧ X) ≤ k` for every `x ∈ U_p ∖ {p}` and every `X ⊥ ∇r(x)` with `|X| = 1`. Then at every
`x ∈ U_p ∩ B_{T_k}(p) ∖ {p}`, `r` is smooth at `x` and, as quadratic forms,
`∇²r(x) ≥ (sn_k′(r) / sn_k(r)) (g − dr ⊗ dr)`: for every `v ∈ T_xM`,
`(cs_k / sn_k)(r(x)) (|v|² − ⟨∇r(x), v⟩²) ≤ ⟨∇²r(x) v, v⟩`. -/
theorem hessianComparison_ge [CompleteSpace M] [ConnectedSpace M] {k : ℝ} (p : M)
    (hsect : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, X⟫ = 0 → ‖X‖ = 1 →
          sect x (rgrad (E := 𝔼 (m + 1)) (distFn p) x) X ≤ k)
    {x : M} (hx : x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    (hxp : x ≠ p) (hxk : k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)) :
    ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) ≤
          ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫ := by
  obtain ⟨θ, t₀, hθ, ht₀, hmem, hxe, hed, hdist, hsmooth, hred⟩ := hessian_reduction hx hxp
  have hsn := sn_pos_of_edist_lt hed hxk
  refine ⟨hsmooth, fun z ↦ ?_⟩
  obtain ⟨b, hθb, hq, hn⟩ := hred z
  rw [hq, hn, hdist]
  have hinj := (localData_of_mem_segInt hθ ht₀ hmem).choose_spec.choose_spec.2.2.2.2.2
  refine jacobi_sturm_ge ht₀ hinj (fun τ hτ ↦ ?_) hsn
  obtain ⟨hU, hne, hgr, hperp⟩ := ray_data hθ ht₀ hmem hτ
  have hs := hsect _ hU hne
  rw [hgr] at hs
  exact inner_curvVec_le_of_sect_le (hperp b hθb) hs

end RicciGeometry
