module

public import RicciGeometry.Soul.Toponogov

/-!
# Toponogov for `K ≥ 0`: hinge and angle forms

Lecture notes, Lecture 13, p. 76 (∗), first inequality.

* `radialVel_reverse` -- the radial velocity of the reversed segment at the end point is
  `-ν` (`geodesic_reverse` and uniqueness of the initial velocity);
* `exists_hinge_support` -- the upper support of `s ↦ d(x₁, exp_p(s w))² − s²` at `0` with
  derivative `−2 b ⟨ν, w⟩`, from `exists_localRadius_barrier` along the reversed segment;
* `toponogov_hinge`, `toponogov_angle_inner`, `toponogov_angle`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Reverse

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- A geodesic is determined by its initial velocity (as an element of the model space). -/
theorem eq_of_geodesic_eq {x y : M} (hy : y = x) {ν : 𝔼 n} {w : TangentSpace 𝓘(ℝ, 𝔼 n) y}
    (h : ∀ τ : ℝ, geodesic y w τ = geodesic x ν τ) : (w : 𝔼 n) = ν := by
  subst hy
  have hfun : geodesic y w = geodesic y ν := funext h
  have h1 := curveVel_geodesic_eq_dExp (E := 𝔼 n) y (w : 𝔼 n) 0
  have h2 := curveVel_geodesic_eq_dExp (E := 𝔼 n) y (ν : 𝔼 n) 0
  have hc : (curveVel (𝔼 n) (geodesic y w) 0 : 𝔼 n) = (curveVel (𝔼 n) (geodesic y ν) 0 : 𝔼 n) :=
    by rw [hfun]
  have hd0 : ∀ z : 𝔼 n, (dExp y ((0 : ℝ) • z : 𝔼 n) z : 𝔼 n) = z := by
    intro z
    rw [zero_smul]
    exact congrArg (fun L : (𝔼 n) →L[ℝ] (𝔼 n) ↦ L z) (mfderiv_expMap_zero (E := 𝔼 n) y)
  exact ((hd0 (w : 𝔼 n)).symm.trans h1.symm).trans (hc.trans (h2.trans (hd0 (ν : 𝔼 n))))

/-- **Risk R5.** For the reversed segment `q = γ(t₀)`, `θ = −γ′(t₀)` of `γ(τ) = exp_x(τ ν)`, the
radial velocity `D exp_q(t₀ θ)[θ]` is `−ν`. -/
theorem radialVel_reverse (x : M) (ν : 𝔼 n) (t₀ : ℝ) :
    (radialVel (E := 𝔼 n) (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).1
      (-(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).2) t₀ : 𝔼 n) = -ν := by
  set ξ : TangentBundle 𝓘(ℝ, 𝔼 n) M := ⟨x, ν⟩ with hξ
  set q : M := (geodesicFlow ξ t₀).1 with hq
  set θ : 𝔼 n := -(geodesicFlow ξ t₀).2 with hθ
  set η : TangentBundle 𝓘(ℝ, 𝔼 n) M := geodesicFlow (⟨q, θ⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀
    with hη
  have hrev : ∀ τ, geodesic q θ τ = geodesic x ν (t₀ - τ) := fun τ ↦
    geodesic_reverse ξ t₀ τ
  have hη2 : (η.2 : 𝔼 n) = (radialVel (E := 𝔼 n) q θ t₀ : 𝔼 n) :=
    curveVel_geodesic_eq_dExp (E := 𝔼 n) q θ t₀
  have hη1 : η.1 = x := by
    have h1 : η.1 = expMap (E := 𝔼 n) q (t₀ • θ : 𝔼 n) :=
      (expMap_smul (mem_geodesicDomain_of_complete (E := 𝔼 n) q θ t₀)).symm
    have hxq : expMap (E := 𝔼 n) q (t₀ • θ : 𝔼 n) = x := by
      rw [expMap_smul_eq, hrev, sub_self]
      exact geodesic_zero _ _
    exact h1.trans hxq
  have hgeo : ∀ τ : ℝ, geodesic η.1 (-η.2) τ = geodesic x ν τ := by
    intro τ
    have h := geodesic_reverse (⟨q, θ⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀ τ
    refine h.trans ?_
    show geodesic q θ (t₀ - τ) = _
    rw [hrev, sub_sub_cancel]
  have hneg : ((-η.2 : TangentSpace 𝓘(ℝ, 𝔼 n) η.1) : 𝔼 n) = ν := eq_of_geodesic_eq hη1 hgeo
  have : (η.2 : 𝔼 n) = -ν := by
    exact neg_eq_iff_eq_neg.1 hneg
  exact hη2.symm.trans this

end Reverse

section Support

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M]

/-- The reversed minimizing segment, with the radial velocity identified (R5). -/
theorem exists_reverse_data (p : M) {ν : 𝔼 (m + 1)}
    (hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν = 1) {b t₀ : ℝ}
    (hseg : (b • ν : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p) (ht₀ : t₀ ∈ Ioo 0 b) :
    ∃ (q : M) (θ : 𝔼 (m + 1)), @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ = 1 ∧
      expMap (E := 𝔼 (m + 1)) q (t₀ • θ : 𝔼 (m + 1)) = p ∧
      (t₀ • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) q ∧
      edist q (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) = ENNReal.ofReal (b - t₀) ∧
      Injective (dExp q (t₀ • θ : 𝔼 (m + 1))) ∧
      (radialVel (E := 𝔼 (m + 1)) q θ t₀ : 𝔼 (m + 1)) = -ν := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨h1, h2, h3, h4⟩ := reverse_facts (E := 𝔼 (m + 1)) hν hseg ht₀
  exact ⟨_, _, h1, h2, h3, h4, injective_dExp_reverse hdim hν hseg ht₀,
    radialVel_reverse p ν t₀⟩

/-- **Upper support of the hinge function at `s = 0`.** If `b ν` is in the segment domain of `p`
(`ν` unit, `b > 0`) and `x₁ = exp_p(b ν)`, then for every `w` the function
`s ↦ d(x₁, exp_p(s w))² − s²` is bounded near `0` by a function `g`, differentiable at `0` with
`g′(0) = −2 b ⟨ν, w⟩`, touching it at `0`. -/
theorem exists_hinge_support
    (hK : ∀ (y : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y), 0 ≤ sect y v w) (p : M)
    {ν : 𝔼 (m + 1)} (hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν = 1) {b : ℝ} (hb : 0 < b)
    (hseg : (b • ν : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p) (w : 𝔼 (m + 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ g : ℝ → ℝ,
      HasDerivAt g (-2 * b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w) 0 ∧
      (∀ s ∈ Ioo (-ε) ε,
        (edist (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)))
          (expMap (E := 𝔼 (m + 1)) p (s • w : 𝔼 (m + 1)))).toReal ^ 2 - s ^ 2 ≤ g s) ∧
      (edist (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) p).toReal ^ 2 = g 0 := by
  have ht₀ : b / 2 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
  have hdb : (edist p (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)))).toReal = b := by
    have h : edist p (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) = ENNReal.ofReal b := by
      have h0 : edist p (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) =
          ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (b • ν : 𝔼 (m + 1))) := hseg
      rw [h0, tnorm_smul, hν, mul_one, abs_of_pos hb]
    rw [h, ENNReal.toReal_ofReal hb.le]
  obtain ⟨q, θ, hθ, hxq, hsegq, hqd, hinj, hrv⟩ := exists_reverse_data p hν hseg ht₀
  obtain ⟨V, hLI, hbar⟩ := exists_localRadius_barrier hK hθ ht₀.1 hsegq hinj
  subst hxq
  obtain ⟨ε, hε, hcd, hu0, hu1, hu2, hed⟩ := hbar w
  set x := expMap (E := 𝔼 (m + 1)) q ((b / 2) • θ : 𝔼 (m + 1)) with hx
  set u : ℝ → ℝ := fun s ↦ localRadius q V (expMap (E := 𝔼 (m + 1)) x (s • w : 𝔼 (m + 1)))
    with hu
  have hmem : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hud : HasDerivAt u (deriv u 0) 0 :=
    ((hcd.contDiffAt hmem).differentiableAt (by norm_num)).hasDerivAt
  have hinner : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _
      (radialVel (E := 𝔼 (m + 1)) q θ (b / 2)) w =
      -@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ ν w := by
    rw [hrv]
    exact inner_neg_left _ _
  have hu0' : u 0 = b / 2 := hu0
  have hdu : deriv u 0 = -@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ ν w :=
    hu1.trans hinner
  refine ⟨ε, hε, fun s ↦ ((b - b / 2) + u s) ^ 2 - s ^ 2, ?_, ?_, ?_⟩
  · have h := (((hud.const_add (b - b / 2)).pow 2).sub ((hasDerivAt_id' (0 : ℝ)).pow 2))
    refine h.congr_deriv ?_
    rw [hdu, hu0']
    simp
  · intro s hs
    have hnn : 0 ≤ u s := tnorm_nonneg q _
    have h1 : edist (expMap (E := 𝔼 (m + 1)) x (b • ν : 𝔼 (m + 1)))
        (expMap (E := 𝔼 (m + 1)) x (s • w : 𝔼 (m + 1))) ≤
        ENNReal.ofReal ((b - b / 2) + u s) := by
      rw [ENNReal.ofReal_add (by linarith) hnn]
      calc _ ≤ edist (expMap (E := 𝔼 (m + 1)) x (b • ν : 𝔼 (m + 1))) q +
            edist q (expMap (E := 𝔼 (m + 1)) x (s • w : 𝔼 (m + 1))) := edist_triangle _ _ _
        _ ≤ _ := by
          rw [edist_comm, hqd]
          exact add_le_add le_rfl (hed s hs)
    have h2 := ENNReal.toReal_le_of_le_ofReal (by have := hnn; linarith) h1
    have h3 := pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
    beta_reduce
    linarith
  · beta_reduce
    rw [edist_comm, hdb]
    have : u 0 = b / 2 := hu0'
    rw [this]
    ring

end Support

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Toponogov, `K ≥ 0`, hinge form** (one side minimizing). -/
theorem toponogov_hinge (hK : NonnegSectionalCurvature n M) (p : M)
    (u₀ u₁ : TangentSpace 𝓘(ℝ, 𝔼 n) p)
    (hu₁ : edist p (expMap (E := 𝔼 n) p u₁) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁)) :
    edist (expMap (E := 𝔼 n) p u₀) (expMap (E := 𝔼 n) p u₁) ≤
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (u₀ - u₁)) := by
  rcases n with _ | m
  · have h : u₀ = u₁ := Subsingleton.elim (α := 𝔼 0) u₀ u₁
    subst h
    simp
  by_cases h0 : u₀ = 0
  · subst h0
    rw [expMap_zero, zero_sub, norm_neg]
    exact hu₁.le
  by_cases h1 : u₁ = 0
  · subst h1
    rw [expMap_zero, sub_zero, edist_comm]
    exact edist_expMap_le_ofReal (E := 𝔼 (m + 1)) p _
  set a : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u₀ with ha
  set b : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u₁ with hb
  have hapos : 0 < a := norm_pos_iff.2 h0
  have hbpos : 0 < b := norm_pos_iff.2 h1
  set w : 𝔼 (m + 1) := a⁻¹ • u₀ with hw
  set ν : 𝔼 (m + 1) := b⁻¹ • u₁ with hν
  have hwn : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w = 1 := by
    have h := tnorm_smul (E := 𝔼 (m + 1)) p a⁻¹ (u₀ : 𝔼 (m + 1))
    refine h.trans ?_
    rw [abs_inv, abs_of_pos hapos, ← ha, inv_mul_cancel₀ hapos.ne']
  have hνn : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν = 1 := by
    have h := tnorm_smul (E := 𝔼 (m + 1)) p b⁻¹ (u₁ : 𝔼 (m + 1))
    refine h.trans ?_
    rw [abs_inv, abs_of_pos hbpos, ← hb, inv_mul_cancel₀ hbpos.ne']
  have haw : (a • w : 𝔼 (m + 1)) = u₀ :=
    (smul_smul a a⁻¹ (u₀ : 𝔼 (m + 1))).trans
      ((congrArg (· • (u₀ : 𝔼 (m + 1))) (mul_inv_cancel₀ hapos.ne')).trans (one_smul ℝ _))
  have hbν : (b • ν : 𝔼 (m + 1)) = u₁ :=
    (smul_smul b b⁻¹ (u₁ : 𝔼 (m + 1))).trans
      ((congrArg (· • (u₁ : 𝔼 (m + 1))) (mul_inv_cancel₀ hbpos.ne')).trans (one_smul ℝ _))
  have hseg : (b • ν : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by
    show edist p (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (b • ν : 𝔼 (m + 1)))
    rw [hbν]
    exact hu₁
  have hdom : ∀ (v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) (t : ℝ), t ∈ geodesicDomain p v :=
    fun v t ↦ mem_geodesicDomain_of_complete (E := 𝔼 (m + 1)) p v t
  obtain ⟨ε, hε, g, hg, hle, h0'⟩ := exists_hinge_support hK p hνn hbpos hseg w
  have hφ := concaveOn_edist_sq_sub_sq hK (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1))) p hwn
  have hgeo : ∀ s : ℝ, geodesic p w s = expMap (E := 𝔼 (m + 1)) p (s • w : 𝔼 (m + 1)) :=
    fun s ↦ (expMap_smul (hdom w s)).symm
  have hle' : ∀ s ∈ Ioo (-ε) ε,
      (fun s : ℝ ↦ (edist (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)))
        (geodesic p w s)).toReal ^ 2 - s ^ 2) s ≤ g s := by
    intro s hs
    beta_reduce
    rw [hgeo s]
    exact hle s hs
  have h0'' : (fun s : ℝ ↦ (edist (expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)))
        (geodesic p w s)).toReal ^ 2 - s ^ 2) 0 = g 0 := by
    beta_reduce
    rw [geodesic_zero]
    rw [← h0']
    ring
  have hsup := concaveOn_le_of_hasDerivAt_support hφ hε hg hle' h0'' a
  beta_reduce at hsup
  rw [hgeo, haw, geodesic_zero] at hsup
  have hx1 : expMap (E := 𝔼 (m + 1)) p (b • ν : 𝔼 (m + 1)) = expMap (E := 𝔼 (m + 1)) p u₁ := by
    rw [hbν]
  have hin : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u₀ u₁ =
      a * b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w := by
    have key : ∀ w' ν' : 𝔼 (m + 1),
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (a • w' : 𝔼 (m + 1))
        (b • ν' : 𝔼 (m + 1)) =
        a * (b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w' ν') := by
      intro w' ν'
      exact (@real_inner_smul_left (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ _ w' (b • ν' : 𝔼 (m + 1)) a).trans
        (congrArg (a * ·)
          (@real_inner_smul_right (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ _ w' ν' b))
    have e1 := key w ν
    rw [haw, hbν] at e1
    rw [e1, real_inner_comm]
    ring
  have hnsq : (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (u₀ - u₁)) ^ 2 =
      a ^ 2 - 2 * (a * b * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν w) + b ^ 2 := by
    rw [← hin]
    exact norm_sub_sq_real u₀ u₁
  rw [hx1] at hsup
  have hfin : edist (expMap (E := 𝔼 (m + 1)) p u₀) (expMap (E := 𝔼 (m + 1)) p u₁) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal a + ENNReal.ofReal b)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) ?_
    calc _ ≤ edist (expMap (E := 𝔼 (m + 1)) p u₀) p + edist p (expMap (E := 𝔼 (m + 1)) p u₁) :=
          edist_triangle _ _ _
      _ ≤ _ := by
        rw [edist_comm (expMap (E := 𝔼 (m + 1)) p u₀) p]
        exact add_le_add (edist_expMap_le_ofReal (E := 𝔼 (m + 1)) p _) hu₁.le
  rw [ENNReal.le_ofReal_iff_toReal_le hfin (norm_nonneg _)]
  have hN : 0 ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (u₀ - u₁) := norm_nonneg _
  set D : ℝ := (edist (expMap (E := 𝔼 (m + 1)) p u₀) (expMap (E := 𝔼 (m + 1)) p u₁)).toReal
    with hD
  have hDsq : D ^ 2 ≤ (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (u₀ - u₁)) ^ 2 := by
    rw [hnsq, hD, edist_comm]
    have hd1 : (edist (expMap (E := 𝔼 (m + 1)) p u₁) p).toReal = b := by
      rw [edist_comm, hu₁, ENNReal.toReal_ofReal hbpos.le]
    rw [hd1] at hsup
    nlinarith [hsup]
  by_contra hcon
  push Not at hcon
  nlinarith [hDsq, hcon, hN]

/-- **Toponogov, `K ≥ 0`, angle form** (p. 76 (∗), first inequality; inner-product version). -/
theorem toponogov_angle_inner (hK : NonnegSectionalCurvature n M) (p : M)
    (u₀ u₁ : TangentSpace 𝓘(ℝ, 𝔼 n) p)
    (hu₀ : edist p (expMap (E := 𝔼 n) p u₀) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀))
    (hu₁ : edist p (expMap (E := 𝔼 n) p u₁) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁)) :
    2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀ u₁ ≤
      (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀) ^ 2 + (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁) ^ 2
        - (edist (expMap (E := 𝔼 n) p u₀) (expMap (E := 𝔼 n) p u₁)).toReal ^ 2 := by
  have h := toponogov_hinge hK p u₀ u₁ hu₁
  have hfin : edist (expMap (E := 𝔼 n) p u₀) (expMap (E := 𝔼 n) p u₁) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have h2 := (ENNReal.le_ofReal_iff_toReal_le hfin (norm_nonneg _)).1 h
  have h3 := pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
  have h4 : (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (u₀ - u₁)) ^ 2 =
      (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀) ^ 2 -
        2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀ u₁ +
        (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁) ^ 2 := norm_sub_sq_real u₀ u₁
  linarith

/-- **Toponogov, `K ≥ 0`, angle form** with the comparison angle (`∠_p(x₀,x₁) ≥ ∠̃_p`, law of
cosines). -/
theorem toponogov_angle (hK : NonnegSectionalCurvature n M) (p : M)
    (u₀ u₁ : TangentSpace 𝓘(ℝ, 𝔼 n) p) (h₀ : u₀ ≠ 0) (h₁ : u₁ ≠ 0)
    (hu₀ : edist p (expMap (E := 𝔼 n) p u₀) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀))
    (hu₁ : edist p (expMap (E := 𝔼 n) p u₁) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁)) :
    Real.arccos (((@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀) ^ 2
        + (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁) ^ 2
        - (edist (expMap (E := 𝔼 n) p u₀) (expMap (E := 𝔼 n) p u₁)).toReal ^ 2) /
        (2 * (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀) * (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁))) ≤
      Real.arccos (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀ u₁ /
        ((@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀) * (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁))) := by
  have h := toponogov_angle_inner hK p u₀ u₁ hu₀ hu₁
  have ha : 0 < @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₀ := norm_pos_iff.2 h₀
  have hb : 0 < @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u₁ := norm_pos_iff.2 h₁
  refine Real.arccos_le_arccos ?_
  rw [div_le_div_iff₀ (mul_pos ha hb) (by positivity)]
  nlinarith [mul_pos ha hb]

end Main

end RicciGeometry
