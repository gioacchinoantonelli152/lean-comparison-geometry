module

public import RicciGeometry.Comparison.LaplacianComparisonPointwise
public import RicciGeometry.Comparison.LaplacianComparisonBarrier

/-!
# Laplacian comparison (A), (C), (D) in every dimension `n ≥ 1`

Lecture notes, Theorem 7.5(A), (C), (D) (p. 40), with the corrections ruled by the author on
2026-11-25 (`M` connected, `q ≠ p`, `r(q) < T_k`, test functions `C²` near
`q`), **without** the restriction `n ≥ 2`.

Setting: `M` modelled on `𝔼 (m + 1)` (`n = m + 1 ≥ 1`, `m : ℕ` arbitrary), complete, connected,
`Ric ≥ (n − 1) k` written `RicciGE (m + 1) M (m * k)`, `r = distFn p`.

For `m > 0` these are `laplacianComparison_pointwise`, `laplacianComparison_barrier`,
`laplacianComparison_viscosity`. For `m = 0` (`n = 1`) the same Jacobi-field computation applies
with an empty frame of `θ^⊥`: the mean curvature `½ tr(G⁻¹ G′)` of a `0 × 0` Gram matrix is `0`
(`jacobiMeanCurv_of_eq_zero`), and the right-hand side `(n − 1) sn_k′/sn_k` is `0` as well.

* `laplacianComparison_pointwise_all` (**Theorem 7.5(A)**, every `n ≥ 1`);
* `laplacianComparison_barrier_all` (**Theorem 7.5(C)**, every `n ≥ 1`);
* `laplacianComparison_viscosity_all` (**Theorem 7.5(D)**, every `n ≥ 1`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix
open scoped Manifold ContDiff Topology ENNReal Real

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

/-- In dimension `1` (`m = 0`) the frame of `θ^⊥` is empty and the mean curvature
`½ tr(G⁻¹ G′)` of the `0 × 0` Gram matrix vanishes. -/
lemma jacobiMeanCurv_of_eq_zero (hm : m = 0) (q : M) (θ : 𝔼 (m + 1))
    (w : Fin m → 𝔼 (m + 1)) (t : ℝ) : jacobiMeanCurv (E := 𝔼 (m + 1)) q θ w t = 0 := by
  subst hm
  simp [jacobiMeanCurv, Matrix.trace]

/-- **Theorem 7.5(A) (Laplacian comparison, pointwise on `U_p ∖ {p}`)**, every dimension
`n = m + 1 ≥ 1`, corrected as ruled on 2026-11-25 (`M` connected). Let `(Mⁿ, g)` be a complete
connected Riemannian manifold with `Ric ≥ (n − 1) k`, `k ∈ ℝ`, `p ∈ M`, `r = d(p, ·)`. At every
`x ∈ U_p ∖ {p}`, `r` is smooth at `x` and `Δr(x) ≤ (n − 1) sn_k′(r(x)) / sn_k(r(x))`. -/
theorem laplacianComparison_pointwise_all [CompleteSpace M] [ConnectedSpace M] {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p : M) {x : M}
    (hx : x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    (hxp : x ≠ p) :
    ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      rlap (𝔼 (m + 1)) (distFn p) x ≤ m * cs k (distFn p x) / sn k (distFn p x) := by
  obtain ⟨v, hv, rfl⟩ := hx
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  set t₀ := @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v with ht₀def
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hxp (expMap_zero p)
  have ht₀ : 0 < t₀ := lt_of_le_of_ne (tnorm_nonneg p v) (Ne.symm ((tnorm_eq_zero p).not.mpr hv0))
  have hdist : distFn p (expMap (E := 𝔼 (m + 1)) p v) = t₀ := by
    rw [distFn, show edist p (expMap (E := 𝔼 (m + 1)) p v) = _ from segInt_subset_segDom hv,
      ENNReal.toReal_ofReal ht₀.le]
  set θ : 𝔼 (m + 1) := t₀⁻¹ • v with hθdef
  have hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1 := by
    rw [hθdef, tnorm_smul, abs_inv, abs_of_pos ht₀, ← ht₀def, inv_mul_cancel₀ ht₀.ne']
  have hvθ : (t₀ • θ : 𝔼 (m + 1)) = v := by
    rw [hθdef, smul_smul, mul_inv_cancel₀ ht₀.ne', one_smul]
  obtain ⟨s, hs1, hsv⟩ := hv
  have hT : ((s * t₀) • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by
    rw [← smul_smul, hvθ]; exact hsv
  have hlt : t₀ < s * t₀ := lt_mul_left ht₀ hs1
  have hinj := injective_dExp_of_segDom hdim hθ hT ⟨ht₀, hlt⟩
  obtain ⟨V, hVs, hVx, -, hVl⟩ := exists_expMap_localInverse hinj
  have hLI : LocalExpInverse p θ t₀ V := ⟨hθ, ht₀, hVs, hVx, hVl⟩
  have hvI : (t₀ • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := by
    rw [hvθ]; exact ⟨s, hs1, hsv⟩
  have heq := distFn_eventuallyEq_localRadius hvI hVl
  rw [hdist, ← hvθ]
  refine ⟨hLI.contMDiffAt.congr_of_eventuallyEq heq, ?_⟩
  rw [rlap_congr hLI.contMDiffAt_two heq]
  -- an orthonormal frame of `θ^⊥`
  obtain ⟨f, hf⟩ := exists_orthonormal_frame' hdim p hθ
  obtain ⟨w, hwdef⟩ : ∃ w : Fin m → 𝔼 (m + 1), w = fun i ↦ f i.succ := ⟨_, rfl⟩
  have hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) (w j) =
      if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.mp f.orthonormal i.succ j.succ
    simpa [hwdef, Fin.succ_inj] using this
  have hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ (w i) = 0 := by
    intro i
    have := orthonormal_iff_ite.mp f.orthonormal 0 i.succ
    rw [hf] at this
    simpa [hwdef, (Fin.succ_ne_zero i).symm] using this
  have hdet : ∀ t ∈ Ioo 0 (s * t₀), 0 < (jacobiGram (E := 𝔼 (m + 1)) p θ w t).det :=
    fun t ht ↦ det_jacobiGram_pos hdim hθ hw hwθ hT ht
  rw [hLI.rlap_eq hdim hwθ (hdet t₀ ⟨ht₀, hlt⟩)]
  have hdomU : ∀ t : ℝ, t ∈ geodesicDomain p θ := fun t ↦ by
    rw [geodesicDomain_eq_univ]; trivial
  have hθ' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ θ = 1 := by
    have h1 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ _ θ
    rw [hθ, one_pow] at h1
    exact h1
  have hRic' : ∀ t ∈ Ioo 0 (s * t₀), (m : ℝ) * k ≤
      (curvTensor (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))).ricci
        (radialVel (E := 𝔼 (m + 1)) p θ t) (radialVel (E := 𝔼 (m + 1)) p θ t) := by
    intro t _
    have h1 := ricci_ge_of_ricciGE hRic (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))
      (radialVel (E := 𝔼 (m + 1)) p θ t)
    have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
        (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))) _
        (radialVel (E := 𝔼 (m + 1)) p θ t) = 1 :=
      (norm_dExp_smul_self (hdomU t)).trans hθ
    rw [h2, one_pow, mul_one] at h1
    exact_mod_cast h1
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · rw [jacobiMeanCurv_of_eq_zero hm0, hm0]; simp
  · exact (jacobiMeanCurv_le_sharp hm hdim hθ' hw hwθ ht₀ hlt (fun t _ ↦ hdomU t) hdet hRic').2

/-- **Theorem 7.5(C) (Laplacian comparison in the barrier sense, Calabi)**, every dimension
`n = m + 1 ≥ 1`, corrected as ruled on 2026-11-25. Let `(Mⁿ, g)` be complete and connected with
`Ric ≥ (n − 1) k`, `p ∈ M`, `r = d(p, ·)`. For every `q ≠ p` with `r(q) < T_k` and every `ε > 0`
there is `h`, `C²` near `q`, with `h ≥ r` near `q`, `h(q) = r(q)` and
`Δh(q) ≤ (n − 1) sn_k′(r(q)) / sn_k(r(q)) + ε`. -/
theorem laplacianComparison_barrier_all [CompleteSpace M] [ConnectedSpace M] {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p x : M) (hxp : x ≠ p)
    (hxT : k ≤ 0 ∨ distFn p x < π / √k) {η : ℝ} (hη : 0 < η) :
    ∃ h : M → ℝ, CMDiffAt 2 h x ∧ (∀ᶠ y in 𝓝 x, distFn p y ≤ h y) ∧ h x = distFn p x ∧
      rlap (𝔼 (m + 1)) h x ≤ m * cs k (distFn p x) / sn k (distFn p x) + η := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  -- the minimizing segment from `x` to `p`
  obtain ⟨v, hvseg, hvexp⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 (m + 1)) x p
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ v := ⟨_, rfl⟩
  have hdxp : edist x p = ENNReal.ofReal s := by rw [← hvexp, hsdef]; exact hvseg
  have hs : 0 < s := by
    refine lt_of_le_of_ne (hsdef ▸ tnorm_nonneg x v) (fun h0 ↦ ?_)
    rw [← h0, ENNReal.ofReal_zero] at hdxp
    exact hxp (edist_eq_zero.mp hdxp)
  have hdist : distFn p x = s := by
    rw [distFn, edist_comm, hdxp, ENNReal.toReal_ofReal hs.le]
  rw [hdist] at hxT ⊢
  have hsn : 0 < sn k s := sn_pos_of_lt_modelRadius hs hxT
  obtain ⟨ν, hνdef⟩ : ∃ ν : 𝔼 (m + 1), ν = s⁻¹ • v := ⟨_, rfl⟩
  have hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ ν = 1 := by
    rw [hνdef, tnorm_smul, abs_inv, abs_of_pos hs, ← hsdef, inv_mul_cancel₀ hs.ne']
  have hsν : (s • ν : 𝔼 (m + 1)) = v := by
    rw [hνdef, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hsseg : (s • ν : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) x := by rw [hsν]; exact hvseg
  -- the shift `δ` of the base point
  have hFc : ContinuousAt (fun t ↦ (m : ℝ) * cs k t / sn k t) s :=
    (continuousAt_const.mul (continuous_cs k).continuousAt).div (continuous_sn k).continuousAt
      hsn.ne'
  obtain ⟨δ, hδ0, hδs, hδη⟩ := exists_delta_of_continuousAt hFc hs hη
  have ht₀ : s - δ ∈ Ioo 0 s := ⟨by linarith, by linarith⟩
  obtain ⟨q, θ, hθ, hxq, hsegq, hqp, hinj⟩ := exists_reverse hdim hν hsseg ht₀
  have hpq : edist p q = ENNReal.ofReal δ := by
    rw [edist_comm, ← hvexp, ← hsν, hqp]; congr 1; ring
  obtain ⟨V, hVs, hVx, hVr, hVl⟩ := exists_expMap_localInverse hinj
  have hLI : LocalExpInverse q θ (s - δ) V := ⟨hθ, ht₀.1, hVs, hVx, hVl⟩
  -- an orthonormal frame of `θ^⊥`
  obtain ⟨f, hf⟩ := exists_orthonormal_frame' hdim q hθ
  obtain ⟨w, hwdef⟩ : ∃ w : Fin m → 𝔼 (m + 1), w = fun i ↦ f i.succ := ⟨_, rfl⟩
  have hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ (w i) (w j) =
      if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.mp f.orthonormal i.succ j.succ
    simpa [hwdef, Fin.succ_inj] using this
  have hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ (w i) = 0 := by
    intro i
    have := orthonormal_iff_ite.mp f.orthonormal 0 i.succ
    rw [hf] at this
    simpa [hwdef, (Fin.succ_ne_zero i).symm] using this
  have hdet0 : 0 < (jacobiGram (E := 𝔼 (m + 1)) q θ w (s - δ)).det :=
    det_jacobiGram_pos_of_injective hw ht₀.1.ne' hinj
  -- the barrier `h = ‖V ·‖_q + δ` at `x = exp_q((s - δ) θ)`
  subst hxq
  refine ⟨fun y ↦ localRadius q V y + δ, hLI.contMDiffAt_two.add contMDiffAt_const, ?_, ?_, ?_⟩
  · -- `h ≥ d(p, ·)` near `x`
    filter_upwards [hVr] with y hy
    have h1 : edist p y ≤ ENNReal.ofReal δ +
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ (V y)) := by
      calc edist p y ≤ edist p q + edist q y := edist_triangle _ _ _
        _ ≤ _ := by
          rw [hpq]
          gcongr
          conv_lhs => rw [← hy]
          exact edist_expMap_le_ofReal q (V y)
    rw [← ENNReal.ofReal_add hδ0.le (tnorm_nonneg q _)] at h1
    have h2 := ENNReal.toReal_le_of_le_ofReal (by linarith [tnorm_nonneg q (V y)]) h1
    show distFn p y ≤ localRadius q V y + δ
    rw [localRadius, distFn]
    linarith
  · -- `h x = d(p, x)`
    show localRadius q V _ + δ = s
    rw [localRadius, hLI.apply_self, tnorm_unit_smul q hθ ht₀.1.le]
    ring
  · -- `Δh(x) ≤ m cs_k(s) / sn_k(s) + η`
    have hlap : rlap (𝔼 (m + 1)) (fun y ↦ localRadius q V y + δ)
        (expMap (E := 𝔼 (m + 1)) q ((s - δ) • θ : 𝔼 (m + 1))) =
        jacobiMeanCurv (E := 𝔼 (m + 1)) q θ w (s - δ) := by
      have h := rlap_comp (E := 𝔼 (m + 1)) (h := fun t ↦ t + δ)
        (contDiffAt_id.add contDiffAt_const) hLI.contMDiffAt_two
      have hd1 : deriv (fun t : ℝ ↦ t + δ) = fun _ ↦ 1 := funext fun t ↦ by simp
      rw [hd1] at h
      simp only [deriv_const, zero_mul, add_zero, one_mul] at h
      rw [h, hLI.rlap_eq hdim hwθ hdet0]
    rw [hlap]
    -- `det G > 0` slightly beyond `t₀ = s - δ`
    have hdomU : ∀ t : ℝ, t ∈ geodesicDomain q θ := fun t ↦ by
      rw [geodesicDomain_eq_univ]; trivial
    have hDc : Continuous fun t ↦ (jacobiGram (E := 𝔼 (m + 1)) q θ w t).det := by
      refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
      exact continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_jacobiGram (hdomU t) i j).continuousAt
    obtain ⟨ε, hε, hεD⟩ := Metric.eventually_nhds_iff.mp
      (hDc.continuousAt.eventually (lt_mem_nhds hdet0))
    have hdetT : ∀ t ∈ Ioo 0 (s - δ + ε), 0 < (jacobiGram (E := 𝔼 (m + 1)) q θ w t).det := by
      intro t ht
      rcases lt_or_ge t (s - δ) with h | h
      · exact det_jacobiGram_pos hdim hθ hw hwθ hsegq ⟨ht.1, h⟩
      · refine hεD ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [ht.2]
    have hθ' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ θ θ = 1 := by
      have h1 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ _ θ
      rw [hθ, one_pow] at h1
      exact h1
    have hRic' : ∀ t ∈ Ioo 0 (s - δ + ε), (m : ℝ) * k ≤
        (curvTensor (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1)))).ricci
          (radialVel (E := 𝔼 (m + 1)) q θ t) (radialVel (E := 𝔼 (m + 1)) q θ t) := by
      intro t _
      have h1 := ricci_ge_of_ricciGE hRic (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1)))
        (radialVel (E := 𝔼 (m + 1)) q θ t)
      have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
          (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1)))) _
          (radialVel (E := 𝔼 (m + 1)) q θ t) = 1 :=
        (norm_dExp_smul_self (hdomU t)).trans hθ
      rw [h2, one_pow, mul_one] at h1
      exact_mod_cast h1
    have hbound : jacobiMeanCurv (E := 𝔼 (m + 1)) q θ w (s - δ) ≤
        m * cs k (s - δ) / sn k (s - δ) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm
      · rw [jacobiMeanCurv_of_eq_zero hm0, hm0]; simp
      · exact (jacobiMeanCurv_le_sharp hm hdim hθ' hw hwθ ht₀.1 (by linarith)
          (fun t _ ↦ hdomU t) hdetT hRic').2
    exact hbound.trans hδη

/-- **Theorem 7.5(D) (Laplacian comparison in the viscosity sense)**, every dimension
`n = m + 1 ≥ 1`, corrected as ruled on 2026-11-25. Let `(Mⁿ, g)` be complete and connected with
`Ric ≥ (n − 1) k`, `p ∈ M`, `r = d(p, ·)`. For every `x ≠ p` with `r(x) < T_k` and every `h`, `C²`
near `x`, with `h ≤ r` near `x` and `h(x) = r(x)`: `Δh(x) ≤ (n − 1) sn_k′(r(x)) / sn_k(r(x))`. -/
theorem laplacianComparison_viscosity_all [CompleteSpace M] [ConnectedSpace M] {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p x : M) (hxp : x ≠ p)
    (hxT : k ≤ 0 ∨ distFn p x < π / √k) {h : M → ℝ} (hh : CMDiffAt 2 h x)
    (hle : ∀ᶠ y in 𝓝 x, h y ≤ distFn p y) (heq : h x = distFn p x) :
    rlap (𝔼 (m + 1)) h x ≤ m * cs k (distFn p x) / sn k (distFn p x) := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨β, hβ, hβge, hβeq, hβlap⟩ := laplacianComparison_barrier_all hRic p x hxp hxT hη
  set F : M → ℝ := h + fun y ↦ (-1 : ℝ) * β y with hFdef
  have hβ' : CMDiffAt 2 (fun y ↦ (-1 : ℝ) * β y) x := contMDiffAt_const.mul hβ
  have hmax : IsLocalMax F x := by
    filter_upwards [hle, hβge] with y h1 h2
    simp only [hFdef, Pi.add_apply]
    rw [heq, ← hβeq]
    linarith
  have hF := rlap_nonpos_of_isLocalMax (hh.add hβ') hmax
  rw [PDE.rlap_add_apply hh hβ', rlap_const_mul_apply (-1) hβ] at hF
  linarith

end RicciGeometry
