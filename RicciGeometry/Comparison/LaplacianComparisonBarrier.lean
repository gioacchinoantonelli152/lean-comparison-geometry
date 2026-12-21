module

public import RicciGeometry.Comparison.LaplacianComparisonRay
public import RicciGeometry.Comparison.BishopGromovAllK
public import IntermediateCurvature.Analysis.LaplacianComparison
public import IntermediateCurvature.Analysis.MaxPrinciple
public import IntermediateCurvature.PDE.Poisson4
public import IntermediateCurvature.Splitting.Polarization

/-!
# Laplacian comparison in the barrier and viscosity senses (Theorem 7.5(C), (D))

Lecture notes, Theorem 7.5(C), (D) (p. 40; cited, not proved, in the notes: Remark 7.6), with the
corrections ruled by the author on 2026-11-25 (`n ≥ 2`, `M` connected,
only at `q ≠ p` with `r(q) < T_k`, barriers and test functions `C²` near `q`).

Setting: `M` modelled on `𝔼 (m + 1)` (`n = m + 1`, `m > 0`), complete, connected,
`Ric ≥ (n − 1) k` written `RicciGE (m + 1) M (m * k)`, `k : ℝ` arbitrary, `r = distFn p`,
`sn_k = sn k`, `sn_k′ = cs k`; `r(q) < T_k` is written `k ≤ 0 ∨ r q < π / √k`. "`C²` near `q`" is
`ContMDiffAt … 2 h q` (`CMDiffAt 2 h q`; for a finite order this means `C²` on a neighbourhood of
`q`). The neighbourhood `U` of the notes is encoded by `∀ᶠ y in 𝓝 q` (a function on `U` extends
arbitrarily to `M`).

* `laplacianComparison_barrier` (**Theorem 7.5(C)**, Calabi): for `q ≠ p` with `r(q) < T_k` and
  `ε > 0` there is `h`, `C²` near `q`, with `h ≥ r` near `q`, `h(q) = r(q)` and
  `Δh(q) ≤ (n − 1) sn_k′(r(q)) / sn_k(r(q)) + ε`;
* `laplacianComparison_viscosity` (**Theorem 7.5(D)**): for `q ≠ p` with `r(q) < T_k` and every
  `h`, `C²` near `q`, with `h ≤ r` near `q` and `h(q) = r(q)`:
  `Δh(q) ≤ (n − 1) sn_k′(r(q)) / sn_k(r(q))`.

The proof of (C) is Calabi's construction as in `laplacianComparisonBarrier` of
`intermediate_curvature` (shift the base point to `p′` at distance `δ` from `p` on a minimizing
segment, `h = δ + d(p′, ·)` computed through a local inverse of `exp_{p′}`), with the sharp
`κ`-generic bound `jacobiMeanCurv_le_sharp` in place of the `κ ≤ 0` bound. (D) follows from (C):
`h − h_ε` has a local maximum at `q`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix
open scoped Manifold ContDiff Topology ENNReal Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Choice of `δ`: for `F` continuous at `s > 0` and `η > 0`, some `0 < δ < s` has
`F (s - δ) ≤ F s + η`. -/
lemma exists_delta_of_continuousAt {F : ℝ → ℝ} {s η : ℝ} (hF : ContinuousAt F s) (hs : 0 < s)
    (hη : 0 < η) : ∃ δ, 0 < δ ∧ δ < s ∧ F (s - δ) ≤ F s + η := by
  have hc : ContinuousAt (fun δ : ℝ ↦ F (s - δ)) 0 := by
    refine ContinuousAt.comp (g := F) ?_ (continuousAt_const.sub continuousAt_id)
    simpa using hF
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), F (s - δ) < F s + η :=
    hc.eventually (Iio_mem_nhds (by simp only [sub_zero]; linarith))
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < s := Iio_mem_nhds hs
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  exact ⟨δ, h3, h2, h1.le⟩

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- **Theorem 7.5(C) (Laplacian comparison in the barrier sense, Calabi)**, corrected as ruled on
2026-11-25. Let `(Mⁿ, g)`, `n = m + 1 ≥ 2`, be complete and connected with `Ric ≥ (n − 1) k`,
`p ∈ M`, `r = d(p, ·)`. For every `q ≠ p` with `r(q) < T_k` and every `ε > 0` there is `h`, `C²`
near `q`, with `h ≥ r` near `q`, `h(q) = r(q)` and
`Δh(q) ≤ (n − 1) sn_k′(r(q)) / sn_k(r(q)) + ε`. -/
theorem laplacianComparison_barrier [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {k : ℝ}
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
    have hbound := (jacobiMeanCurv_le_sharp hm hdim hθ' hw hwθ ht₀.1 (by linarith)
      (fun t _ ↦ hdomU t) hdetT hRic').2
    exact hbound.trans hδη

/-- **Theorem 7.5(D) (Laplacian comparison in the viscosity sense)**, corrected as ruled on
2026-11-25. Let `(Mⁿ, g)`, `n = m + 1 ≥ 2`, be complete and connected with `Ric ≥ (n − 1) k`,
`p ∈ M`, `r = d(p, ·)`. For every `q ≠ p` with `r(q) < T_k` and every `h`, `C²` near `q`, with
`h ≤ r` near `q` and `h(q) = r(q)`: `Δh(q) ≤ (n − 1) sn_k′(r(q)) / sn_k(r(q))`. -/
theorem laplacianComparison_viscosity [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p x : M) (hxp : x ≠ p)
    (hxT : k ≤ 0 ∨ distFn p x < π / √k) {h : M → ℝ} (hh : CMDiffAt 2 h x)
    (hle : ∀ᶠ y in 𝓝 x, h y ≤ distFn p y) (heq : h x = distFn p x) :
    rlap (𝔼 (m + 1)) h x ≤ m * cs k (distFn p x) / sn k (distFn p x) := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨β, hβ, hβge, hβeq, hβlap⟩ := laplacianComparison_barrier hm hRic p x hxp hxT hη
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
