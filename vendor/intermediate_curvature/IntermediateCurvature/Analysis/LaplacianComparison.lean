module

public import IntermediateCurvature.Analysis.LaplacianDistance2
public import IntermediateCurvature.Analysis.ChengYauEstimate
public import IntermediateCurvature.Geometry.ExpLocalInverse
public import IntermediateCurvature.Geometry.ConjugateSymm
public import IntermediateCurvature.Geometry.RiccatiBound

/-!
# Laplacian comparison for the distance function, barrier form (CY5, L7)

* **`laplacianComparisonBarrier`**: `LaplacianComparisonBarrier n M` holds on every complete,
  connected Riemannian manifold of dimension `n ≥ 1` (Calabi's barrier: for `p ≠ x`, `s = d(p, x)`,
  the minimal geodesic from `x` to `p`, `q` at distance `δ` from `p` on it, and
  `β = δ + ‖V ·‖_q` with `V` a local inverse of `exp_q` near `x`);
* **`chengYau`**, **`norm_rgrad_le`**: the Cheng–Yau gradient estimate and the gradient bound for
  bounded harmonic functions, unconditionally.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix
open scoped Manifold ContDiff Topology ENNReal

namespace IntermediateCurvature

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

/-- The reversed point `q = γ(t₀)`, `θ = -γ'(t₀)` of a minimizing unit segment `γ` from `x`:
`θ` is unit, `exp_q(t₀ θ) = x`, `t₀ θ ∈ segDom q` and `d(q, γ(s)) = s - t₀`. -/
theorem reverse_facts {x : M} {ν : E} (hν : @norm (TangentSpace 𝓘(ℝ, E) x) _ ν = 1) {s t₀ : ℝ}
    (hs : (s • ν : E) ∈ segDom E x) (ht₀ : t₀ ∈ Ioo 0 s) :
    @norm (TangentSpace 𝓘(ℝ, E) (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).1) _
        (-(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2) = 1 ∧
      expMap (E := E) (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).1
        (t₀ • (-(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2) : E) = x ∧
      (t₀ • (-(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2) : E) ∈
        segDom E (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).1 ∧
      edist (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).1
        (expMap (E := E) x (s • ν : E)) = ENNReal.ofReal (s - t₀) := by
  set q : M := (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).1 with hq
  set θ : E := -(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2 with hθdef
  have hrev : ∀ τ, geodesic q θ τ = geodesic x ν (t₀ - τ) := fun τ ↦
    geodesic_reverse (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀ τ
  have hθ : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1 := by
    have h1 := tnorm_geodesicFlow (E := E) x ν t₀
    have h2 : @norm (TangentSpace 𝓘(ℝ, E) q) _
        (-(geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2) =
        @norm (TangentSpace 𝓘(ℝ, E) q) _
          (geodesicFlow (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, E) M) t₀).2 := norm_neg _
    exact h2.trans (h1.trans hν)
  have hxq : expMap (E := E) q (t₀ • θ : E) = x := by
    rw [expMap_smul_eq, hrev, sub_self]
    exact geodesic_zero _ _
  have hqexp : q = expMap (E := E) x (t₀ • ν : E) := (expMap_smul_eq x ν t₀).symm
  have hd := edist_expMap_smul_of_mem_segDom hν hs (a := t₀) (b := s) ⟨ht₀.1.le, ht₀.2.le⟩
    ⟨(ht₀.1.trans ht₀.2).le, le_rfl⟩
  refine ⟨hθ, hxq, ?_, ?_⟩
  · show edist q (expMap (E := E) q (t₀ • θ : E)) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) q) _ (t₀ • θ : E))
    rw [hxq, tnorm_unit_smul q hθ ht₀.1.le, hqexp]
    have h := edist_expMap_smul_of_mem_segDom hν hs (a := t₀) (b := 0) ⟨ht₀.1.le, ht₀.2.le⟩
      ⟨le_rfl, (ht₀.1.trans ht₀.2).le⟩
    rw [expMap_zero_smul, sub_zero, abs_of_pos ht₀.1] at h
    exact h
  · rw [hqexp, hd, abs_sub_comm, abs_of_nonneg (by linarith [ht₀.2])]

/-- The reversed segment, packaged: a base point `q` and a unit `θ ∈ T_qM` with `exp_q(t₀ θ) = x`,
`t₀ θ ∈ segDom q`, `d(q, γ(s)) = s - t₀` and `D exp_q(t₀ θ)` injective. -/
theorem exists_reverse {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {x : M} {ν : E}
    (hν : @norm (TangentSpace 𝓘(ℝ, E) x) _ ν = 1) {s t₀ : ℝ} (hs : (s • ν : E) ∈ segDom E x)
    (ht₀ : t₀ ∈ Ioo 0 s) :
    ∃ (q : M) (θ : E), @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1 ∧
      expMap (E := E) q (t₀ • θ : E) = x ∧ (t₀ • θ : E) ∈ segDom E q ∧
      edist q (expMap (E := E) x (s • ν : E)) = ENNReal.ofReal (s - t₀) ∧
      Injective (dExp q (t₀ • θ : E)) := by
  obtain ⟨h1, h2, h3, h4⟩ := reverse_facts hν hs ht₀
  exact ⟨_, _, h1, h2, h3, h4, injective_dExp_reverse hdim hν hs ht₀⟩

/-- `d(q, exp_q v) ≤ ‖v‖_q`. -/
theorem edist_expMap_le_ofReal (q : M) (v : E) :
    edist q (expMap (E := E) q v) ≤ ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) q) _ v) := by
  have h := riemannianEDist_expMap_le (mem_expDomain_of_completeSpace (E := E) q v)
  rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) q (expMap (E := E) q v)] at h

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M] in
/-- The Gram determinant of the Jacobi fields is positive where `D exp_q(t θ)` is injective
(`w` orthonormal, `t ≠ 0`). -/
theorem det_jacobiGram_pos_of_injective {m : ℕ} {q : M} {θ : E} {w : Fin m → E}
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ (w i) (w j) = if i = j then 1 else 0)
    {t : ℝ} (ht : t ≠ 0) (hinj : Injective (dExp q (t • θ : E))) :
    0 < (jacobiGram (E := E) q θ w t).det := by
  have hon : Orthonormal (E := TangentSpace 𝓘(ℝ, E) q) ℝ w :=
    orthonormal_iff_ite.mpr hw
  have hli : LinearIndependent ℝ (fun i ↦ dExp q (t • θ : E) (w i)) :=
    hon.linearIndependent.map' (dExp q (t • θ : E)).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  have hG : jacobiGramUnit (E := E) q θ w t = Matrix.gram ℝ (fun i ↦ dExp q (t • θ : E) (w i)) := by
    ext i j; rfl
  have hpos : 0 < (jacobiGramUnit (E := E) q θ w t).det := by
    rw [hG]; exact (Matrix.posDef_gram_of_linearIndependent hli).det_pos
  rw [jacobiGram_eq_smul, det_smul]
  exact mul_pos (pow_pos (by positivity) _) hpos

end General

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Choice of `δ`: `0 < δ < s` with `m / (s - δ) ≤ m / s + η`. -/
lemma exists_delta {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (c : ℝ) :
    ∃ δ, 0 < δ ∧ δ < s ∧ c / (s - δ) ≤ c / s + η := by
  have hc : ContinuousAt (fun δ : ℝ ↦ c / (s - δ)) 0 :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using hs.ne')
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), c / (s - δ) < c / s + η :=
    hc.eventually (Iio_mem_nhds (by simp only [sub_zero]; linarith))
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < s := Iio_mem_nhds hs
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  exact ⟨δ, h3, h2, h1.le⟩

/-- **Laplacian comparison, barrier form (Calabi)**: discharges `LaplacianComparisonBarrier`. -/
theorem laplacianComparisonBarrier [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] (hn : 1 ≤ n) : LaplacianComparisonBarrier n M := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro lam hlam hRic p x hxp _ η hη
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  -- the minimizing segment from `x` to `p`
  obtain ⟨v, hvseg, hvexp⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 (m + 1)) x p
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ v := ⟨_, rfl⟩
  have hdxp : edist x p = ENNReal.ofReal s := by rw [← hvexp, hsdef]; exact hvseg
  have hs : 0 < s := by
    refine lt_of_le_of_ne (hsdef ▸ tnorm_nonneg x v) (fun h0 ↦ ?_)
    rw [← h0, ENNReal.ofReal_zero] at hdxp
    exact hxp (edist_eq_zero.mp hdxp)
  have hdist : (edist p x).toReal = s := by rw [edist_comm, hdxp, ENNReal.toReal_ofReal hs.le]
  obtain ⟨ν, hνdef⟩ : ∃ ν : 𝔼 (m + 1), ν = s⁻¹ • v := ⟨_, rfl⟩
  have hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ ν = 1 := by
    rw [hνdef, tnorm_smul, abs_inv, abs_of_pos hs, ← hsdef, inv_mul_cancel₀ hs.ne']
  have hsν : (s • ν : 𝔼 (m + 1)) = v := by
    rw [hνdef, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hsseg : (s • ν : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) x := by rw [hsν]; exact hvseg
  -- the point `q` at distance `δ` from `p` on the segment
  obtain ⟨δ, hδ0, hδs, hδη⟩ := exists_delta hs hη (m : ℝ)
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
  -- the barrier `β = ‖V ·‖_q + δ` at `x = exp_q((s - δ) θ)`
  subst hxq
  refine ⟨fun y ↦ localRadius q V y + δ, hLI.contMDiffAt_two.add contMDiffAt_const, ?_, ?_, ?_, ?_⟩
  · -- `β ≥ d(p, ·)` near `x`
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
    show _ ≤ localRadius q V y + δ
    rw [localRadius]
    linarith
  · -- `β x = d(p, x)`
    rw [hdist]
    show localRadius q V _ + δ = s
    rw [localRadius, hLI.apply_self, tnorm_unit_smul q hθ ht₀.1.le]
    ring
  · -- `|∇β(x)| ≤ 1`
    rw [rgrad_add_const δ (hLI.contMDiffAt_two.mdifferentiableAt two_ne_zero)]
    exact (hLI.norm_rgrad hdim hwθ hdet0).le
  · -- `Δβ(x) ≤ (n-1)/d + √((n-1)λ) + η`
    have hlap : rlap (𝔼 (m + 1)) (fun y ↦ localRadius q V y + δ)
        (expMap (E := 𝔼 (m + 1)) q ((s - δ) • θ : 𝔼 (m + 1))) =
        jacobiMeanCurv (E := 𝔼 (m + 1)) q θ w (s - δ) := by
      have h := rlap_comp (E := 𝔼 (m + 1)) (h := fun t ↦ t + δ)
        (contDiffAt_id.add contDiffAt_const) hLI.contMDiffAt_two
      have hd1 : deriv (fun t : ℝ ↦ t + δ) = fun _ ↦ 1 := funext fun t ↦ by simp
      rw [hd1] at h
      simp only [deriv_const, zero_mul, add_zero, one_mul] at h
      rw [h, hLI.rlap_eq hdim hwθ hdet0]
    rw [hlap, hdist]
    have hm1 : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
    rw [hm1]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have h0 : jacobiMeanCurv (E := 𝔼 (0 + 1)) q θ w (s - δ) = 0 := by
        simp [jacobiMeanCurv, Matrix.trace]
      rw [h0]
      simp only [Nat.cast_zero, zero_div, zero_mul, Real.sqrt_zero, zero_add]
      exact hη.le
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
    have hRic' : ∀ t ∈ Ioo 0 (s - δ + ε), -lam ≤
        (curvTensor (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1)))).ricci
          (radialVel (E := 𝔼 (m + 1)) q θ t) (radialVel (E := 𝔼 (m + 1)) q θ t) := by
      intro t _
      have h1 := ricci_ge_of_ricciGE hRic (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1)))
        (radialVel (E := 𝔼 (m + 1)) q θ t)
      have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1))))
          _ (radialVel (E := 𝔼 (m + 1)) q θ t) = 1 :=
        (norm_dExp_smul_self (hdomU t)).trans hθ
      rw [h2] at h1
      linarith
    have hbound := jacobiMeanCurv_le hm hdim hθ' hw hwθ hlam ht₀.1 (by linarith)
      (fun t _ ↦ hdomU t) hdetT hRic'
    linarith

/-- **Cheng–Yau gradient estimate.** For `v > 0` smooth and harmonic on `B_R(p)` and
`Ric ≥ -λ`, `λ ≥ 0`: `|∇v|² ≤ cyConst n (λR²) / R² · v²` on `B_{R/2}(p)`. -/
theorem chengYau [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
    (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) (hRic : RicciGE n M (-lam)) {p : M} {R : ℝ}
    (hR : 0 < R) {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball p (ENNReal.ofReal R)))
    (hvpos : ∀ y ∈ eball p (ENNReal.ofReal R), 0 < v y)
    (hharm : ∀ y ∈ eball p (ENNReal.ofReal R), rlap (𝔼 n) v y = 0)
    {y : M} (hy : y ∈ eball p (ENNReal.ofReal (R / 2))) :
    ‖rgrad (E := 𝔼 n) v y‖ ^ 2 ≤ cyConst n (lam * R ^ 2) / R ^ 2 * v y ^ 2 :=
  chengYau_of_laplacianComparisonBarrier (laplacianComparisonBarrier hn) hn hlam hRic hR hv hvpos
    hharm hy

/-- **Gradient bound for bounded harmonic functions**: `u` smooth and harmonic on `B_{4r}(x)`,
`|u| ≤ L r` there, `Ric ≥ -ε/r²` with `0 ≤ ε ≤ 1`: `|∇u| ≤ cyGradConst n L` on `B_{2r}(x)`. -/
theorem norm_rgrad_le [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
    (hn : 1 ≤ n) {x : M} {r ε L : ℝ} (hr : 0 < r) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L)
    (hRic : RicciGE n M (-(ε / r ^ 2))) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball x (ENNReal.ofReal (4 * r))))
    (hharm : ∀ y ∈ eball x (ENNReal.ofReal (4 * r)), rlap (𝔼 n) u y = 0)
    (hbd : ∀ y ∈ eball x (ENNReal.ofReal (4 * r)), |u y| ≤ L * r) :
    ∀ y ∈ eball x (ENNReal.ofReal (2 * r)), ‖rgrad (E := 𝔼 n) u y‖ ≤ cyGradConst n L :=
  norm_rgrad_le_of_laplacianComparisonBarrier (laplacianComparisonBarrier hn) hn hr hε0 hε1 hL
    hRic hu hharm hbd

end IntermediateCurvature
