module

public import RicciGeometry.Analysis.LocalRadiusInverse
public import RicciGeometry.Analysis.LocalBarrierAux
public import RicciGeometry.Analysis.ChengYauLocal
public import RicciGeometry.Manifold.LocalHopfRinow
public import RicciGeometry.Manifold.LocalConjugateSymm
public import RicciGeometry.Manifold.LocalJacobiB

/-!
# Calabi's barrier on a compact closed ball (reading (A) of Theorems 10.4, 11.1-11.3)

* `laplacianComparisonBarrier_of_isCompact`: the statement of `laplacianComparisonBarrier_on`
  (`RicciGeometry/Analysis/ChengYauLocal.lean:99`) with `[CompleteSpace M] [ConnectedSpace M]`
  replaced by `hcpt : IsCompact (closedEBall p (ofReal ρ))`; same proof with the corresponding replacements
  (local Hopf-Rinow, `exists_reverse_of_dom`, `det_jacobiGram_pos_of_dom`,
  `exists_expMap_localInverse_of_dom`, domain facts from openness of `geodesicDomain`);
* `calabiBarrierOn_of_isCompact`: the barrier at every `x ∈ B_ρ(p) \ {p}` (the body of the
  internal predicate `CalabiBarrierOn`, written out).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Calabi's barrier on a compact closed ball** (reading (A)). Localizes
`laplacianComparisonBarrier_on` (`RicciGeometry/Analysis/ChengYauLocal.lean:99`, itself IC
`laplacianComparisonBarrier`, `LaplacianComparison.lean:137`): `[CompleteSpace M]
[ConnectedSpace M]` is replaced by compactness of `B̄_ρ(p)`. -/
theorem laplacianComparisonBarrier_of_isCompact [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {p : M} {ρ : ℝ}
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal ρ)))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal ρ)) (-lam)) {x : M} (hxp : x ≠ p)
    (hxρ : edist p x < ENNReal.ofReal ρ) {η : ℝ} (hη : 0 < η) :
    ∃ β : M → ℝ, CMDiffAt 2 β x ∧
      (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
      ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
      rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal + √(((n : ℝ) - 1) * lam) + η := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  have hxpt : edist x p ≠ ⊤ := by
    rw [edist_comm]; exact (hxρ.trans ENNReal.ofReal_lt_top).ne
  have hKx : IsCompact (closedEBall p (edist x p)) :=
    hcpt.of_isClosed_subset isClosed_closedEBall
      (closedEBall_subset_closedEBall (by rw [edist_comm]; exact hxρ.le))
  obtain ⟨v, hdom1, hvexp, hd, -⟩ := exists_expMap_eq_edist_of_isCompact (E := 𝔼 (m + 1)) hxpt hKx
  have hvseg : v ∈ segDom (𝔼 (m + 1)) x := by
    show edist x (expMap (E := 𝔼 (m + 1)) x v) = _
    rw [hvexp]; exact hd
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ v := ⟨_, rfl⟩
  have hdxp : edist x p = ENNReal.ofReal s := by rw [hsdef]; exact hd
  have hs : 0 < s := by
    refine lt_of_le_of_ne (hsdef ▸ tnorm_nonneg x v) (fun h0 ↦ ?_)
    rw [← h0, ENNReal.ofReal_zero] at hdxp
    exact hxp (edist_eq_zero.mp hdxp)
  have hsρ : s < ρ := by
    rw [edist_comm, hdxp] at hxρ
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hxρ).1
  have hdist : (edist p x).toReal = s := by rw [edist_comm, hdxp, ENNReal.toReal_ofReal hs.le]
  obtain ⟨ν, hνdef⟩ : ∃ ν : 𝔼 (m + 1), ν = s⁻¹ • v := ⟨_, rfl⟩
  have hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ ν = 1 := by
    rw [hνdef, tnorm_smul, abs_inv, abs_of_pos hs, ← hsdef, inv_mul_cancel₀ hs.ne']
  have hsν : (s • ν : 𝔼 (m + 1)) = v := by
    rw [hνdef, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hsseg : (s • ν : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) x := by rw [hsν]; exact hvseg
  have hdoms : s ∈ geodesicDomain x ν := by
    have h1 : (1 : ℝ) ∈ geodesicDomain x (s • ν : 𝔼 (m + 1)) :=
      (congrArg (fun u : 𝔼 (m + 1) ↦ (1 : ℝ) ∈ geodesicDomain x u) hsν).mpr hdom1
    have := (mem_geodesicDomain_smul_iff (p := x) (v := ν) s 1).mp h1
    rwa [mul_one] at this
  obtain ⟨δ, hδ0, hδs, hδη⟩ := exists_delta hs hη (m : ℝ)
  have ht₀ : s - δ ∈ Ioo 0 s := ⟨by linarith, by linarith⟩
  obtain ⟨q, θ, hθ, hxq, hsegq, hqp, hinj, hdomq⟩ := exists_reverse_of_dom hdim hν hsseg hdoms ht₀
  have hpq : edist p q = ENNReal.ofReal δ := by
    rw [edist_comm, ← hvexp, ← hsν, hqp]; congr 1; ring
  have hdom1q : (1 : ℝ) ∈ geodesicDomain q ((s - δ) • θ : 𝔼 (m + 1)) :=
    (mem_geodesicDomain_smul_iff (p := q) (v := θ) (s - δ) 1).mpr (by rwa [mul_one])
  obtain ⟨V, hVs, hVx, hVr, hVl⟩ := exists_expMap_localInverse_of_dom hdom1q hinj
  have hLI : LocalExpInverseOfDom q θ (s - δ) V := ⟨hθ, ht₀.1, hdomq, hVs, hVx, hVl⟩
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
  -- `V y` stays in the domain of `exp_q` near `x`
  have hVdom : ∀ᶠ y in 𝓝 (expMap (E := 𝔼 (m + 1)) q ((s - δ) • θ : 𝔼 (m + 1))),
      (1 : ℝ) ∈ geodesicDomain q (V y) := by
    have hc := hVs.continuousAt
    have hop : {v : 𝔼 (m + 1) | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 (m + 1)) M) ∈
        expDomain (𝔼 (m + 1)) M} ∈ 𝓝 (V (expMap (E := 𝔼 (m + 1)) q ((s - δ) • θ : 𝔼 (m + 1)))) := by
      rw [hVx]
      exact (isOpen_expDomain_fiber (E := 𝔼 (m + 1)) q).mem_nhds (mem_expDomain_iff.mpr hdom1q)
    filter_upwards [hc.eventually hop] with y hy
    exact mem_expDomain_iff.mp hy
  subst hxq
  refine ⟨fun y ↦ localRadiusOfDom q V y + δ, hLI.contMDiffAt_two.add contMDiffAt_const, ?_, ?_,
    ?_, ?_⟩
  · filter_upwards [hVr, hVdom] with y hy hyd
    have h1 : edist p y ≤ ENNReal.ofReal δ +
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) q) _ (V y)) := by
      calc edist p y ≤ edist p q + edist q y := edist_triangle _ _ _
        _ ≤ _ := by
          rw [hpq]
          gcongr
          conv_lhs => rw [← hy]
          exact edist_expMap_le_ofReal_of_dom q (V y) hyd
    rw [← ENNReal.ofReal_add hδ0.le (tnorm_nonneg q _)] at h1
    have h2 := ENNReal.toReal_le_of_le_ofReal (by linarith [tnorm_nonneg q (V y)]) h1
    show _ ≤ localRadiusOfDom q V y + δ
    rw [localRadiusOfDom]
    linarith
  · rw [hdist]
    show localRadiusOfDom q V _ + δ = s
    rw [localRadiusOfDom, hLI.apply_self, tnorm_unit_smul q hθ ht₀.1.le]
    ring
  · rw [rgrad_add_const δ (hLI.contMDiffAt_two.mdifferentiableAt two_ne_zero)]
    exact (hLI.norm_rgrad hdim hwθ hdet0).le
  · have hlap : rlap (𝔼 (m + 1)) (fun y ↦ localRadiusOfDom q V y + δ)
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
    -- the domain of `θ` contains `[0, s - δ]` and a neighbourhood of `s - δ`
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.mp (isOpen_geodesicDomain q θ) (s - δ) hdomq
    have hdomU : ∀ ε, ε < ε₁ → ∀ t ∈ Ioo 0 (s - δ + ε), t ∈ geodesicDomain q θ := by
      intro ε hε t ht
      rcases le_or_gt t (s - δ) with h | h
      · exact (ordConnected_geodesicDomain q θ).out (zero_mem_geodesicDomain q θ) hdomq
          ⟨ht.1.le, h⟩
      · refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [ht.2]
    have hDc : ContinuousAt (fun t ↦ (jacobiGram (E := 𝔼 (m + 1)) q θ w t).det) (s - δ) := by
      refine (continuous_id.matrix_det).continuousAt.comp ?_
      exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        (hasDerivAt_jacobiGram hdomq i j).continuousAt
    obtain ⟨ε₀, hε₀, hεD⟩ := Metric.eventually_nhds_iff.mp (hDc.eventually (lt_mem_nhds hdet0))
    set ε := min (min ε₀ (ε₁ / 2)) ((ρ - s) / 2) with hεdef
    have hε : 0 < ε := lt_min (lt_min hε₀ (by linarith)) (by linarith)
    have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hεε₁ : ε < ε₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
      (by linarith)
    have hερ : ε ≤ (ρ - s) / 2 := min_le_right _ _
    have hdetT : ∀ t ∈ Ioo 0 (s - δ + ε), 0 < (jacobiGram (E := 𝔼 (m + 1)) q θ w t).det := by
      intro t ht
      rcases lt_or_ge t (s - δ) with h | h
      · exact det_jacobiGram_pos_of_dom hdim hθ hw hwθ hsegq hdomq ⟨ht.1, h⟩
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
      intro t ht
      have htd : t ∈ geodesicDomain q θ := hdomU ε hεε₁ t ht
      have hmem : expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1)) ∈
          eball p (ENNReal.ofReal ρ) := by
        rw [mem_eball']
        calc edist p (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1)))
            ≤ edist p q + edist q (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1))) :=
              edist_triangle _ _ _
          _ ≤ ENNReal.ofReal δ + ENNReal.ofReal t := by
              rw [hpq]
              gcongr
              have h := edist_expMap_le_ofReal_of_dom q (t • θ : 𝔼 (m + 1))
                ((mem_geodesicDomain_smul_iff (p := q) (v := θ) t 1).mpr (by rwa [mul_one]))
              rwa [tnorm_unit_smul q hθ ht.1.le] at h
          _ = ENNReal.ofReal (δ + t) := (ENNReal.ofReal_add hδ0.le ht.1.le).symm
          _ < ENNReal.ofReal ρ := by
              rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
              linarith [ht.2]
      have h1 := ricci_ge_of_ricciGEOn hRic hmem (radialVel (E := 𝔼 (m + 1)) q θ t)
      have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1))))
          _ (radialVel (E := 𝔼 (m + 1)) q θ t) = 1 :=
        (norm_dExp_smul_self htd).trans hθ
      rw [h2] at h1
      linarith
    have hbound := jacobiMeanCurv_le hm hdim hθ' hw hwθ hlam ht₀.1 (by linarith)
      (fun t ht ↦ hdomU ε hεε₁ t ht) hdetT hRic'
    linarith

/-- **Calabi's barrier family on `B_ρ(p) \ {p}`**, reading (A): the conclusion of
`laplacianComparisonBarrier_of_isCompact` for every `x`, written out (it is the body of the
internal predicate `CalabiBarrierOn n M p ρ lam`). -/
theorem calabiBarrierOn_of_isCompact [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {p : M} {ρ : ℝ}
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal ρ)))
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal ρ)) (-lam)) :
    ∀ x, x ≠ p → edist p x < ENNReal.ofReal ρ → ∀ η : ℝ, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧
        (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
        ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
        rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal + √(((n : ℝ) - 1) * lam) + η :=
  fun _ hxp hxρ _ hη ↦ laplacianComparisonBarrier_of_isCompact hn hlam hcpt hRic hxp hxρ hη

end RicciGeometry
