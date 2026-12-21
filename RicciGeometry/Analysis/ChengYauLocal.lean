module

public import IntermediateCurvature.Analysis.LaplacianComparison
public import IntermediateCurvature.Analysis.ChengYauPoisson
public import RicciGeometry.Manifold.OpenCurvature
public import RicciGeometry.Manifold.OpenVolume
public import RicciGeometry.Manifold.ComponentRiemannian
public import RicciGeometry.Analysis.Poincare

/-!
# Cheng–Yau with a Ricci lower bound on a ball only (lecture notes §11, reading (B))

Support for Theorems 10.4, 11.1–11.3 of the lecture notes (pp. 56–61) in the intermediate reading
(B): `M` complete, the Ricci lower bound assumed only on the ball.

* `RicciGEOn n M S κ`: `Ric ≥ κ` at every point of `S` (the body of
  `IntermediateCurvature.RicciGE` restricted to `x ∈ S`); `ricciGEOn_of_ricciGE`;
* `rlap_inner_rgrad_self_ge_on`: the Bochner inequality at a point of `S`;
* `laplacianComparisonBarrier_on`: Calabi's barrier for `d(p, ·)` at `x` with
  `d(p, x) < ρ`, using the Ricci bound on `B_ρ(p)` only (the proof of
  `IntermediateCurvature.laplacianComparisonBarrier`, the Ricci bound being used only along the
  minimizing segment from `p` to `x`, slightly extended);
* `cy_maxPoint_on`: the estimate at an interior maximum point for `Δv = c v`, `c ≤ 0`
  (`Δ log v = c − |∇ log v|²` and `(c − Q)² ≥ Q²`);
* **`chengYau_on`**: for `M` complete and connected, `Ric ≥ −λ` on `B_R(p)`, `v > 0` smooth on
  `B_R(p)` with `Δv = c v`, `c ≤ 0`: `|∇v|² ≤ cyConst n (λR²) / R² · v²` on the **closed** ball
  `B̄_{R/2}(p)`;
* **`chengYau_on_of_complete`**: the same without `ConnectedSpace M` (reading (B): `M` complete),
  by passing to the connected component of `p` (`ricciGEOn_component`, `component_data`,
  `mem_componentOpens_of_mem_closedEBall`).

Conventions: `RicciGE`/`RicciGEOn` carry no factor `n − 1`; `rlap = div grad`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- `Ric ≥ κ` at every point of `S`: the body of `IntermediateCurvature.RicciGE` for `x ∈ S`. -/
def RicciGEOn (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    (S : Set M) (κ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), κ * ‖v‖ ^ 2 ≤ ∑ i, ⟪riemannCurvature x v (e i) (e i), v⟫

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

theorem ricciGEOn_of_ricciGE {κ : ℝ} (h : RicciGE n M κ) (S : Set M) : RicciGEOn n M S κ :=
  fun x _ e v ↦ h x e v

theorem RicciGEOn.mono {S T : Set M} {κ : ℝ} (h : RicciGEOn n M T κ) (hST : S ⊆ T) :
    RicciGEOn n M S κ :=
  fun x hx e v ↦ h x (hST hx) e v

/-- Pointwise form of a restricted Ricci bound. -/
theorem ricci_ge_of_ricciGEOn {S : Set M} {κ : ℝ} (hRic : RicciGEOn n M S κ) {x : M} (hx : x ∈ S)
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) : κ * ‖v‖ ^ 2 ≤ (curvTensor (E := 𝔼 n) x).ricci v v := by
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = n := finrank_euclideanSpace_fin
  set e := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)).reindex (finCongr hdim)
  rw [← sum_inner_riemannCurvature_eq_ricci x e v]
  exact hRic x hx e v

/-- **Bochner inequality at a point of `S`** under `Ric ≥ κ` on `S`. -/
theorem rlap_inner_rgrad_self_ge_on (hn : 0 < n) {S : Set M} {κ : ℝ} (hRic : RicciGEOn n M S κ)
    {f : M → ℝ} {p : M} (hp : p ∈ S) (hf : CMDiffAt 3 f p) :
    2 / n * rlap (𝔼 n) f p ^ 2 + 2 * ⟪rgrad (E := 𝔼 n) f p, rgrad (E := 𝔼 n) (rlap (𝔼 n) f) p⟫ +
        2 * κ * ‖rgrad (E := 𝔼 n) f p‖ ^ 2 ≤
      rlap (𝔼 n) (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) f z⟫) p := by
  rw [rlap_inner_rgrad_self_of_contMDiffAt hf]
  have h1 := sq_rlap_le (n := n) f p
  have h2 := ricci_ge_of_ricciGEOn hRic hp (rgrad (E := 𝔼 n) f p)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : 2 / n * rlap (𝔼 n) f p ^ 2 ≤ 2 * hsNormSq (rhess (𝔼 n) f p) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    nlinarith
  nlinarith

/-! ### Calabi's barrier with a Ricci bound on a ball -/

/-- **Laplacian comparison, barrier form, Ricci bound on `B_ρ(p)` only.** For `M` complete and
connected, `Ric ≥ −λ` on `B_ρ(p)`, `x ≠ p` with `d(p, x) < ρ` and `η > 0` there is `β`, `C²` at
`x`, with `β ≥ d(p, ·)` near `x`, `β x = d(p, x)`, `|∇β(x)| ≤ 1` and
`Δβ(x) ≤ (n − 1)/d(p, x) + √((n − 1)λ) + η`. -/
theorem laplacianComparisonBarrier_on [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {p : M} {ρ : ℝ}
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal ρ)) (-lam)) {x : M} (hxp : x ≠ p)
    (hxρ : edist p x < ENNReal.ofReal ρ) {η : ℝ} (hη : 0 < η) :
    ∃ β : M → ℝ, CMDiffAt 2 β x ∧
      (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
      ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
      rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal + √(((n : ℝ) - 1) * lam) + η := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨v, hvseg, hvexp⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 (m + 1)) x p
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ v := ⟨_, rfl⟩
  have hdxp : edist x p = ENNReal.ofReal s := by rw [← hvexp, hsdef]; exact hvseg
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
  obtain ⟨δ, hδ0, hδs, hδη⟩ := exists_delta hs hη (m : ℝ)
  have ht₀ : s - δ ∈ Ioo 0 s := ⟨by linarith, by linarith⟩
  obtain ⟨q, θ, hθ, hxq, hsegq, hqp, hinj⟩ := exists_reverse hdim hν hsseg ht₀
  have hpq : edist p q = ENNReal.ofReal δ := by
    rw [edist_comm, ← hvexp, ← hsν, hqp]; congr 1; ring
  obtain ⟨V, hVs, hVx, hVr, hVl⟩ := exists_expMap_localInverse hinj
  have hLI : LocalExpInverse q θ (s - δ) V := ⟨hθ, ht₀.1, hVs, hVx, hVl⟩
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
  subst hxq
  refine ⟨fun y ↦ localRadius q V y + δ, hLI.contMDiffAt_two.add contMDiffAt_const, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hVr] with y hy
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
  · rw [hdist]
    show localRadius q V _ + δ = s
    rw [localRadius, hLI.apply_self, tnorm_unit_smul q hθ ht₀.1.le]
    ring
  · rw [rgrad_add_const δ (hLI.contMDiffAt_two.mdifferentiableAt two_ne_zero)]
    exact (hLI.norm_rgrad hdim hwθ hdet0).le
  · have hlap : rlap (𝔼 (m + 1)) (fun y ↦ localRadius q V y + δ)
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
    have hdomU : ∀ t : ℝ, t ∈ geodesicDomain q θ := fun t ↦ by
      rw [geodesicDomain_eq_univ]; trivial
    have hDc : Continuous fun t ↦ (jacobiGram (E := 𝔼 (m + 1)) q θ w t).det := by
      refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
      exact continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_jacobiGram (hdomU t) i j).continuousAt
    obtain ⟨ε₀, hε₀, hεD⟩ := Metric.eventually_nhds_iff.mp
      (hDc.continuousAt.eventually (lt_mem_nhds hdet0))
    set ε := min ε₀ ((ρ - s) / 2) with hεdef
    have hε : 0 < ε := lt_min hε₀ (by linarith)
    have hεε₀ : ε ≤ ε₀ := min_le_left _ _
    have hερ : ε ≤ (ρ - s) / 2 := min_le_right _ _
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
      intro t ht
      have hmem : expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1)) ∈
          eball p (ENNReal.ofReal ρ) := by
        rw [mem_eball']
        calc edist p (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1)))
            ≤ edist p q + edist q (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1))) :=
              edist_triangle _ _ _
          _ ≤ ENNReal.ofReal δ + ENNReal.ofReal t := by
              rw [hpq]
              gcongr
              have h := edist_expMap_le_ofReal q (t • θ : 𝔼 (m + 1))
              rwa [tnorm_unit_smul q hθ ht.1.le] at h
          _ = ENNReal.ofReal (δ + t) := (ENNReal.ofReal_add hδ0.le ht.1.le).symm
          _ < ENNReal.ofReal ρ := by
              rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
              linarith [ht.2]
      have h1 := ricci_ge_of_ricciGEOn hRic hmem (radialVel (E := 𝔼 (m + 1)) q θ t)
      have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) q (t • θ : 𝔼 (m + 1))))
          _ (radialVel (E := 𝔼 (m + 1)) q θ t) = 1 :=
        (norm_dExp_smul_self (hdomU t)).trans hθ
      rw [h2] at h1
      linarith
    have hbound := jacobiMeanCurv_le hm hdim hθ' hw hwθ hlam ht₀.1 (by linarith)
      (fun t _ ↦ hdomU t) hdetT hRic'
    linarith

/-! ### The estimate at a maximum point, `Δv = c v` with `c ≤ 0` -/

/-- For `v > 0` with `Δv = c v` at `y`: `Δ log v = c − |∇ log v|²`. -/
theorem rlap_log_of_rlap_eq_mul {v : M → ℝ} {y : M} (hv : CMDiffAt 2 v y) (hpos : 0 < v y)
    {c : ℝ} (hΔ : rlap (𝔼 n) v y = c * v y) :
    rlap (𝔼 n) (fun z ↦ Real.log (v z)) y = -cyQ n v y + c := by
  rw [rlap_log_of_rlap_eq hv hpos hΔ, mul_div_assoc, div_self hpos.ne', mul_one]
  ring

/-- **Cheng–Yau at a maximum point**, `Δv = c v`, `c ≤ 0`, Ricci bound on `U` only. -/
theorem cy_maxPoint_on (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam) {U : Set M} (hU : IsOpen U)
    (hRic : RicciGEOn n M U (-lam)) {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v U)
    (hvpos : ∀ y ∈ U, 0 < v y) {c : ℝ} (hc : c ≤ 0) (hΔ : ∀ y ∈ U, rlap (𝔼 n) v y = c * v y)
    {x : M} (hx : x ∈ U) {φ : M → ℝ} (hφ : CMDiffAt 2 φ x) (hφpos : 0 < φ x) (hφ1 : φ x ≤ 1)
    {R c₁ c₄ : ℝ} (hR : 0 < R) (hc₁ : 0 ≤ c₁) (hc₄ : 0 ≤ c₄)
    (hgφ : ‖rgrad (E := 𝔼 n) φ x‖ ^ 2 ≤ c₁ * φ x / R ^ 2)
    (hΔφ : -(c₄ / R ^ 2) ≤ rlap (𝔼 n) φ x)
    (hmax : IsLocalMax (fun y ↦ φ y * cyQ n v y) x) :
    φ x * cyQ n v x * R ^ 2 ≤ n * (n * c₁ + 2 * c₁ + c₄ + 2 * (lam * R ^ 2)) := by
  have hvx : ∀ y ∈ U, CMDiffAt ∞ v y := fun y hy ↦ (hv y hy).contMDiffAt (hU.mem_nhds hy)
  set f : M → ℝ := fun z ↦ Real.log (v z) with hfdef
  have hf : CMDiffAt 3 f x :=
    (Real.contDiffAt_log.mpr (hvpos x hx).ne').comp_contMDiffAt
      ((hvx x hx).of_le (by simp))
  have hgf := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
  have hQ : CMDiffAt 2 (cyQ n v) x := contMDiffAt_inner_two hgf hgf
  have hlapf : rlap (𝔼 n) f =ᶠ[𝓝 x] fun y ↦ -cyQ n v y + c := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact rlap_log_of_rlap_eq_mul ((hvx y hy).of_le (by simp)) (hvpos y hy) (hΔ y hy)
  have hΔf : rlap (𝔼 n) f x = -cyQ n v x + c := hlapf.self_of_nhds
  have hnegQ : MDiffAt (fun y ↦ -cyQ n v y) x := (hQ.mdifferentiableAt two_ne_zero).neg
  have hgΔf : rgrad (E := 𝔼 n) (rlap (𝔼 n) f) x = -rgrad (E := 𝔼 n) (cyQ n v) x := by
    rw [rgrad_congr hlapf, rgrad_add_const c hnegQ, rgrad_neg]
  have hboch := rlap_inner_rgrad_self_ge_on hn hRic hx hf
  rw [hΔf, hgΔf, inner_neg_right, ← real_inner_self_eq_norm_sq] at hboch
  have hQ0 : 0 ≤ cyQ n v x := cyQ_nonneg v x
  have hboch' : 2 / (n : ℝ) * cyQ n v x ^ 2 -
      2 * ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) (cyQ n v) x⟫ - 2 * lam * cyQ n v x ≤
      rlap (𝔼 n) (cyQ n v) x := by
    have e : ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) f x⟫ = cyQ n v x := rfl
    rw [e] at hboch
    have e2 : rlap (𝔼 n) (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) f z⟫) x =
        rlap (𝔼 n) (cyQ n v) x := rfl
    rw [e2] at hboch
    have hsq : cyQ n v x ^ 2 ≤ (-cyQ n v x + c) ^ 2 := by nlinarith
    have hn' : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hsq hn'
    linarith
  have hG2 : CMDiffAt 2 (fun y ↦ φ y * cyQ n v y) x := hφ.mul hQ
  have hgrad0 := rgrad_eq_zero_of_isLocalMax (E := 𝔼 n) (hG2.mdifferentiableAt two_ne_zero) hmax
  rw [rgrad_mul (hφ.mdifferentiableAt two_ne_zero) (hQ.mdifferentiableAt two_ne_zero)] at hgrad0
  have hlap0 := rlap_nonpos_of_isLocalMax hG2 hmax
  rw [rlap_mul hφ hQ] at hlap0
  exact cy_vector (n := (n : ℝ)) (by exact_mod_cast hn) hφpos hφ1 hR hc₁ hc₄ hlam rfl hgrad0
    hlap0 hboch' hgφ hΔφ

/-! ### The cutoff and the estimate -/

/-- The barrier cutoff at a point `x ∈ B_R(p)`, Ricci bound on `B_R(p)` only. -/
theorem exists_cy_barrier_cutoff_on [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {p x : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal R)) (-lam))
    (hx : edist p x < ENNReal.ofReal R) :
    ∃ φ : M → ℝ, CMDiffAt 2 φ x ∧ φ x = cyCutR R (edist p x).toReal ∧
      (∀ᶠ y in 𝓝 x, φ y ≤ cyCutR R (edist p y).toReal) ∧
      ‖rgrad (E := 𝔼 n) φ x‖ ^ 2 ≤ cyC1 * φ x / R ^ 2 ∧
      -(cyC4 n (lam * R ^ 2) / R ^ 2) ≤ rlap (𝔼 n) φ x := by
  have hB := cyB_nonneg
  have hR2 : 0 < R ^ 2 := by positivity
  have hc4 : 0 ≤ cyC4 n (lam * R ^ 2) := cyC4_nonneg n (by positivity)
  set D : M → ℝ := fun y ↦ (edist p y).toReal with hD
  have hDc : Continuous D := continuous_edist_toReal p
  by_cases hA : D x < R / 2
  · have hev : ∀ᶠ y in 𝓝 x, D y < R / 2 := hDc.continuousAt.eventually (Iio_mem_nhds hA)
    have h1 : ∀ y, D y < R / 2 → cyCutR R (D y) = 1 := fun y hy ↦ by
      refine cyCut_eq_one ?_
      rw [div_le_iff₀ hR]; linarith
    refine ⟨fun _ ↦ 1, contMDiffAt_const, (h1 x hA).symm, ?_, ?_, ?_⟩
    · filter_upwards [hev] with y hy
      exact (h1 y hy).ge
    · have h0 : (0 : ℝ) ≤ cyC1 * 1 / R ^ 2 := div_nonneg (by simpa using cyC1_nonneg) hR2.le
      rw [rgrad_const, norm_zero]
      simpa using h0
    · rw [rlap_const]
      have : 0 ≤ cyC4 n (lam * R ^ 2) / R ^ 2 := div_nonneg hc4 hR2.le
      linarith
  · have hDx : R / 2 ≤ D x := not_lt.mp hA
    have hDpos : 0 < D x := by linarith
    have hxp : x ≠ p := by
      rintro rfl
      simp [hD] at hDpos
    obtain ⟨β, hβ, hβge, hβx, hβg, hβΔ⟩ :=
      laplacianComparisonBarrier_on hn hlam hRic hxp hx (η := 1 / R) (by positivity)
    have hψ : ContDiffAt ℝ 2 (cyCutR R) (β x) :=
      (contDiff_cyCutR R).contDiffAt.of_le (by simp)
    refine ⟨fun y ↦ cyCutR R (β y), hψ.comp_contMDiffAt hβ,
      (by rw [hβx] : cyCutR R (β x) = cyCutR R (edist p x).toReal), ?_, ?_, ?_⟩
    · filter_upwards [hβge] with y hy
      exact antitone_cyCutR hR hy
    · obtain ⟨-, hsq, -, -⟩ := cyCut_deriv_bounds (β x / R)
      rw [rgrad_comp (hψ.differentiableAt two_ne_zero) (hβ.mdifferentiableAt two_ne_zero),
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, deriv_cyCutR_apply]
      have hg2 : ‖rgrad (E := 𝔼 n) β x‖ ^ 2 ≤ 1 := by
        have := norm_nonneg (rgrad (E := 𝔼 n) β x)
        nlinarith
      have e : (deriv cyCut (β x / R) / R) ^ 2 = deriv cyCut (β x / R) ^ 2 / R ^ 2 := by
        rw [div_pow]
      rw [e]
      calc deriv cyCut (β x / R) ^ 2 / R ^ 2 * ‖rgrad (E := 𝔼 n) β x‖ ^ 2
          ≤ deriv cyCut (β x / R) ^ 2 / R ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hg2 (by positivity)
        _ ≤ 4 * cyB ^ 2 * cyCut (β x / R) / R ^ 2 := by
            rw [mul_one]; exact div_le_div_of_nonneg_right hsq hR2.le
        _ = cyC1 * cyCutR R (β x) / R ^ 2 := rfl
    · obtain ⟨hneg, -, hdd, habs⟩ := cyCut_deriv_bounds (β x / R)
      rw [rlap_comp hψ hβ, deriv_deriv_cyCutR, deriv_cyCutR_apply, real_inner_self_eq_norm_sq]
      set s := β x / R
      set N := ‖rgrad (E := 𝔼 n) β x‖ ^ 2 with hN
      have hN0 : 0 ≤ N := sq_nonneg _
      have hN1 : N ≤ 1 := by
        have := norm_nonneg (rgrad (E := 𝔼 n) β x)
        nlinarith
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      set A := ((n : ℝ) - 1) / D x + √(((n : ℝ) - 1) * lam) + 1 / R with hAdef
      have hA0 : 0 ≤ A := add_nonneg (add_nonneg (div_nonneg hn1 hDpos.le) (Real.sqrt_nonneg _))
        (by positivity)
      have hAR : A * R ≤ 3 * n + lam * R ^ 2 := by
        have h1 : ((n : ℝ) - 1) / D x * R ≤ 2 * ((n : ℝ) - 1) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
          nlinarith
        have h2 : √(((n : ℝ) - 1) * lam) * R ≤ (((n : ℝ) - 1) + lam * R ^ 2) / 2 := by
          have := sqrt_le_of_amgm hn1 hlam hR
          rw [le_div_iff₀ (by positivity)] at this
          nlinarith
        have h3 : 1 / R * R = 1 := by field_simp
        have e : A * R = ((n : ℝ) - 1) / D x * R + √(((n : ℝ) - 1) * lam) * R + 1 / R * R := by
          rw [hAdef]; ring
        rw [e, h3]
        have hμ0 : 0 ≤ lam * R ^ 2 := by positivity
        linarith
      have t1 : -(2 * cyB) * A / R ≤ deriv cyCut s / R * rlap (𝔼 n) β x := by
        have hd : deriv cyCut s / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hR.le
        have k1 : deriv cyCut s / R * A ≤ deriv cyCut s / R * rlap (𝔼 n) β x :=
          mul_le_mul_of_nonpos_left hβΔ hd
        have k2 : -(2 * cyB) / R * A ≤ deriv cyCut s / R * A := by
          refine mul_le_mul_of_nonneg_right ?_ hA0
          exact div_le_div_of_nonneg_right (neg_le_of_abs_le habs) hR.le
        have e : -(2 * cyB) * A / R = -(2 * cyB) / R * A := by ring
        linarith
      have t2 : -(2 * cyB) / R ^ 2 ≤ deriv (deriv cyCut) s / R ^ 2 * N := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hR2.le
        nlinarith
      have t3 : -(2 * cyB) * (3 * n + lam * R ^ 2) / R ^ 2 ≤ -(2 * cyB) * A / R := by
        have e : -(2 * cyB) * A / R = -(2 * cyB) * (A * R) / R ^ 2 := by
          have hR0 : R ≠ 0 := hR.ne'
          field_simp
        rw [e]
        refine div_le_div_of_nonneg_right ?_ hR2.le
        have : (2 * cyB) * (A * R) ≤ (2 * cyB) * (3 * n + lam * R ^ 2) :=
          mul_le_mul_of_nonneg_left hAR (by positivity)
        linarith
      have e : -(cyC4 n (lam * R ^ 2) / R ^ 2) =
          -(2 * cyB) * (3 * n + lam * R ^ 2) / R ^ 2 + -(2 * cyB) / R ^ 2 := by
        unfold cyC4; ring
      rw [e]
      linarith

/-- **Cheng–Yau gradient estimate, Ricci bound on the ball, `Δv = c v` with `c ≤ 0`.** For `M`
complete and connected, `λ ≥ 0`, `Ric ≥ −λ` on `B_R(p)`, `v > 0` smooth on `B_R(p)` with
`Δv = c v` there (`c ≤ 0`; `c = 0`: harmonic): `|∇v|² ≤ cyConst n (λR²) / R² · v²` on the closed
ball `B̄_{R/2}(p)`. -/
theorem chengYau_on [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
    (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal R)) (-lam)) {c : ℝ} (hc : c ≤ 0)
    {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball p (ENNReal.ofReal R)))
    (hvpos : ∀ y ∈ eball p (ENNReal.ofReal R), 0 < v y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal R), rlap (𝔼 n) v y = c * v y)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal (R / 2))) :
    ‖rgrad (E := 𝔼 n) v y‖ ^ 2 ≤ cyConst n (lam * R ^ 2) / R ^ 2 * v y ^ 2 := by
  set U := eball p (ENNReal.ofReal R) with hUdef
  have hU : IsOpen U := Metric.isOpen_eball
  have hvx : ∀ z ∈ U, CMDiffAt ∞ v z := fun z hz ↦ (hv z hz).contMDiffAt (hU.mem_nhds hz)
  have hR2 : 0 < R ^ 2 := by positivity
  have hC : 0 ≤ cyConst n (lam * R ^ 2) := cyConst_nonneg n (by positivity)
  set D : M → ℝ := fun z ↦ (edist p z).toReal with hD
  have hDc : Continuous D := continuous_edist_toReal p
  have hmemU : ∀ z, D z < R → z ∈ U := fun z hz ↦ by
    rw [hUdef, mem_eball', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p z)]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hz
  have hmemB : D y ≤ R / 2 := by
    rw [mem_closedEBall'] at hy
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  set Q := cyQ n v with hQdef
  have hQc : ∀ z ∈ U, ContinuousAt Q z := fun z hz ↦ by
    have hf : CMDiffAt 3 (fun w ↦ Real.log (v w)) z :=
      (Real.contDiffAt_log.mpr (hvpos z hz).ne').comp_contMDiffAt
        ((hvx z hz).of_le (by simp))
    have hg := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
    exact (contMDiffAt_inner_two hg hg).continuousAt
  set φ : M → ℝ := fun z ↦ cyCutR R (D z) with hφdef
  have hφc : Continuous φ := (contDiff_cyCutR R).continuous.comp hDc
  set G : M → ℝ := fun z ↦ φ z * Q z with hGdef
  set K := closedEBall p (ENNReal.ofReal (3 * R / 4)) with hKdef
  have hK : IsCompact K :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top
  have hKD : ∀ z ∈ K, D z ≤ 3 * R / 4 := fun z hz ↦ by
    rw [hKdef, mem_closedEBall'] at hz
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hKU : K ⊆ U := fun z hz ↦ hmemU z (by linarith [hKD z hz])
  have hGc : ContinuousOn G K := fun z hz ↦
    (hφc.continuousAt.mul (hQc z (hKU hz))).continuousWithinAt
  obtain ⟨x₀, hx₀K, hmaxOn⟩ := hK.exists_isMaxOn ⟨p, mem_closedEBall_self⟩ hGc
  have hGx₀ : G x₀ ≤ cyConst n (lam * R ^ 2) / R ^ 2 := by
    by_cases hpos : 0 < G x₀
    · have hφ₀ : 0 < φ x₀ := by
        by_contra h
        have : φ x₀ = 0 := le_antisymm (not_lt.mp h) (cyCut_nonneg _)
        simp [hGdef, this] at hpos
      have hD₀ : D x₀ < 3 * R / 4 := by
        have := cyCut_pos_lt hφ₀
        rw [div_lt_iff₀ hR] at this
        linarith
      have hloc : ∀ᶠ z in 𝓝 x₀, z ∈ K := by
        filter_upwards [hDc.continuousAt.eventually (Iio_mem_nhds hD₀)] with z hz
        rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p z)]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
      have hx₀U : edist p x₀ < ENNReal.ofReal R := mem_eball'.mp (hKU hx₀K)
      obtain ⟨φ', hφ'2, hφ'x, hφ'le, hφ'g, hφ'Δ⟩ :=
        exists_cy_barrier_cutoff_on hn hlam hR hRic hx₀U
      have hφ'x' : φ' x₀ = φ x₀ := hφ'x
      have hmax' : IsLocalMax (fun z ↦ φ' z * Q z) x₀ := by
        refine Filter.Eventually.mono (hloc.and hφ'le) fun z hz ↦ ?_
        have h1 : φ' z * Q z ≤ φ z * Q z := mul_le_mul_of_nonneg_right hz.2 (cyQ_nonneg v z)
        have h2 : φ z * Q z ≤ φ x₀ * Q x₀ := hmaxOn hz.1
        show φ' z * Q z ≤ φ' x₀ * Q x₀
        rw [hφ'x']
        linarith
      have hφ'pos : 0 < φ' x₀ := by rw [hφ'x']; exact hφ₀
      have hφ'1 : φ' x₀ ≤ 1 := by rw [hφ'x']; exact cyCut_le_one _
      have key := cy_maxPoint_on (by omega) hlam hU hRic hv hvpos hc hΔ (hKU hx₀K) hφ'2 hφ'pos
        hφ'1 hR cyC1_nonneg (cyC4_nonneg n (by positivity)) hφ'g hφ'Δ hmax'
      rw [hφ'x'] at key
      rw [le_div_iff₀ hR2]
      exact key
    · exact (not_lt.mp hpos).trans (div_nonneg hC hR2.le)
  have hyU : y ∈ U := hmemU y (by linarith)
  have hyK : y ∈ K := by
    rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p y)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hφy : φ y = 1 := cyCut_eq_one (by rw [div_le_iff₀ hR]; linarith)
  have hQy : Q y ≤ cyConst n (lam * R ^ 2) / R ^ 2 := by
    have := (hmaxOn hyK).trans hGx₀
    simpa [hGdef, hφy] using this
  have hvy := hvpos y hyU
  rw [hQdef, cyQ_eq ((hvx y hyU).mdifferentiableAt (by simp)) hvy] at hQy
  have e : ‖rgrad (E := 𝔼 n) v y‖ ^ 2 = v y ^ 2 * ((v y)⁻¹ ^ 2 * ‖rgrad (E := 𝔼 n) v y‖ ^ 2) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hvy.ne', one_pow, one_mul]
  rw [e, mul_comm (cyConst n (lam * R ^ 2) / R ^ 2)]
  exact mul_le_mul_of_nonneg_left hQy (sq_nonneg _)

/-! ### Reduction to the connected component (no connectedness hypothesis) -/

section Component

open OpenSubset TopologicalSpace

/-- A Ricci bound on a ball of `M` is a Ricci bound on the same ball of the component of its
centre. -/
theorem ricciGEOn_component {p : M} {r : ℝ≥0∞} {κ : ℝ} (h : RicciGEOn n M (eball p r) κ) :
    RicciGEOn n (componentOpens (𝔼 n) p)
      (eball (⟨p, mem_componentOpens _ p⟩ : componentOpens (𝔼 n) p) r) κ := by
  intro x hx e v
  have hM := h (x : M) hx e v
  have hR : ∀ i, inner ℝ (riemannCurvature x v (e i) (e i)) v =
      inner ℝ (riemannCurvature (x : M) v (e i) (e i) :
        TangentSpace 𝓘(ℝ, 𝔼 n) (x : M)) v := by
    intro i
    rw [riemannCurvature_eq]
    rfl
  simp only [hR]
  exact hM

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
private theorem rgrad_comp_val {U : Opens M} {f : M → ℝ} (x : U) (hf : MDiffAt f (x : M)) :
    rgrad (E := 𝔼 n) (fun y : U ↦ f y) x = rgrad (E := 𝔼 n) f x := by
  refine (eq_rgrad_iff.2 fun v ↦ ?_).symm
  rw [mvfderiv_comp_subtypeVal x hf]
  exact inner_rgrad f (x : M) v

private theorem rhess_comp_val {U : Opens M} {f : M → ℝ} {W : Set M} (hW : IsOpen W)
    (hf : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f W) (x : U) (hx : (x : M) ∈ W) :
    rhess (𝔼 n) (fun y : U ↦ f y) x = rhess (𝔼 n) f x := by
  have hf2 : ∀ y ∈ W, CMDiffAt 2 f y := fun y hy ↦
    (hf.contMDiffAt (hW.mem_nhds hy)).of_le (by simp)
  have hev : rgrad (E := 𝔼 n) (fun y : U ↦ f y) =ᶠ[𝓝 x]
      restrictSection U (rgrad (E := 𝔼 n) f) := by
    have : (Subtype.val ⁻¹' W : Set U) ∈ 𝓝 x := (hW.preimage continuous_subtype_val).mem_nhds hx
    filter_upwards [this] with y hy
    exact rgrad_comp_val y ((hf2 y hy).mdifferentiableAt (by simp))
  have hcomp : CMDiffAt 2 (fun y : U ↦ f y) x :=
    (hf2 x hx).comp x (contMDiff_subtype_val x)
  have hX : MDiffAt (T% (rgrad (E := 𝔼 n) (fun y : U ↦ f y))) x := mdifferentiableAt_rgrad hcomp
  have hY : MDiffAt (T% (restrictSection U (rgrad (E := 𝔼 n) f))) x :=
    (mdifferentiableAt_restrict_section_iff _ x).2 (mdifferentiableAt_rgrad (hf2 x hx))
  have h1M : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  ext a
  rw [rhess_apply, cov_congr hX hY hev]
  exact leviCivitaConnection_restrictSection x (mdifferentiableAt_rgrad (hf2 x hx)) a

/-- The Laplacian on an open subset is the Laplacian on `M`. -/
private theorem rlap_comp_val {U : Opens M} {f : M → ℝ} {W : Set M} (hW : IsOpen W)
    (hf : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f W) (x : U) (hx : (x : M) ∈ W) :
    rlap (𝔼 n) (fun y : U ↦ f y) x = rlap (𝔼 n) f x := by
  rw [rlap_eq_trace_rhess, rlap_eq_trace_rhess, rhess_comp_val hW hf x hx]
  rfl

/-- The data of a function on a ball of `M` pass to the same ball of the component of the
centre: smoothness, positivity and `Δv = c v`. -/
theorem component_data {p : M} {R c : ℝ} {v : M → ℝ}
    (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball p (ENNReal.ofReal R)))
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal R), rlap (𝔼 n) v y = c * v y) :
    ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun z : componentOpens (𝔼 n) p ↦ v z)
        (eball (⟨p, mem_componentOpens _ p⟩ : componentOpens (𝔼 n) p) (ENNReal.ofReal R)) ∧
      ∀ z ∈ eball (⟨p, mem_componentOpens _ p⟩ : componentOpens (𝔼 n) p) (ENNReal.ofReal R),
        rlap (𝔼 n) (fun z : componentOpens (𝔼 n) p ↦ v z) z = c * v z := by
  refine ⟨hv.comp contMDiff_subtype_val.contMDiffOn (fun z hz ↦ hz), fun z hz ↦ ?_⟩
  rw [rlap_comp_val isOpen_eball hv z hz]
  exact hΔ z hz

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- A point of the closed ball `B̄_r(p)`, `r < ∞`, lies in the component of `p`. -/
theorem mem_componentOpens_of_mem_closedEBall [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] {p y : M}
    {r : ℝ≥0∞} (hr : r ≠ ⊤) (hy : y ∈ closedEBall p r) : y ∈ componentOpens (𝔼 n) p := by
  have : y ∈ Subtype.val '' closedEBall
      (⟨p, mem_componentOpens _ p⟩ : componentOpens (𝔼 n) p) r := by
    rw [image_closedEBall_component _ 𝓘(ℝ, 𝔼 n) p hr]
    exact hy
  obtain ⟨y', -, rfl⟩ := this
  exact y'.2

/-- **Cheng–Yau, Ricci bound on the ball, `M` complete (not necessarily connected).** As
`chengYau_on`, without `ConnectedSpace M` (applied on the connected component of `p`). -/
theorem chengYau_on_of_complete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
    (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal R)) (-lam)) {c : ℝ} (hc : c ≤ 0)
    {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball p (ENNReal.ofReal R)))
    (hvpos : ∀ y ∈ eball p (ENNReal.ofReal R), 0 < v y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal R), rlap (𝔼 n) v y = c * v y)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal (R / 2))) :
    ‖rgrad (E := 𝔼 n) v y‖ ^ 2 ≤ cyConst n (lam * R ^ 2) / R ^ 2 * v y ^ 2 := by
  have hyC := mem_componentOpens_of_mem_closedEBall (n := n) ENNReal.ofReal_ne_top hy
  obtain ⟨hv', hΔ'⟩ := component_data hv hΔ
  have key := chengYau_on (M := componentOpens (𝔼 n) p) hn hlam hR (ricciGEOn_component hRic) hc
    hv' (fun z hz ↦ hvpos z hz) hΔ' (y := ⟨y, hyC⟩) hy
  have hyU : y ∈ eball p (ENNReal.ofReal R) := by
    show edist y p < _
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith))
  have hmd : MDiffAt v y :=
    ((hv y hyU).contMDiffAt (isOpen_eball.mem_nhds hyU)).mdifferentiableAt (by simp)
  rwa [norm_rgrad_comp_subtypeVal (⟨y, hyC⟩ : componentOpens (𝔼 n) p) hmd] at key

end Component

end RicciGeometry
