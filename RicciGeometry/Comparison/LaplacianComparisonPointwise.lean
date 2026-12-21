module

public import RicciGeometry.Comparison.LaplacianComparisonRay
public import IntermediateCurvature.Analysis.LaplacianComparison
public import IntermediateCurvature.Analysis.LipCalculus
public import IntermediateCurvature.Geometry.SegmentInequality2

/-!
# Laplacian comparison, pointwise on `U_p ∖ {p}` (Theorem 7.5(A))

Lecture notes, Theorem 7.5(A) (p. 40; proof pp. 43–44), with the corrections ruled by the author
on 2026-11-25 (`n ≥ 2`, `M` connected).

`U_p = exp_p(seg°(p)) = expMap p '' segInt (𝔼 (m + 1)) p` (Def 3.1, p. 11). "In the smooth sense"
is read as: `r = d(p, ·)` is `C^∞` at every `x ∈ U_p ∖ {p}` (part of the conclusion) and its
Laplacian there satisfies the inequality.

* `eq_of_mem_segInt_of_mem_segDom`: if `v ∈ seg°(p)` and `w ∈ seg(p)` have the same image under
  `exp_p`, then `w = v` (uniqueness of minimizing geodesics to points of `U_p`);
* `distFn_eventuallyEq_localRadius`: near `exp_p v`, `v ∈ seg°(p)`, the distance function `r`
  coincides with `‖V(·)‖_p` for a local inverse `V` of `exp_p` with `V(exp_p v) = v`;
* `laplacianComparison_pointwise` (**Theorem 7.5(A)**): for `x ∈ U_p`, `x ≠ p`, `r` is smooth at
  `x` and `Δr(x) ≤ (n − 1) sn_k′(r(x)) / sn_k(r(x))`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix
open scoped Manifold ContDiff Topology ENNReal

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

/-- **Uniqueness of the minimizing geodesic to a point of `U_p`.** If `v ∈ seg°(p)`,
`w ∈ seg(p)` and `exp_p w = exp_p v`, then `w = v`. -/
theorem eq_of_mem_segInt_of_mem_segDom [CompleteSpace M] {p : M} {v w : 𝔼 (m + 1)}
    (hv : v ∈ segInt (𝔼 (m + 1)) p) (hw : w ∈ segDom (𝔼 (m + 1)) p)
    (hvw : expMap (E := 𝔼 (m + 1)) p w = expMap (E := 𝔼 (m + 1)) p v) : w = v := by
  obtain ⟨D, hD⟩ : ∃ D, @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v = D := ⟨_, rfl⟩
  have hdv : edist p (expMap (E := 𝔼 (m + 1)) p v) = ENNReal.ofReal D := by
    rw [← hD]; exact segInt_subset_segDom hv
  have hdw : edist p (expMap (E := 𝔼 (m + 1)) p w) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w) := hw
  rw [hvw, hdv] at hdw
  have hD0 : 0 ≤ D := hD ▸ tnorm_nonneg p v
  have hnw : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w = D :=
    ((ENNReal.ofReal_eq_ofReal_iff (tnorm_nonneg p w) hD0).mp hdw.symm)
  rcases hD0.eq_or_lt with hD0 | hDpos
  · have hv0 : v = 0 := (tnorm_eq_zero p).mp (hD.trans hD0.symm)
    have hw0 : w = 0 := (tnorm_eq_zero p).mp (hnw.trans hD0.symm)
    rw [hv0, hw0]
  set u : 𝔼 (m + 1) := D⁻¹ • w with hudef
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u = 1 := by
    rw [hudef, tnorm_smul, abs_inv, abs_of_pos hDpos, hnw, inv_mul_cancel₀ hDpos.ne']
  have hDu : (D • u : 𝔼 (m + 1)) = w := by
    rw [hudef, smul_smul, mul_inv_cancel₀ hDpos.ne', one_smul]
  have hDseg : (D • u : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by rw [hDu]; exact hw
  have hσ := eqOn_expMap_of_mem_segInt hv (hD ▸ hDpos)
    (σ := fun τ ↦ expMap (E := 𝔼 (m + 1)) p (τ • u)) (expMap_zero_smul p u)
    (fun s hs t ht ↦ edist_expMap_smul_of_mem_segDom hu hDseg (hD ▸ hs) (hD ▸ ht))
    (by simp only [hD, hDu, hvw])
  rw [hD] at hσ
  have h2 := hσ (D / 2) ⟨by positivity, by linarith⟩
  have hw2 : ((D / 2) • u : 𝔼 (m + 1)) = (1 / 2 : ℝ) • w := by
    rw [hudef, smul_smul]; congr 1; field_simp
  have hv2 : ((D / 2) • (D⁻¹ • v) : 𝔼 (m + 1)) = (1 / 2 : ℝ) • v := by
    rw [smul_smul]; congr 1; field_simp
  rw [hw2, hv2] at h2
  have hwI : ((1 / 2 : ℝ) • w : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p :=
    ⟨2, by norm_num, by
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]; exact hw⟩
  have hvI : ((1 / 2 : ℝ) • v : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p :=
    smul_mem_segInt hv ⟨by norm_num, by norm_num⟩
  have h3 := injOn_expMap_segInt (E := 𝔼 (m + 1)) p hwI hvI h2
  have h4 := congrArg (fun z : 𝔼 (m + 1) ↦ (2 : ℝ) • z) h3
  simp only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h4
  exact h4

/-- **The distance function is a local radius near points of `U_p`.** If `v ∈ seg°(p)` and `V`
is a local inverse of `exp_p` near `exp_p v` with `V (exp_p u) = u` for `u` near `v`, then
`r = d(p, ·)` coincides near `exp_p v` with `‖V(·)‖_p`. -/
theorem distFn_eventuallyEq_localRadius [CompleteSpace M] [ConnectedSpace M] {p : M}
    {v : 𝔼 (m + 1)} (hv : v ∈ segInt (𝔼 (m + 1)) p) {V : M → 𝔼 (m + 1)}
    (hVl : ∀ᶠ u in 𝓝 v, V (expMap (E := 𝔼 (m + 1)) p u) = u) :
    distFn p =ᶠ[𝓝 (expMap (E := 𝔼 (m + 1)) p v)] localRadius p V := by
  set x := expMap (E := 𝔼 (m + 1)) p v with hx
  set N := interior {u : 𝔼 (m + 1) | V (expMap (E := 𝔼 (m + 1)) p u) = u} with hN
  have hvN : v ∈ N := mem_interior_iff_mem_nhds.mpr hVl
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  set C := distFn p x + 1 with hC
  set K : Set (𝔼 (m + 1)) :=
    (L '' closedBall 0 C ∩ segDom (𝔼 (m + 1)) p) ∩ Nᶜ with hK
  have hKc : IsCompact K :=
    (((isCompact_closedBall 0 C).image L.continuous).inter_right (isClosed_segDom p)).inter_right
      isOpen_interior.isClosed_compl
  have hKx : x ∉ (fun u ↦ expMap (E := 𝔼 (m + 1)) p u) '' K := by
    rintro ⟨w, ⟨⟨-, hwseg⟩, hwv⟩, hwx⟩
    exact hwv (by rw [eq_of_mem_segInt_of_mem_segDom hv hwseg hwx]; exact hvN)
  have hKcl : IsClosed ((fun u ↦ expMap (E := 𝔼 (m + 1)) p u) '' K) :=
    (hKc.image (continuous_expMap_fiber p)).isClosed
  have hev1 : ∀ᶠ y in 𝓝 x, y ∉ (fun u ↦ expMap (E := 𝔼 (m + 1)) p u) '' K :=
    hKcl.isOpen_compl.mem_nhds hKx
  have hev2 : ∀ᶠ y in 𝓝 x, distFn p y < C :=
    (continuous_distFn p).continuousAt.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hev1, hev2] with y hy1 hy2
  obtain ⟨w, hwseg, hwy⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 (m + 1)) p y
  have hdw : distFn p y = @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w := by
    rw [distFn, ← hwy, show edist p (expMap (E := 𝔼 (m + 1)) p w) = _ from hwseg,
      ENNReal.toReal_ofReal (tnorm_nonneg p w)]
  have hwS : w ∈ L '' closedBall 0 C := by
    refine ⟨L.symm w, ?_, L.apply_symm_apply w⟩
    rw [mem_closedBall, dist_zero_right, ← hL.tnorm, L.apply_symm_apply]
    linarith
  have hwball : w ∈ N := by
    by_contra hwb
    exact hy1 ⟨w, ⟨⟨hwS, hwseg⟩, hwb⟩, hwy⟩
  have hVw : V y = w := by rw [← hwy]; exact interior_subset hwball
  rw [hdw, localRadius, hVw]

/-- **Theorem 7.5(A) (Laplacian comparison, pointwise on `U_p ∖ {p}`)**, corrected as ruled on
2026-11-25 (`n ≥ 2`, `M` connected). Let `(Mⁿ, g)`, `n = m + 1 ≥ 2`, be a complete connected
Riemannian manifold with `Ric ≥ (n − 1) k`, `k ∈ ℝ`, `p ∈ M`, `r = d(p, ·)`. At every
`x ∈ U_p ∖ {p}`, `r` is smooth at `x` and `Δr(x) ≤ (n − 1) sn_k′(r(x)) / sn_k(r(x))`. -/
theorem laplacianComparison_pointwise [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {k : ℝ}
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
  exact (jacobiMeanCurv_le_sharp hm hdim hθ' hw hwθ ht₀ hlt (fun t _ ↦ hdomU t) hdet hRic').2

end RicciGeometry
