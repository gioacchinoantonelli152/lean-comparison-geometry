module

public import RicciGeometry.Comparison.LaplacianComparisonPointwise
public import RicciGeometry.Comparison.Lemma77Aux1
public import RicciGeometry.Comparison.Lemma77Aux2
public import RicciGeometry.Comparison.Lemma77Aux4

/-!
# Lemma 7.7(B): the radial derivative of `Δr` (lecture notes, p. 41; proof pp. 41-42)

Reading. `n = m + 1 ≥ 2`, `M` complete and connected (as in the landed
Theorem 7.5(A)), full Ricci bound `Ric ≥ (n - 1) k` kept as the hypothesis. Points of `U_p ∖ {p}` are
`x = exp_p (t₀ θ)` with `‖θ‖ = 1`, `t₀ > 0`, `t₀ θ ∈ seg°(p)`. The radial derivative `∂_r (Δr)` at `x`
is the derivative at `t₀` of `t ↦ Δr(exp_p (t θ))` (the derivative of `Δr` along the unit field `∇r`,
since `t ↦ exp_p(tθ)` is its integral curve); its existence is part of the conclusion.

* `rlap_distFn_ray`: `Δr(exp_p (t θ)) = u(t)` (mean curvature `½ tr(G⁻¹G')`) for `t ∈ (0, T)`;
* `lemma77B` (**Lemma 7.7(B)**).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix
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

/-- **`Δr` along a ray of `U_p`.** For a unit `θ`, an orthonormal frame `w` of `θ^⊥`, `T θ ∈ seg(p)`
and `t ∈ (0, T)`: `Δr(exp_p (t θ)) = jacobiMeanCurv p θ w t`. -/
theorem rlap_distFn_ray [CompleteSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1) {p : M} {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {w : Fin m → 𝔼 (m + 1)}
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) (w j) =
      if i = j then 1 else 0)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ (w i) = 0) {T : ℝ}
    (hT : (T • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    rlap (𝔼 (m + 1)) (distFn p) (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1))) =
      jacobiMeanCurv (E := 𝔼 (m + 1)) p θ w t := by
  have hinj := injective_dExp_of_segDom hdim hθ hT ht
  obtain ⟨V, hVs, hVx, -, hVl⟩ := exists_expMap_localInverse hinj
  have hLI : LocalExpInverse p θ t V := ⟨hθ, ht.1, hVs, hVx, hVl⟩
  have hvI : (t • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p :=
    ⟨T / t, (one_lt_div ht.1).mpr ht.2, by
      rw [smul_smul, div_mul_cancel₀ _ ht.1.ne']; exact hT⟩
  have heq := distFn_eventuallyEq_localRadius hvI hVl
  rw [rlap_congr hLI.contMDiffAt_two heq]
  exact hLI.rlap_eq hdim hwθ (det_jacobiGram_pos hdim hθ hw hwθ hT ht)

/-- **Lemma 7.7(B)** (lecture notes, p. 41). Let `(Mⁿ, g)`, `n = m + 1 ≥ 2`, be complete and connected
with `Ric ≥ (n - 1) k`, `k ∈ ℝ`, `p ∈ M`, `r = d(p, ·)`. Let `x = exp_p (t₀ θ) ∈ U_p ∖ {p}`
(`‖θ‖ = 1`, `t₀ > 0`, `t₀ θ ∈ seg°(p)`). Then `t ↦ Δr(exp_p (t θ))` is differentiable at `t₀` with
derivative `d = ∂_r (Δr)(x)` satisfying `d + (Δr(x))² / (n - 1) + (n - 1) k ≤ 0`. -/
theorem lemma77B [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {k : ℝ}
    (hRic : RicciGE (m + 1) M (m * k)) (p : M) {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hv : (t₀ • θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ rlap (𝔼 (m + 1)) (distFn p)
        (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))) d t₀ ∧
      d + (rlap (𝔼 (m + 1)) (distFn p) (expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1)))) ^ 2 / m
        + m * k ≤ 0 := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨s, hs1, hsv⟩ := hv
  have hT : ((s * t₀) • θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by
    rw [← smul_smul]; exact hsv
  have hlt : t₀ < s * t₀ := lt_mul_left ht₀ hs1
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
  have hdomU : ∀ t : ℝ, t ∈ geodesicDomain p θ := fun t ↦ by
    rw [geodesicDomain_eq_univ]; trivial
  have hθ' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ θ = 1 := by
    have h1 := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ _ θ
    rw [hθ, one_pow] at h1
    exact h1
  have ht₀m : t₀ ∈ Ioo 0 (s * t₀) := ⟨ht₀, hlt⟩
  have hdet : (jacobiGram (E := 𝔼 (m + 1)) p θ w t₀).det ≠ 0 :=
    (det_jacobiGram_pos hdim hθ hw hwθ hT ht₀m).ne'
  have hder := hasDerivAt_jacobiMeanCurv (w := w) (hdomU t₀) hdet
  have hev : (fun t : ℝ ↦ rlap (𝔼 (m + 1)) (distFn p)
      (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))) =ᶠ[𝓝 t₀]
      jacobiMeanCurv (E := 𝔼 (m + 1)) p θ w := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀m] with t ht
    exact rlap_distFn_ray hdim hθ hw hwθ hT ht
  refine ⟨_, hder.congr_of_eventuallyEq hev, ?_⟩
  rw [rlap_distFn_ray hdim hθ hw hwθ hT ht₀m]
  have hric := jacobiMeanCurv_riccati hm hdim hθ' hwθ (hdomU t₀) ht₀.ne' hdet
  have h1 := ricci_ge_of_ricciGE hRic (expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1)))
    (radialVel (E := 𝔼 (m + 1)) p θ t₀)
  have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1))
      (expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1)))) _
      (radialVel (E := 𝔼 (m + 1)) p θ t₀) = 1 :=
    (norm_dExp_smul_self (hdomU t₀)).trans hθ
  rw [h2, one_pow, mul_one] at h1
  have h1' : (m : ℝ) * k ≤ (curvTensor (expMap (E := 𝔼 (m + 1)) p (t₀ • θ : 𝔼 (m + 1)))).ricci
      (radialVel (E := 𝔼 (m + 1)) p θ t₀) (radialVel (E := 𝔼 (m + 1)) p θ t₀) := by
    exact_mod_cast h1
  linarith


/-- Algebra of the Hessian quantities: the symmetric endomorphism `S = ∇²r - r⁻¹ (id - ∇r ⊗ ∇r)`. -/
theorem inner_hessDefect {y : M} (H : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y →L[ℝ] TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y)
    (e : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y) (c : ℝ) (a b : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y) :
    ⟪(H - c • (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y) -
        (innerSL ℝ e).smulRight e)) a, b⟫ =
      ⟪H a, b⟫ - c * (⟪a, b⟫ - ⟪e, a⟫ * ⟪e, b⟫) := by
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_left, real_inner_smul_left]

/-- The radial Hessian estimate behind Lemma 7.7(A): for `x ∈ U_p ∖ {p}` close to `p`, the
quadratic form of `S` is bounded by `3 c r |v|²`. -/
theorem lemma77A_core [CompleteSpace M] [ConnectedSpace M] (p : M) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ R > (0 : ℝ), ∀ x : M, edist p x < ENNReal.ofReal R → x ≠ p →
      x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ∧
      ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        |⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫ - (distFn p x)⁻¹ *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2)| ≤
          3 * c * distFn p x * ‖v‖ ^ 2 := by
  obtain ⟨C, U, hU, hCU⟩ := exists_abs_sect_le (m := m) p
  obtain ⟨ε2, hε2, hball2⟩ := EMetric.mem_nhds_iff.1 hU
  obtain ⟨R2, hR2, hR2ε⟩ : ∃ R2 : ℝ, 0 < R2 ∧ ENNReal.ofReal R2 < ε2 := by
    obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε2
    exact ⟨r, ENNReal.ofReal_pos.1 hr0, hr⟩
  obtain ⟨R1, hR1, hseg⟩ := exists_eball_subset_image_segInt (m := m) p
  set c : ℝ := |C| with hc
  have hc0 : 0 ≤ c := abs_nonneg C
  obtain ⟨δ1, hδ1, hcs1⟩ := exists_abs_cs_div_sn_sub_inv_le c
  obtain ⟨δ2, hδ2, hcs2⟩ := exists_abs_cs_div_sn_sub_inv_le (-c)
  obtain ⟨R3, hR3, hR3k⟩ : ∃ R3 : ℝ, 0 < R3 ∧ ∀ x : M, edist p x < ENNReal.ofReal R3 →
      c ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √c) := by
    by_cases hc' : c ≤ 0
    · exact ⟨1, one_pos, fun _ _ ↦ Or.inl hc'⟩
    · push_neg at hc'
      exact ⟨π / √c, div_pos Real.pi_pos (Real.sqrt_pos.2 hc'), fun x hx ↦ Or.inr hx⟩
  refine ⟨c, hc0, min (min R1 R2) (min (min δ1 δ2) R3), by positivity, fun x hx hxp ↦ ?_⟩
  have hρ1 : edist p x < ENNReal.ofReal R1 :=
    hx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_left _ _)))
  have hρ2 : edist p x < ENNReal.ofReal R2 :=
    hx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ3 : edist p x < ENNReal.ofReal R3 :=
    hx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_right _ _)))
  have hxU := hseg x hρ1
  have hne : edist p x ≠ ⊤ := (hρ1.trans_le le_top).ne
  set r : ℝ := distFn p x with hrdef
  have hedr : edist p x = ENNReal.ofReal r := by
    rw [hrdef, distFn, ENNReal.ofReal_toReal hne]
  have hr0 : 0 < r := by
    have : 0 < edist p x := edist_pos.2 hxp.symm
    rw [hedr] at this
    exact ENNReal.ofReal_pos.1 this
  have hrδ1 : r < δ1 := by
    have := hρ1.trans_le le_top
    have h := hx; rw [hedr] at h
    have := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h
    exact this.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrδ2 : r < δ2 := by
    have h := hx; rw [hedr] at h
    have := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h
    exact this.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hsectb : ∀ y ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt
      (𝔼 (m + 1)) p, y ≠ p → edist p y < ENNReal.ofReal R2 →
      ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) y, X⟫ = 0 → ‖X‖ = 1 →
        |sect y (rgrad (E := 𝔼 (m + 1)) (distFn p) y) X| ≤ c := by
    intro y hy hyp hyR X _ hX1
    have h1 := hCU y (hball2 (Metric.mem_eball'.2 (hyR.trans hR2ε))) (rgrad (E := 𝔼 (m + 1)) (distFn p) y) X
    rw [norm_rgrad_distFn hy hyp, hX1] at h1
    have : C ≤ |C| := le_abs_self C
    have h2 : 0 ≤ C := by
      have := (abs_nonneg (sect y (rgrad (E := 𝔼 (m + 1)) (distFn p) y) X)).trans h1
      simpa using this
    simpa [hc, abs_of_nonneg h2] using h1
  obtain ⟨hsm, hge⟩ := hessianComparison_ge_local (k := c) (R := R2) p
    (fun y hy hyp hyR X hX hX1 ↦ (le_abs_self _).trans (hsectb y hy hyp hyR X hX hX1))
    hxU hxp hρ2 (hR3k x hρ3)
  obtain ⟨-, hle⟩ := hessianComparison_le_local (k := -c) (R := R2) p
    (fun y hy hyp hyR X hX hX1 ↦ by
      have := (abs_le.1 (hsectb y hy hyp hyR X hX hX1)).1; linarith)
    hxU hxp hρ2 (Or.inl (by linarith))
  refine ⟨hxU, hsm, fun v ↦ ?_⟩
  have hn1 := norm_rgrad_distFn hxU hxp
  set e := rgrad (E := 𝔼 (m + 1)) (distFn p) x with he
  have hQ0 : 0 ≤ ‖v‖ ^ 2 - ⟪e, v⟫ ^ 2 := by
    have := abs_real_inner_le_norm e v
    rw [hn1, one_mul] at this
    have h2 := sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    linarith
  have hQ1 : ‖v‖ ^ 2 - ⟪e, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ⟪e, v⟫]
  have hlo := hge v
  have hup := hle v
  have h1 := abs_le.1 (hcs1 r ⟨hr0, hrδ1⟩)
  have h2 := abs_le.1 (hcs2 r ⟨hr0, hrδ2⟩)
  rw [abs_of_nonneg hc0] at h1
  rw [abs_neg, abs_of_nonneg hc0] at h2
  simp only [one_div] at h1 h2
  rw [abs_le]
  have hcr : 0 ≤ c * r := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1.1 hQ0, mul_le_mul_of_nonneg_left hQ1 hcr]
  · nlinarith [mul_le_mul_of_nonneg_right h2.2 hQ0, mul_le_mul_of_nonneg_left hQ1 hcr]

/-- **Lemma 7.7(A)** (lecture notes, p. 41; proof p. 41-42), in `ε`-form (reading R14). Let `(Mⁿ, g)`,
`n = m + 1`, be complete and connected, `p ∈ M`, `r = d(p, ·)`. For every `ε > 0` there is `ρ > 0`
such that for every `x` with `0 < r(x) < ρ`: `x ∈ U_p` (so `B_ρ(p) ∖ {p} ⊂ U_p`), `r` is smooth at `x`,
`|∇²r − r⁻¹ (g − dr ⊗ dr)|(x) ≤ ε` (as an operator norm of the symmetric `(0,2)`-tensor:
`|⟪∇²r a, b⟫ − r⁻¹ (⟪a, b⟫ − ⟪∇r, a⟫ ⟪∇r, b⟫)| ≤ ε |a| |b|`), and `|Δr − (n − 1)/r| ≤ ε`.
This is `lim_{ρ→0} sup_{B_ρ(p)∖{p}} |∇²r − r⁻¹(g − dr ⊗ dr)| = 0` and the same for `Δr − (n−1)/r`. -/
theorem lemma77A [CompleteSpace M] [ConnectedSpace M] (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ x : M, edist p x < ENNReal.ofReal ρ → x ≠ p →
      x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p ∧
      ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      (∀ a b : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        |⟪rhess (𝔼 (m + 1)) (distFn p) x a, b⟫ - (distFn p x)⁻¹ *
            (⟪a, b⟫ - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, a⟫ *
              ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, b⟫)| ≤ ε * (‖a‖ * ‖b‖)) ∧
      |rlap (𝔼 (m + 1)) (distFn p) x - m / distFn p x| ≤ ε := by
  obtain ⟨c, hc0, R, hR, hcore⟩ := lemma77A_core (m := m) p
  have hD : 0 < ((m : ℝ) + 1) * (3 * c + 1) := by positivity
  refine ⟨min R (ε / (((m : ℝ) + 1) * (3 * c + 1))), by positivity, fun x hx hxp ↦ ?_⟩
  have hxR : edist p x < ENNReal.ofReal R :=
    hx.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  obtain ⟨hxU, hsm, hq⟩ := hcore x hxR hxp
  have hne : edist p x ≠ ⊤ := (hxR.trans_le le_top).ne
  set r : ℝ := distFn p x with hrdef
  have hedr : edist p x = ENNReal.ofReal r := by
    rw [hrdef, distFn, ENNReal.ofReal_toReal hne]
  have hr0 : 0 < r := by
    have : 0 < edist p x := edist_pos.2 hxp.symm
    rw [hedr] at this
    exact ENNReal.ofReal_pos.1 this
  have hrρ : r < ε / (((m : ℝ) + 1) * (3 * c + 1)) := by
    have h := hx; rw [hedr] at h
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h).trans_le (min_le_right _ _)
  have hrD : r * (((m : ℝ) + 1) * (3 * c + 1)) < ε := (lt_div_iff₀ hD).1 hrρ
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h3cr : 3 * c * r ≤ ε := by nlinarith [mul_nonneg hc0 hr0.le]
  refine ⟨hxU, hsm, ?_, ?_⟩
  · have hr2 : ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) 2 (distFn p) x := hsm.of_le (by simp)
    set e := rgrad (E := 𝔼 (m + 1)) (distFn p) x with he
    set S := rhess (𝔼 (m + 1)) (distFn p) x - r⁻¹ • (ContinuousLinearMap.id ℝ
      (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) - (innerSL ℝ e).smulRight e) with hS
    have hs : ∀ a b, ⟪S a, b⟫ = ⟪S b, a⟫ := by
      intro a b
      have hsy : ⟪rhess (𝔼 (m + 1)) (distFn p) x a, b⟫ = ⟪rhess (𝔼 (m + 1)) (distFn p) x b, a⟫ := by
        rw [inner_rhess_eq_chart hr2, inner_rhess_eq_chart hr2]
        exact chartHess_symm (E := 𝔼 (m + 1)) hr2 a b
      rw [hS, inner_hessDefect, inner_hessDefect, hsy, real_inner_comm a b]
      ring
    have hquad : ∀ v, |⟪S v, v⟫| ≤ 3 * c * r * ‖v‖ ^ 2 := by
      intro v
      rw [hS, inner_hessDefect, real_inner_self_eq_norm_sq]
      have h := hq v
      rw [sq ⟪e, v⟫] at h
      exact h
    intro a b
    have := abs_inner_le_of_symm S hs hquad a b
    rw [hS, inner_hessDefect] at this
    exact this.trans (mul_le_mul_of_nonneg_right h3cr (by positivity))
  · have hn1 := norm_rgrad_distFn hxU hxp
    set e := rgrad (E := 𝔼 (m + 1)) (distFn p) x with he
    have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) = m + 1 :=
      finrank_euclideanSpace_fin
    set b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) with hb
    have hb1 : ∀ i, ‖b i‖ = 1 := fun i ↦ b.orthonormal.1 i
    have hsq : ∑ i, ‖b i‖ ^ 2 = (m : ℝ) + 1 := by
      simp only [hb1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim,
        nsmul_eq_mul, mul_one]
      push_cast; ring
    have hpar : ∑ i, ⟪e, b i⟫ ^ 2 = 1 := by
      have h := b.sum_sq_norm_inner_right e
      rw [hn1] at h
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm e] using h
    have hsum : ∑ i, (⟪rhess (𝔼 (m + 1)) (distFn p) x (b i), b i⟫ - r⁻¹ *
        (‖b i‖ ^ 2 - ⟪e, b i⟫ ^ 2)) = rlap (𝔼 (m + 1)) (distFn p) x - m / r := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsq, hpar,
        rlap_eq_trace_rhess, trace_eq_sum_inner' _ b]
      simp only [real_inner_comm (b _)]
      rw [div_eq_inv_mul]
      ring
    rw [← hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |⟪rhess (𝔼 (m + 1)) (distFn p) x (b i), b i⟫ - r⁻¹ * (‖b i‖ ^ 2 - ⟪e, b i⟫ ^ 2)|
        ≤ ∑ i, 3 * c * r * ‖b i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hq (b i)
      _ = 3 * c * r * ((m : ℝ) + 1) := by rw [← Finset.mul_sum, hsq]
      _ ≤ ε := by nlinarith [mul_nonneg hc0 hr0.le]

end RicciGeometry
