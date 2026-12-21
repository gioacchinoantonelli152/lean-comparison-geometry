module

public import RicciGeometry.Analysis.ChengYauLocal
public import IntermediateCurvature.Analysis.HessGeodesic
public import IntermediateCurvature.Geometry.NormalNbhd
public import IntermediateCurvature.Geometry.ExpLocalInverse

/-!
# Theorem 10.4 (Cheng–Yau, `Ric ≥ 0`) with the constant `4n`, reading (B)

Lecture notes, Theorem 10.4 (p. 56, proof pp. 56–58), in the intermediate reading (B):
`M` complete (not necessarily connected), `Ric ≥ 0` on `B_{2R}(p)` only, `u > 0` smooth
and harmonic on `B_{2R}(p)`. Conclusion: `|∇ log u| ≤ 4n/R` on `B_R(p)` (and on `B̄_R(p)`).

The proof is the notes' maximum principle for `Q = (a² − r²)² |∇ log u|²` on `B̄_a(p)`, `a < 2R`:

* at a maximum point `q ≠ p` the function `r²` is replaced by the square `β²` of Calabi's barrier
  (`laplacianComparisonBarrier_on`, Ricci bound on the ball only): `β² ≥ r²` near `q`, equality at
  `q`, `|∇β²| ≤ 2r`, `Δβ² ≤ 2n + 2rη`;
* at `q = p` the function `r²` is replaced by `b = |exp_p⁻¹|²` in a normal ball
  (`exists_center_sq_barrier`): `b ≥ r²`, `b(p) = 0`, `∇b(p) = 0`, `Δb(p) = 2n`, the Hessian
  being computed along the radial geodesics (`hasDerivAt_mvfderiv_expMap_smul`);
* the scalar step: from `X²/n ≤ 2n(a² − ρ²) + 12ρ² + 4ρX` (`X = √Q(q)`, `ρ = r(q) ≤ a`)
  follows `X ≤ 6na` for **every** `n ≥ 1` (the notes' bound `(2n + 12)a²` is used in the
  slightly sharper form `2n(a² − ρ²) + 12ρ²`, which removes the restriction `n ≥ 2` of the
  printed arithmetic).

Then `(a² − r²)|∇ log u| ≤ 6na` on `B_a(p)`, and `a → 2R` gives `|∇ log u| ≤ 4n/R` on `B̄_R(p)`.

Conventions: `RicciGEOn` carries no factor `n − 1`; `rlap = div grad`; balls are
`eball p (ofReal r)` / `closedEBall p (ofReal r)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-! ### Calculus helpers -/

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem rgrad_const_sub (c : ℝ) {f : M → ℝ} {y : M} (hf : MDiffAt f y) :
    rgrad (E := 𝔼 n) (fun z ↦ c - f z) y = -rgrad (E := 𝔼 n) f y := by
  rw [rgrad_comp (h := fun t ↦ c - t) (differentiableAt_const _ |>.sub differentiableAt_id) hf]
  simp

theorem rlap_const_sub (c : ℝ) {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x) :
    rlap (𝔼 n) (fun z ↦ c - f z) x = -rlap (𝔼 n) f x := by
  rw [rlap_comp (h := fun t ↦ c - t) (contDiffAt_const.sub contDiffAt_id) hf]
  have hd : deriv (fun t : ℝ ↦ c - t) = fun _ ↦ -1 := funext fun t ↦ by simp
  rw [hd]
  simp

/-! ### The barrier for `r²` at the centre -/

/-- **Barrier for `r² = d(p, ·)²` at `p`.** In a normal ball at `p`, `b = |exp_p⁻¹(·)|²_p` is
smooth near `p`, `b ≥ d(p, ·)²` near `p`, `b(p) = 0`, `∇b(p) = 0` and `Δb(p) = 2n`. -/
theorem exists_center_sq_barrier [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] (p : M) :
    ∃ b : M → ℝ, CMDiffAt 2 b p ∧ (∀ᶠ y in 𝓝 p, (edist p y).toReal ^ 2 ≤ b y) ∧ b p = 0 ∧
      rgrad (E := 𝔼 n) b p = 0 ∧ rlap (𝔼 n) b p = 2 * n := by
  obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := 𝔼 n) p
  set B := chartMetric p (extChartAt 𝓘(ℝ, 𝔼 n) p p) with hB
  set b : M → ℝ := fun y ↦ B (e.symm y) (e.symm y) with hbdef
  have hU : IsOpen e.target := e.open_target
  have hpU : p ∈ e.target := he.mem_target
  have hBc : ContDiff ℝ ∞ fun v : 𝔼 n ↦ B v v := B.contDiff.clm_apply contDiff_id
  have hb : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ b e.target :=
    hBc.contMDiff.comp_contMDiffOn he.contMDiffOn_symm
  have hinner : ∀ v : 𝔼 n, B v v = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v v := fun v ↦
    (inner_eq_chartMetric_self p v v).symm
  have hb2 : CMDiffAt 2 b p := ((hb.contMDiffAt (hU.mem_nhds hpU)).of_le (by simp))
  have hbp : b p = 0 := by
    show B (e.symm p) (e.symm p) = 0
    rw [he.symm_apply_self hr]
    simp
  have hlow : ∀ y ∈ e.target, (edist p y).toReal ^ 2 ≤ b y := by
    intro y hy
    have hs : e.symm y ∈ e.source := e.map_target hy
    have hy' : expMap (E := 𝔼 n) p (e.symm y) = y := by
      rw [← he.eq_expMap _ hs]
      exact e.right_inv hy
    have h1 := edist_expMap_toReal_le (E := 𝔼 n) p (e.symm y)
    rw [hy'] at h1
    have h0 : 0 ≤ (edist p y).toReal := ENNReal.toReal_nonneg
    show _ ≤ B (e.symm y) (e.symm y)
    rw [hinner, @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ (e.symm y)]
    exact pow_le_pow_left₀ h0 h1 2
  have hlowev : ∀ᶠ y in 𝓝 p, (edist p y).toReal ^ 2 ≤ b y :=
    Filter.eventually_of_mem (hU.mem_nhds hpU) hlow
  have hgrad : rgrad (E := 𝔼 n) b p = 0 := by
    have hmax : IsLocalMax (fun y ↦ -b y) p := by
      filter_upwards [hlowev] with y hy
      rw [hbp, neg_zero, neg_nonpos]
      exact (sq_nonneg _).trans hy
    have h0 : rgrad (E := 𝔼 n) (fun y ↦ -b y) p = 0 :=
      rgrad_eq_zero_of_isLocalMax (E := 𝔼 n) ((hb2.mdifferentiableAt two_ne_zero).neg) hmax
    rw [rgrad_neg] at h0
    exact neg_eq_zero.mp h0
  -- the Hessian along radial geodesics
  have hhess : ∀ θ : 𝔼 n, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (rhess (𝔼 n) b p θ) θ =
      2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ θ := by
    intro θ
    set c := @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ θ with hc
    have H := hasDerivAt_mvfderiv_expMap_smul (E := 𝔼 n) hU hb (p := p) (θ := θ) (t := 0)
      (by rw [expMap_zero_smul]; exact hpU)
    set N : Set ℝ := (fun s : ℝ ↦ (s • θ : 𝔼 n)) ⁻¹' e.source with hN
    have hNo : IsOpen N := e.open_source.preimage (continuous_id.smul continuous_const)
    have h0N : (0 : ℝ) ∈ N := by
      show ((0 : ℝ) • θ : 𝔼 n) ∈ e.source
      rw [zero_smul, he.source_eq]
      exact zero_mem_tangentBall p hr
    have hval : ∀ s ∈ N, b (expMap (E := 𝔼 n) p (s • θ : 𝔼 n)) = s ^ 2 * c := by
      intro s hs
      show B (e.symm _) (e.symm _) = _
      rw [← he.eq_expMap _ hs, e.left_inv hs]
      show B (s • θ) (s • θ) = _
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hinner, hc]
      ring
    have hF : ∀ s ∈ N, mvfderiv 𝓘(ℝ, 𝔼 n) b (expMap (E := 𝔼 n) p (s • θ : 𝔼 n))
        (dExp p (s • θ) θ) = 2 * s * c := by
      intro s hs
      have hmem : expMap (E := 𝔼 n) p (s • θ : 𝔼 n) ∈ e.target := by
        rw [← he.eq_expMap _ hs]
        exact e.map_source hs
      have h1 := hasDerivAt_comp_expMap_smul (p := p) (v := θ) (t := s)
        ((hb.contMDiffAt (hU.mem_nhds hmem)).mdifferentiableAt (by simp))
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * c) (2 * s * c) s := by
        simpa using (hasDerivAt_pow 2 s).mul_const c
      have h3 : (fun s' : ℝ ↦ b (expMap (E := 𝔼 n) p (s' • θ : 𝔼 n))) =ᶠ[𝓝 s]
          fun s' ↦ s' ^ 2 * c :=
        Filter.eventually_of_mem (hNo.mem_nhds hs) hval
      exact h1.unique (h2.congr_of_eventuallyEq h3)
    have hH2 : HasDerivAt (fun s : ℝ ↦ mvfderiv 𝓘(ℝ, 𝔼 n) b
        (expMap (E := 𝔼 n) p (s • θ : 𝔼 n)) (dExp p (s • θ) θ)) (2 * c) 0 := by
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s * c) (2 * c) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c
      exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hNo.mem_nhds h0N) hF)
    have key := H.unique hH2
    have hd : dExp (E := 𝔼 n) p (0 : 𝔼 n) = ContinuousLinearMap.id ℝ (𝔼 n) :=
      (hasMFDerivAt_expMap_zero (E := 𝔼 n) p).mfderiv
    have h00 : ((0 : ℝ) • θ : 𝔼 n) = 0 := zero_smul ℝ θ
    have hd0 : ∀ v : 𝔼 n, dExp (E := 𝔼 n) p ((0 : ℝ) • θ) v = v := by
      intro v
      rw [h00, hd]
      rfl
    rw [hd0] at key
    rw [expMap_zero_smul] at key
    exact key
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) = n := finrank_euclideanSpace_fin
  refine ⟨b, hb2, hlowev, hbp, hgrad, ?_⟩
  set eb := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p)
  rw [rlap_eq_trace_rhess, trace_eq_sum_inner' _ eb]
  have hterm : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (eb i) (rhess (𝔼 n) b p (eb i)) = 2 := by
    intro i
    rw [real_inner_comm]
    refine (hhess (eb i)).trans ?_
    rw [@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ (eb i), eb.orthonormal.1 i]
    norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
  ring

/-! ### Scalar and vector algebra at the maximum point -/

/-- The vector algebra at a maximum point of `h² Q` (`Q = |g|²`, `g = ∇ log u`, `u` harmonic,
`Ric ≥ 0` at the point): `h²Q/n ≤ −hΔh + 3|∇h|² − 2h⟪g, ∇h⟫` (notes p. 57). -/
theorem sharp_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n h Q ΔQ Δh : ℝ} {a b g : V} (hh : 0 < h) (hQpos : 0 < Q)
    (hgrad : (h * h) • b + Q • (h • a + h • a) = 0)
    (hlap : h * h * ΔQ + Q * (h * Δh + h * Δh + 2 * ⟪a, a⟫) + 2 * ⟪h • a + h • a, b⟫ ≤ 0)
    (hboch : 2 / n * Q ^ 2 - 2 * ⟪g, b⟫ ≤ ΔQ) :
    h * h * Q / n ≤ -(h * Δh) + 3 * ⟪a, a⟫ - 2 * h * ⟪g, a⟫ := by
  have E1 : h * h * ⟪a, b⟫ = -(2 * h * Q * ⟪a, a⟫) := by
    have := congrArg (fun w ↦ ⟪a, w⟫) hgrad
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at this
    linarith
  have E2 : h * h * ⟪g, b⟫ = -(2 * h * Q * ⟪g, a⟫) := by
    have := congrArg (fun w ↦ ⟪g, w⟫) hgrad
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at this
    linarith
  have hab : ⟪h • a + h • a, b⟫ = 2 * h * ⟪a, b⟫ := by
    rw [inner_add_left, real_inner_smul_left]
    ring
  rw [hab] at hlap
  have k0 : h * (h * h * ΔQ + 2 * h * Q * Δh - 6 * Q * ⟪a, a⟫) ≤ h * 0 := by
    have := mul_le_mul_of_nonneg_left hlap hh.le
    linear_combination this - 4 * E1
  have k1 := le_of_mul_le_mul_left k0 hh
  have k2 : Q * (2 * (h * h * Q / n) + 4 * h * ⟪g, a⟫ + 2 * h * Δh - 6 * ⟪a, a⟫) ≤ Q * 0 := by
    have := mul_le_mul_of_nonneg_left hboch (mul_self_nonneg h)
    have e : Q * (2 * (h * h * Q / n)) = h * h * (2 / n * Q ^ 2) := by ring
    linear_combination this + k1 + 2 * E2 + e
  have k3 := le_of_mul_le_mul_left k2 hQpos
  linarith

/-- The scalar step: from `X²/n ≤ 2n(a² − ρ²) + 12ρ² + 4ρX` (`0 ≤ ρ ≤ a`, `n ≥ 1`),
`X ≤ 6na`. -/
theorem sharp_scalar {n a ρ X : ℝ} (hn : 1 ≤ n) (ha : 0 < a) (hρ : 0 ≤ ρ) (hρa : ρ ≤ a)
    (hX : 0 ≤ X) (h : X ^ 2 / n ≤ 2 * n * (a ^ 2 - ρ ^ 2) + 12 * ρ ^ 2 + 4 * ρ * X) :
    X ≤ 6 * n * a := by
  have hn0 : 0 < n := by linarith
  rw [div_le_iff₀ hn0] at h
  have h1 : 12 * ρ ^ 2 * n ≤ 12 * ρ ^ 2 * n * n := by
    have := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 12 * ρ ^ 2 * n)
    linarith
  have h2 : ρ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hρ hρa 2
  have h3 : 10 * n * n * ρ ^ 2 ≤ 10 * n * n * a ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 4 * ρ * X * n ≤ 4 * a * X * n := by
    have := mul_le_mul_of_nonneg_right hρa (by positivity : (0 : ℝ) ≤ 4 * X * n)
    linarith
  have h5 : X ^ 2 ≤ 12 * n * n * a ^ 2 + 4 * a * X * n := by nlinarith
  by_contra hcon
  push Not at hcon
  have h6 : 0 < (X - 6 * n * a) * (X + 2 * n * a) := by
    apply mul_pos <;> nlinarith
  nlinarith

/-- From `A ≤ B + C η` for every `η > 0` (`C ≥ 0`): `A ≤ B`. -/
theorem le_of_forall_pos_le_add_mul {A B C : ℝ} (hC : 0 ≤ C) (h : ∀ η > 0, A ≤ B + C * η) :
    A ≤ B := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have := h (δ / (C + 1)) (by positivity)
  have e : C * (δ / (C + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-! ### The estimate at a maximum point -/

/-- **The maximum-point inequality of Theorem 10.4.** Let `Ric ≥ 0` on an open `U ∋ x`, `v > 0`
smooth harmonic on `U`, `β₂` of class `C²` at `x` (the barrier for `r²`) with
`|∇β₂(x)| ≤ 2ρ` (`ρ ≥ 0`), `Δβ₂(x) ≤ 2n + ε`, `h = a² − β₂(x) > 0`, and let
`(a² − β₂)² |∇ log v|²` have a local maximum at `x`. Then, with `X = h |∇ log v|(x)`:
`X²/n ≤ h(2n + ε) + 12ρ² + 4ρX`. -/
theorem sharp_maxPoint (hn : 1 ≤ n) {U : Set M} (hU : IsOpen U) (hRic : RicciGEOn n M U 0)
    {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v U) (hvpos : ∀ y ∈ U, 0 < v y)
    (hΔ : ∀ y ∈ U, rlap (𝔼 n) v y = 0) {x : M} (hx : x ∈ U) {β₂ : M → ℝ}
    (hβ : CMDiffAt 2 β₂ x) {a ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hh : 0 < a ^ 2 - β₂ x) (hg : ‖rgrad (E := 𝔼 n) β₂ x‖ ≤ 2 * ρ)
    (hΔβ : rlap (𝔼 n) β₂ x ≤ 2 * n + ε)
    (hmax : IsLocalMax (fun y ↦ (a ^ 2 - β₂ y) * (a ^ 2 - β₂ y) * cyQ n v y) x) :
    ((a ^ 2 - β₂ x) * ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (v z)) x‖) ^ 2 / n ≤
      (a ^ 2 - β₂ x) * (2 * n + ε) + 12 * ρ ^ 2 +
        4 * ρ * ((a ^ 2 - β₂ x) * ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (v z)) x‖) := by
  set h := a ^ 2 - β₂ x with hhdef
  set g := rgrad (E := 𝔼 n) (fun z ↦ Real.log (v z)) x with hgdef
  have hQg : cyQ n v x = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; rfl
  have hRHS0 : 0 ≤ h * (2 * n + ε) + 12 * ρ ^ 2 + 4 * ρ * (h * ‖g‖) := by
    have : 0 ≤ h * (2 * n + ε) := mul_nonneg hh.le (by positivity)
    positivity
  rcases (cyQ_nonneg (n := n) v x).eq_or_lt with hQ0 | hQpos
  · have hg0 : ‖g‖ = 0 := by
      have : ‖g‖ ^ 2 = 0 := by rw [← hQg, ← hQ0]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    rw [hg0]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero]
    have : 0 ≤ h * (2 * n + ε) := mul_nonneg hh.le (by positivity)
    positivity
  have hvx : ∀ y ∈ U, CMDiffAt ∞ v y := fun y hy ↦ (hv y hy).contMDiffAt (hU.mem_nhds hy)
  set f : M → ℝ := fun z ↦ Real.log (v z) with hfdef
  have hf : CMDiffAt 3 f x :=
    (Real.contDiffAt_log.mpr (hvpos x hx).ne').comp_contMDiffAt ((hvx x hx).of_le (by simp))
  have hgf := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
  have hQ : CMDiffAt 2 (cyQ n v) x := contMDiffAt_inner_two hgf hgf
  have hlapf : rlap (𝔼 n) f =ᶠ[𝓝 x] fun y ↦ -cyQ n v y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact rlap_log ((hvx y hy).of_le (by simp)) (hvpos y hy) (hΔ y hy)
  have hΔf : rlap (𝔼 n) f x = -cyQ n v x := hlapf.self_of_nhds
  have hgΔf : rgrad (E := 𝔼 n) (rlap (𝔼 n) f) x = -rgrad (E := 𝔼 n) (cyQ n v) x := by
    rw [rgrad_congr hlapf, rgrad_neg]
  have hboch := rlap_inner_rgrad_self_ge_on (by omega) hRic hx hf
  rw [hΔf, hgΔf, inner_neg_right] at hboch
  have hboch' : 2 / (n : ℝ) * cyQ n v x ^ 2 - 2 * ⟪g, rgrad (E := 𝔼 n) (cyQ n v) x⟫ ≤
      rlap (𝔼 n) (cyQ n v) x := by
    have e2 : rlap (𝔼 n) (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) f z⟫) x =
        rlap (𝔼 n) (cyQ n v) x := rfl
    rw [e2] at hboch
    have e3 : (-cyQ n v x) ^ 2 = cyQ n v x ^ 2 := by ring
    rw [e3] at hboch
    linarith
  set ht : M → ℝ := fun y ↦ a ^ 2 - β₂ y with htdef
  have ht2 : CMDiffAt 2 ht x := contMDiffAt_const.sub hβ
  have hφ2 : CMDiffAt 2 (fun y ↦ ht y * ht y) x := ht2.mul ht2
  have hG2 : CMDiffAt 2 (fun y ↦ ht y * ht y * cyQ n v y) x := hφ2.mul hQ
  have hgrad0 := rgrad_eq_zero_of_isLocalMax (E := 𝔼 n) (hG2.mdifferentiableAt two_ne_zero) hmax
  rw [rgrad_mul (a := fun y ↦ ht y * ht y) (hφ2.mdifferentiableAt two_ne_zero)
    (hQ.mdifferentiableAt two_ne_zero),
    rgrad_mul (ht2.mdifferentiableAt two_ne_zero) (ht2.mdifferentiableAt two_ne_zero)] at hgrad0
  have hlap0 := rlap_nonpos_of_isLocalMax hG2 hmax
  rw [rlap_mul (a := fun y ↦ ht y * ht y) hφ2 hQ, rlap_mul ht2 ht2,
    rgrad_mul (ht2.mdifferentiableAt two_ne_zero) (ht2.mdifferentiableAt two_ne_zero)] at hlap0
  have hhx : ht x = h := rfl
  rw [hhx] at hgrad0 hlap0
  have hrg : rgrad (E := 𝔼 n) ht x = -rgrad (E := 𝔼 n) β₂ x :=
    rgrad_const_sub _ (hβ.mdifferentiableAt two_ne_zero)
  have hrl : rlap (𝔼 n) ht x = -rlap (𝔼 n) β₂ x := rlap_const_sub _ hβ
  have key := sharp_vector (g := g) (n := (n : ℝ)) hh hQpos hgrad0 hlap0 hboch'
  rw [hrg, hrl] at key
  -- the bounds
  set A := rgrad (E := 𝔼 n) β₂ x with hAdef
  have b1 : -(h * -rlap (𝔼 n) β₂ x) ≤ h * (2 * n + ε) := by
    have := mul_le_mul_of_nonneg_left hΔβ hh.le
    linarith
  have b2 : 3 * ⟪-A, -A⟫ ≤ 12 * ρ ^ 2 := by
    rw [inner_neg_neg, real_inner_self_eq_norm_sq]
    have := pow_le_pow_left₀ (norm_nonneg A) hg 2
    nlinarith
  have b3 : -(2 * h * ⟪g, -A⟫) ≤ 4 * ρ * (h * ‖g‖) := by
    rw [inner_neg_right]
    have c1 := real_inner_le_norm g A
    have c2 : ‖g‖ * ‖A‖ ≤ ‖g‖ * (2 * ρ) := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    have c3 : 2 * h * ⟪g, A⟫ ≤ 2 * h * (‖g‖ * (2 * ρ)) :=
      mul_le_mul_of_nonneg_left (c1.trans c2) (by positivity)
    linarith
  have e : (h * ‖g‖) ^ 2 / n = h * h * cyQ n v x / n := by rw [hQg]; ring
  rw [e]
  linarith

/-! ### The barrier for `r²` at an arbitrary point -/

/-- **Barrier for `r²` at `x`, Ricci bound on `B_ρ(p)` only** (`M` complete and connected,
`Ric ≥ 0` on `B_ρ(p)`, `d(p, x) < ρ`, `η > 0`): `β₂` of class `C²` at `x` with `β₂ ≥ d(p, ·)²`
near `x`, `β₂(x) = d(p, x)²`, `|∇β₂(x)| ≤ 2d(p, x)`, `Δβ₂(x) ≤ 2n + 2d(p, x)η`. At `x = p`:
`exists_center_sq_barrier`; at `x ≠ p`: `β²` for Calabi's barrier `β`. -/
theorem exists_sq_barrier [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
    (hn : 1 ≤ n) {p : M} {ρ : ℝ} (hRic : RicciGEOn n M (eball p (ENNReal.ofReal ρ)) 0) {x : M}
    (hx : edist p x < ENNReal.ofReal ρ) {η : ℝ} (hη : 0 < η) :
    ∃ β₂ : M → ℝ, CMDiffAt 2 β₂ x ∧ (∀ᶠ y in 𝓝 x, (edist p y).toReal ^ 2 ≤ β₂ y) ∧
      β₂ x = (edist p x).toReal ^ 2 ∧
      ‖rgrad (E := 𝔼 n) β₂ x‖ ≤ 2 * (edist p x).toReal ∧
      rlap (𝔼 n) β₂ x ≤ 2 * n + 2 * (edist p x).toReal * η := by
  by_cases hxp : x = p
  · subst hxp
    obtain ⟨b, hb, hlow, hb0, hg, hl⟩ := exists_center_sq_barrier (n := n) (M := M) x
    refine ⟨b, hb, hlow, ?_, ?_, ?_⟩
    · simp [hb0]
    · simp [hg]
    · simp [hl]
  have hRic' : RicciGEOn n M (eball p (ENNReal.ofReal ρ)) (-(0 : ℝ)) := by rwa [neg_zero]
  obtain ⟨β, hβ, hβge, hβx, hβg, hβΔ⟩ :=
    laplacianComparisonBarrier_on hn le_rfl hRic' hxp hx hη
  set D := (edist p x).toReal with hD
  have hD0 : 0 < D := by
    rw [hD]
    refine ENNReal.toReal_pos (fun h ↦ hxp (edist_eq_zero.mp h).symm) ?_
    exact ne_top_of_lt hx
  refine ⟨fun y ↦ β y * β y, hβ.mul hβ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hβge] with y hy
    have h0 : 0 ≤ (edist p y).toReal := ENNReal.toReal_nonneg
    rw [sq]
    exact mul_self_le_mul_self h0 hy
  · show β x * β x = D ^ 2
    rw [hβx, sq]
  · rw [rgrad_mul (hβ.mdifferentiableAt two_ne_zero) (hβ.mdifferentiableAt two_ne_zero), hβx]
    calc ‖D • rgrad (E := 𝔼 n) β x + D • rgrad (E := 𝔼 n) β x‖
        ≤ ‖D • rgrad (E := 𝔼 n) β x‖ + ‖D • rgrad (E := 𝔼 n) β x‖ := norm_add_le _ _
      _ = 2 * (D * ‖rgrad (E := 𝔼 n) β x‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hD0]; ring
      _ ≤ 2 * (D * 1) := by gcongr
      _ = 2 * D := by ring
  · rw [rlap_mul hβ hβ, hβx, real_inner_self_eq_norm_sq]
    have hs : √(((n : ℝ) - 1) * 0) = 0 := by simp
    rw [hs, add_zero] at hβΔ
    have h1 : D * rlap (𝔼 n) β x ≤ D * (((n : ℝ) - 1) / D + η) :=
      mul_le_mul_of_nonneg_left hβΔ hD0.le
    have h2 : D * (((n : ℝ) - 1) / D + η) = ((n : ℝ) - 1) + D * η := by
      field_simp
    have h3 : ‖rgrad (E := 𝔼 n) β x‖ ^ 2 ≤ 1 := by
      have := norm_nonneg (rgrad (E := 𝔼 n) β x)
      nlinarith
    linarith

/-! ### The estimate on `B_a(p)` and the theorem -/

/-- **Step 2 of the proof** (connected `M`): for `0 < a < 2R` and `d(p, z) ≤ a`:
`(a² − d(p, z)²) |∇ log u|(z) ≤ 6na`. -/
theorem sharp_estimate_of_connected [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] (hn : 1 ≤ n) {p : M} {R : ℝ}
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0)
    {a : ℝ} (ha : 0 < a) (ha2 : a < 2 * R) {z : M} (hz : (edist p z).toReal ≤ a) :
    (a ^ 2 - (edist p z).toReal ^ 2) * ‖rgrad (E := 𝔼 n) (fun w ↦ Real.log (u w)) z‖ ≤
      6 * n * a := by
  set U := eball p (ENNReal.ofReal (2 * R)) with hUdef
  have hU : IsOpen U := Metric.isOpen_eball
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have huc : ∀ w ∈ U, CMDiffAt ∞ u w := fun w hw ↦ (hu w hw).contMDiffAt (hU.mem_nhds hw)
  set D : M → ℝ := fun w ↦ (edist p w).toReal with hD
  have hDc : Continuous D := continuous_edist_toReal p
  have hD0 : ∀ w, 0 ≤ D w := fun w ↦ ENNReal.toReal_nonneg
  have hmemU : ∀ w, D w < 2 * R → w ∈ U := fun w hw ↦ by
    have hR : 0 < 2 * R := by linarith
    rw [hUdef, mem_eball', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p w)]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hw
  set Q := cyQ n u with hQdef
  have hQc : ∀ w ∈ U, ContinuousAt Q w := fun w hw ↦ by
    have hf : CMDiffAt 3 (fun y ↦ Real.log (u y)) w :=
      (Real.contDiffAt_log.mpr (hpos w hw).ne').comp_contMDiffAt ((huc w hw).of_le (by simp))
    have hg := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
    exact (contMDiffAt_inner_two hg hg).continuousAt
  have hQg : ∀ w, Q w = ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u y)) w‖ ^ 2 := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq]; rfl
  set G : M → ℝ := fun w ↦ (a ^ 2 - D w ^ 2) * (a ^ 2 - D w ^ 2) * Q w with hGdef
  set K := closedEBall p (ENNReal.ofReal a) with hKdef
  have hK : IsCompact K :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top
  have hKD : ∀ w ∈ K, D w ≤ a := fun w hw ↦ by
    rw [hKdef, mem_closedEBall'] at hw
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
    rwa [ENNReal.toReal_ofReal ha.le] at this
  have hKmem : ∀ w, D w ≤ a → w ∈ K := fun w hw ↦ by
    rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p w)]
    exact ENNReal.ofReal_le_ofReal hw
  have hKU : K ⊆ U := fun w hw ↦ hmemU w (by linarith [hKD w hw])
  have hGc : ContinuousOn G K := fun w hw ↦ by
    have h1 : ContinuousAt (fun w ↦ (a ^ 2 - D w ^ 2) * (a ^ 2 - D w ^ 2)) w := by
      have : Continuous (fun w ↦ (a ^ 2 - D w ^ 2) * (a ^ 2 - D w ^ 2)) :=
        (continuous_const.sub (hDc.pow 2)).mul (continuous_const.sub (hDc.pow 2))
      exact this.continuousAt
    exact (h1.mul (hQc w (hKU hw))).continuousWithinAt
  obtain ⟨q, hqK, hmaxOn⟩ := hK.exists_isMaxOn ⟨p, mem_closedEBall_self⟩ hGc
  have hGq : G q ≤ (6 * n * a) ^ 2 := by
    by_cases hhq : a ^ 2 - D q ^ 2 = 0
    · have : G q = 0 := by simp [hGdef, hhq]
      rw [this]; positivity
    have hDq : D q < a := by
      rcases (hKD q hqK).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [h]; ring) hhq
    have hh : 0 < a ^ 2 - D q ^ 2 := by
      have := hD0 q
      nlinarith
    have hqU : q ∈ U := hKU hqK
    have hq2R : edist p q < ENNReal.ofReal (2 * R) := mem_eball'.mp hqU
    set X := (a ^ 2 - D q ^ 2) * ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u y)) q‖ with hXdef
    have hXineq : ∀ η > 0, X ^ 2 / n ≤
        (a ^ 2 - D q ^ 2) * (2 * n) + 12 * D q ^ 2 + 4 * D q * X +
          (a ^ 2 - D q ^ 2) * (2 * D q) * η := by
      intro η hη
      obtain ⟨β₂, hβ, hβge, hβx, hβg, hβΔ⟩ := exists_sq_barrier hn hRic hq2R hη
      have hβx' : β₂ q = D q ^ 2 := hβx
      have hpos' : ∀ᶠ y in 𝓝 q, 0 < a ^ 2 - β₂ y := by
        have hc : ContinuousAt (fun y ↦ a ^ 2 - β₂ y) q :=
          continuousAt_const.sub hβ.continuousAt
        have : 0 < a ^ 2 - β₂ q := by rw [hβx']; exact hh
        exact hc.eventually (lt_mem_nhds this)
      have hnearK : ∀ᶠ y in 𝓝 q, y ∈ K := by
        filter_upwards [hDc.continuousAt.eventually (Iio_mem_nhds hDq)] with y hy
        exact hKmem y hy.le
      have hmax : IsLocalMax (fun y ↦ (a ^ 2 - β₂ y) * (a ^ 2 - β₂ y) * cyQ n u y) q := by
        filter_upwards [hβge, hpos', hnearK] with y hy1 hy2 hy3
        have k1 : (a ^ 2 - β₂ y) * (a ^ 2 - β₂ y) ≤ (a ^ 2 - D y ^ 2) * (a ^ 2 - D y ^ 2) :=
          mul_self_le_mul_self hy2.le (by linarith)
        have k2 := mul_le_mul_of_nonneg_right k1 (cyQ_nonneg (n := n) u y)
        have k3 : G y ≤ G q := hmaxOn hy3
        show _ ≤ (a ^ 2 - β₂ q) * (a ^ 2 - β₂ q) * cyQ n u q
        rw [hβx']
        exact k2.trans k3
      have key := sharp_maxPoint hn hU (hRic.mono subset_rfl) hu hpos hΔ hqU hβ (hD0 q)
        (by positivity : (0 : ℝ) ≤ 2 * D q * η) (by rw [hβx']; exact hh) hβg hβΔ hmax
      rw [hβx'] at key
      have e : (a ^ 2 - D q ^ 2) * (2 * n + 2 * D q * η) =
          (a ^ 2 - D q ^ 2) * (2 * n) + (a ^ 2 - D q ^ 2) * (2 * D q) * η := by ring
      linarith
    have hX2 : X ^ 2 / n ≤ (a ^ 2 - D q ^ 2) * (2 * n) + 12 * D q ^ 2 + 4 * D q * X :=
      le_of_forall_pos_le_add_mul (by have := hD0 q; positivity) hXineq
    have hXle : X ≤ 6 * n * a := by
      refine sharp_scalar hn1 ha (hD0 q) (hKD q hqK) (by positivity) ?_
      linarith
    have : G q = X ^ 2 := by rw [hGdef, hXdef, mul_pow, ← hQg]; ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) hXle 2
  have hGz : G z ≤ (6 * n * a) ^ 2 := (hmaxOn (hKmem z hz)).trans hGq
  have hz0 : 0 ≤ a ^ 2 - D z ^ 2 := by
    have := hD0 z
    nlinarith
  have e : G z = ((a ^ 2 - D z ^ 2) * ‖rgrad (E := 𝔼 n) (fun y ↦ Real.log (u y)) z‖) ^ 2 := by
    rw [hGdef, mul_pow, ← hQg]; ring
  rw [e] at hGz
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hGz

/-- **Theorem 10.4 on the closed ball, connected `M`.** -/
theorem chengYau_sharp_of_connected [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] (hn : 1 ≤ n) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal R)) :
    ‖rgrad (E := 𝔼 n) (fun w ↦ Real.log (u w)) y‖ ≤ 4 * n / R := by
  set X := ‖rgrad (E := 𝔼 n) (fun w ↦ Real.log (u w)) y‖ with hX
  set d := (edist p y).toReal with hd
  have hdR : d ≤ R := by
    rw [mem_closedEBall'] at hy
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    rwa [ENNReal.toReal_ofReal hR.le] at this
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hX0 : 0 ≤ X := norm_nonneg _
  have hbound : ∀ a ∈ Ioo R (2 * R), (a ^ 2 - R ^ 2) * X ≤ 12 * n * R := by
    intro a ha
    have h1 := sharp_estimate_of_connected hn hRic hu hpos hΔ (by linarith [ha.1]) ha.2
      (z := y) (by linarith [ha.1])
    have h2 : (a ^ 2 - R ^ 2) * X ≤ (a ^ 2 - d ^ 2) * X := by
      have : d ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hd0 hdR 2
      exact mul_le_mul_of_nonneg_right (by linarith) hX0
    have h3 : 6 * n * a ≤ 12 * n * R := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [ha.2]
    linarith
  have hlim : (4 * R ^ 2 - R ^ 2) * X ≤ 12 * n * R := by
    have hc : Continuous fun a : ℝ ↦ (a ^ 2 - R ^ 2) * X := by fun_prop
    have ht : Tendsto (fun a : ℝ ↦ (a ^ 2 - R ^ 2) * X) (𝓝[<] (2 * R))
        (𝓝 ((4 * R ^ 2 - R ^ 2) * X)) := by
      have := (hc.tendsto (2 * R)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * R)))
      convert this using 2
      ring
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : R < 2 * R)] with a ha
    exact hbound a ha
  rw [le_div_iff₀ hR]
  nlinarith

/-! ### Reduction to the connected component -/

section Component

open OpenSubset TopologicalSpace

/-- **Theorem 10.4 on the closed ball `B̄_R(p)`, reading (B)** (`M` complete, not necessarily
connected): `|∇u| ≤ (4n/R) u` on `B̄_R(p)`. -/
theorem chengYau_sharp_closedEBall_of_complete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    [CompleteSpace M] (hn : 1 ≤ n) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal R)) :
    ‖rgrad (E := 𝔼 n) u y‖ ≤ 4 * n / R * u y := by
  have hyC := mem_componentOpens_of_mem_closedEBall (n := n) ENNReal.ofReal_ne_top hy
  have hΔ0 : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0 * u y := fun y hy' ↦ by
    rw [hΔ y hy', zero_mul]
  obtain ⟨hu', hΔ'⟩ := component_data hu hΔ0
  have key := chengYau_sharp_of_connected (M := componentOpens (𝔼 n) p) hn hR
    (ricciGEOn_component hRic) hu' (fun z hz ↦ hpos z hz)
    (fun z hz ↦ by rw [hΔ' z hz, zero_mul]) (y := ⟨y, hyC⟩) hy
  have hyU : y ∈ eball p (ENNReal.ofReal (2 * R)) := by
    show edist y p < _
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have hy0 := hpos y hyU
  have hmd : MDiffAt u y :=
    ((hu y hyU).contMDiffAt (isOpen_eball.mem_nhds hyU)).mdifferentiableAt (by simp)
  have hmdl : MDiffAt (fun z ↦ Real.log (u z)) y :=
    (Real.differentiableAt_log hy0.ne').comp_mdifferentiableAt hmd
  rw [norm_rgrad_comp_subtypeVal (f := fun z ↦ Real.log (u z)) (⟨y, hyC⟩ : componentOpens (𝔼 n) p)
    hmdl] at key
  rw [rgrad_comp (Real.differentiableAt_log hy0.ne') hmd, norm_smul, Real.deriv_log,
    Real.norm_eq_abs, abs_inv, abs_of_pos hy0] at key
  rw [inv_mul_le_iff₀ hy0] at key
  linarith [key]

/-- **Theorem 10.4 (Cheng–Yau, `Ric ≥ 0`), reading (B)** (lecture notes p. 56). Let `M` be a
complete Riemannian manifold (not necessarily connected), `n ≥ 1`, `R > 0`, and assume that on
`B_{2R}(p)`: `Ric ≥ 0`, `u > 0` smooth, `Δu = 0`. Then `sup_{B_R(p)} |∇ log u| ≤ 4n/R`. -/
theorem chengYau_sharp_of_complete [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
    (hn : 1 ≤ n) {p : M} {R : ℝ} (hR : 0 < R)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) 0) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ 4 * n / R := by
  intro y hy
  have hyU : y ∈ eball p (ENNReal.ofReal (2 * R)) := by
    show edist y p < _
    exact lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have hy0 := hpos y hyU
  have hmd : MDiffAt u y :=
    ((hu y hyU).contMDiffAt (isOpen_eball.mem_nhds hyU)).mdifferentiableAt (by simp)
  have key := chengYau_sharp_closedEBall_of_complete hn hR hRic hu hpos hΔ
    (eball_subset_closedEBall hy)
  rw [rgrad_comp (Real.differentiableAt_log hy0.ne') hmd, norm_smul, Real.deriv_log,
    Real.norm_eq_abs, abs_inv, abs_of_pos hy0, inv_mul_le_iff₀ hy0]
  linarith [key]

end Component

end RicciGeometry
