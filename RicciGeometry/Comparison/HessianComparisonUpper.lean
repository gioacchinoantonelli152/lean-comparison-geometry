module

public import RicciGeometry.Comparison.HessianComparison
public import RicciGeometry.Comparison.HessianComparisonRiccati

/-!
# Hessian comparison (Theorem 9.1), direction `sect ≥ k`

Lecture notes, Theorem 9.1 (p. 50, stated without proof; comment (i): "the proof uses a matrix
Riccati comparison"), with the corrections ruled by the author on 2026-11-25:

  `sect_x(∇r ∧ X) ≥ k` for `x ∈ U_p ∖ {p}`, `X ⊥ ∇r`, `|X| = 1`  ⟹
  `∇²r ≤ (sn_k′(r) / sn_k(r)) (g − dr ⊗ dr)` on `U_p ∩ B_{T_k}(p) ∖ {p}`.

The matrix Riccati comparison is run on the quadratic forms `G(a, a)(t) = |J_a(t)|²` and
`W(a, a)(t) = ½ G(a, a)′(t) = ⟨D_t J_a, J_a⟩` of the Jacobi fields `J_a(t) = D exp_p(tθ)[t a]`,
`a ⊥ θ` (no parallel transport is needed): if `W ≤ (cs_k/sn_k) G` failed at `t₀`, a strict
supersolution `ν` of `ν′ = −ν² − k` blowing up at some `c ∈ (0, t₀)` would first touch
`W/G` from above at some `(t*, a*)`; along `a(s) = a* + (s − t*) c₁`, `J_{c₁}(t*) = −D_t J_{a*}(t*)`
(first-order parallel), `ψ(s) = W(a(s), a(s))(s) − ν(s) G(a(s), a(s))(s)` has `ψ(t*) = 0`,
`ψ < 0` before `t*`, and `ψ′(t*) = −|D_t J|² − ⟨R(J, γ′)γ′, J⟩ − ν′|J|² < 0` (Cauchy–Schwarz and
the curvature bound) — a contradiction.

* `jacobiGramEntry_expand`, `jacobiGramEntry_coord` — bilinearity of `G`;
* `inner_curvVec_ge_of_sect_ge` — the radial bound `⟨R(J, γ′)γ′, J⟩ ≥ k |J|²`;
* `jacobi_riccati_le` — `½ G′(t₀) ≤ (cs_k / sn_k)(t₀) G(t₀)` for `b ⊥ θ`;
* **`hessianComparison_le`** (Theorem 9.1, direction `sect ≥ k`).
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

section Gram

variable {p : M} {θ : 𝔼 (m + 1)}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- `G(a + ρ c, a + ρ c) = G(a, a) + 2ρ G(a, c) + ρ² G(c, c)`. -/
lemma jacobiGramEntry_expand (a c : 𝔼 (m + 1)) (ρ t : ℝ) :
    jacobiGramEntry (E := 𝔼 (m + 1)) p θ (a + ρ • c) (a + ρ • c) t = jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a t + 2 * ρ * jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c t + ρ ^ 2 * jacobiGramEntry (E := 𝔼 (m + 1)) p θ c c t := by
  set L : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1)) := dExp p (t • θ : 𝔼 (m + 1)) with hL
  set g := chartMetric (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))
    (extChartAt 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))
      (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))) with hg
  have key : ∀ a b, jacobiGramEntry (E := 𝔼 (m + 1)) p θ a b t = g (L (t • a)) (L (t • b)) := fun a b ↦
    inner_eq_chartMetric_self _ _ _
  have hs : g (L c) (L a) = g (L a) (L c) := chartMetric_symm _ _ _ _
  simp only [key, smul_add, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs]
  ring

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- `G(0, 0) = 0`. -/
lemma jacobiGramEntry_zero_zero (t : ℝ) : jacobiGramEntry (E := 𝔼 (m + 1)) p θ 0 0 t = 0 := by
  set L : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1)) := dExp p (t • θ : 𝔼 (m + 1)) with hL
  set g := chartMetric (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))
    (extChartAt 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))
      (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))) with hg
  have key : ∀ a b, jacobiGramEntry (E := 𝔼 (m + 1)) p θ a b t = g (L (t • a)) (L (t • b)) := fun a b ↦
    inner_eq_chartMetric_self _ _ _
  simp only [key, smul_zero, map_zero]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- `G(Σ ξᵢ wᵢ, Σ ξⱼ wⱼ) = Σᵢⱼ ξᵢ ξⱼ G(wᵢ, wⱼ)`. -/
lemma jacobiGramEntry_coord (w : Fin m → 𝔼 (m + 1)) (ξ : Fin m → ℝ) (t : ℝ) :
    jacobiGramEntry (E := 𝔼 (m + 1)) p θ (∑ i, ξ i • w i) (∑ i, ξ i • w i) t = ∑ i, ∑ j, ξ i * ξ j * jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j) t := by
  set L : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1)) := dExp p (t • θ : 𝔼 (m + 1)) with hL
  set g := chartMetric (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))
    (extChartAt 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))
      (expMap (E := 𝔼 (m + 1)) p (t • θ : 𝔼 (m + 1)))) with hg
  have key : ∀ a b, jacobiGramEntry (E := 𝔼 (m + 1)) p θ a b t = g (L (t • a)) (L (t • b)) := fun a b ↦
    inner_eq_chartMetric_self _ _ _
  have hlin : L (t • ∑ i, ξ i • w i) = ∑ i, ξ i • L (t • w i) := by
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm t (ξ i) (w i), map_smul]
  simp only [key, hlin, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : g (L (w j)) (L (w i)) = g (L (w i)) (L (w j)) := chartMetric_symm _ _ _ _
  rw [hs]
  ring

variable [CompleteSpace M]

lemma hasDerivAt_jacobiGramEntry' (a b : 𝔼 (m + 1)) (t : ℝ) :
    HasDerivAt (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a b) (deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a b) t) t := by
  have hdom : t ∈ geodesicDomain p θ := by rw [geodesicDomain_eq_univ]; trivial
  exact (jacobi_local (E := 𝔼 (m + 1)) hdom a b).1.differentiableAt.hasDerivAt

lemma hasDerivAt_deriv_jacobiGramEntry' (a b : 𝔼 (m + 1)) (t : ℝ) :
    HasDerivAt (deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a b)) (deriv (deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a b)) t) t := by
  have hdom : t ∈ geodesicDomain p θ := by rw [geodesicDomain_eq_univ]; trivial
  exact (jacobi_local (E := 𝔼 (m + 1)) hdom a b).2.1.differentiableAt.hasDerivAt

lemma deriv_jacobiGramEntry_expand (a c : 𝔼 (m + 1)) (ρ t : ℝ) :
    deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ (a + ρ • c) (a + ρ • c)) t =
      deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a) t + 2 * ρ * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c) t + ρ ^ 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ c c) t := by
  have h : jacobiGramEntry (E := 𝔼 (m + 1)) p θ (a + ρ • c) (a + ρ • c) = fun t ↦ jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a t + 2 * ρ * jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c t + ρ ^ 2 * jacobiGramEntry (E := 𝔼 (m + 1)) p θ c c t :=
    funext fun t ↦ jacobiGramEntry_expand a c ρ t
  rw [h]
  exact (((hasDerivAt_jacobiGramEntry' (p := p) (θ := θ) a a t).add
    ((hasDerivAt_jacobiGramEntry' (p := p) (θ := θ) a c t).const_mul (2 * ρ))).add
    ((hasDerivAt_jacobiGramEntry' (p := p) (θ := θ) c c t).const_mul (ρ ^ 2))).deriv

lemma deriv_jacobiGramEntry_coord (w : Fin m → 𝔼 (m + 1)) (ξ : Fin m → ℝ) (t : ℝ) :
    deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ (∑ i, ξ i • w i) (∑ i, ξ i • w i)) t =
      ∑ i, ∑ j, ξ i * ξ j * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j)) t := by
  have h : jacobiGramEntry (E := 𝔼 (m + 1)) p θ (∑ i, ξ i • w i) (∑ i, ξ i • w i) = fun t ↦
      ∑ i, ∑ j, ξ i * ξ j * jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j) t :=
    funext fun t ↦ jacobiGramEntry_coord w ξ t
  rw [h]
  have h2 : HasDerivAt (fun t ↦ ∑ i, ∑ j, ξ i * ξ j * jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j) t)
      (∑ i, ∑ j, ξ i * ξ j * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j)) t) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_jacobiGramEntry' (p := p) (θ := θ) (w i) (w j) t).const_mul (ξ i * ξ j)
  exact h2.deriv

end Gram

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- **The radial curvature bound on a Jacobi field, lower form**: if `sect_y(P ∧ X) ≥ k` for every
unit `X ⊥ P`, then `⟨R(J, P)P, J⟩ ≥ k |J|²` for every `J ⊥ P`. -/
theorem inner_curvVec_ge_of_sect_ge {y : M} {k : ℝ} {P J : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y}
    (hPJ : ⟪P, J⟫ = 0)
    (h : ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y, ⟪P, X⟫ = 0 → ‖X‖ = 1 → k ≤ sect y P X) :
    k * ⟪J, J⟫ ≤ ⟪curvVec y J P P, J⟫ := by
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
  conv_rhs => rw [hJX]
  rw [curvVec_smul_middle, curvVec_smul_right, real_inner_smul_left, real_inner_smul_left,
    ← hsect]
  have h2 : 0 ≤ ‖J‖ * ‖J‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs h2]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- `|J_a(τ)|² > 0` for `a ≠ 0` when `D exp_p(τ θ)` is injective, `τ ≠ 0`. -/
lemma jacobiGramEntry_pos {p : M} {θ : 𝔼 (m + 1)} {τ : ℝ}
    (hinj : Injective (dExp p (τ • θ : 𝔼 (m + 1)))) (hτ : τ ≠ 0) {a : 𝔼 (m + 1)} (ha : a ≠ 0) :
    0 < jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a τ := by
  have hJ : dExp p (τ • θ : 𝔼 (m + 1)) (τ • a) ≠ 0 := by
    intro h0
    have h1 : dExp p (τ • θ : 𝔼 (m + 1)) (τ • a) = dExp p (τ • θ : 𝔼 (m + 1)) 0 := by
      rw [map_zero]; exact h0
    rcases smul_eq_zero.mp (hinj h1) with h3 | h3
    · exact hτ h3
    · exact ha h3
  have : jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a τ = ‖dExp p (τ • θ : 𝔼 (m + 1)) (τ • a)‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [this]
  exact pow_pos (norm_pos_iff.2 hJ) 2

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- **Coordinates on `θ^⊥`**: an orthonormal frame `w` of `θ^⊥ ⊂ T_pM`. -/
theorem exists_coords_perp {p : M} {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) :
    ∃ w : Fin m → 𝔼 (m + 1),
      (∀ a : 𝔼 (m + 1), @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ a = 0 →
        a = (∑ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) a • w i : 𝔼 (m + 1))) ∧
      (∀ ξ : Fin m → ℝ,
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ (∑ i, ξ i • w i : 𝔼 (m + 1)) = 0) ∧
      (∀ (ξ : Fin m → ℝ) (j : Fin m),
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w j) (∑ i, ξ i • w i : 𝔼 (m + 1)) = ξ j) := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨f, hf⟩ := exists_orthonormal_frame' hdim p hθ
  set w : Fin m → 𝔼 (m + 1) := fun i ↦ f i.succ with hwdef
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
  have hB : ∀ X Y : 𝔼 (m + 1), @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ X Y =
      chartMetric p (extChartAt 𝓘(ℝ, 𝔼 (m + 1)) p p) X Y := inner_eq_chartMetric_self p
  refine ⟨w, fun a ha ↦ ?_, fun ξ ↦ ?_, fun ξ j ↦ ?_⟩
  · have h := f.sum_repr' a
    have ha' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (f 0) a = 0 := by rw [hf]; exact ha
    simp only [Fin.sum_univ_succ, ha', zero_smul, zero_add] at h
    exact h.symm
  · rw [hB, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← hB, hwθ, mul_zero]
  · rw [hB, map_sum]
    have hi : ∀ i, chartMetric p (extChartAt 𝓘(ℝ, 𝔼 (m + 1)) p p) (w j) (ξ i • w i) =
        if j = i then ξ i else 0 := fun i ↦ by
      rw [map_smul, smul_eq_mul, ← hB, hw]
      split_ifs <;> simp
    simp only [hi, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The derivative at a touching point** (direction `sect ≥ k`). At `t* > 0` with
`D exp_p(t* θ)` injective, let `a ⊥ θ`, `a ≠ 0`, with `½ G′(a, a)(t*) = ν(t*) G(a, a)(t*)`,
`⟨R(J_a, γ′)γ′, J_a⟩ ≥ k |J_a|²` at `t*` and `ν′(t*) + ν(t*)² + k > 0`. Then for some `c₁ ⊥ θ`
(`J_{c₁}(t*) = −D_t J_a(t*)`) the function
`s ↦ ½ G′(a + (s − t*)c₁, ·)(s) − ν(s) G(a + (s − t*)c₁, ·)(s)` has a negative derivative at
`t*`. -/
theorem jacobi_touch_deriv [CompleteSpace M] {p : M} {θ : 𝔼 (m + 1)} {k ts : ℝ} (hts : 0 < ts)
    (hinj : Injective (dExp p (ts • θ : 𝔼 (m + 1)))) {a : 𝔼 (m + 1)}
    (haθ : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ a = 0) (ha0 : a ≠ 0)
    {ν : ℝ → ℝ} {ν₁ : ℝ} (hν : HasDerivAt ν ν₁ ts) (hstrict : 0 < ν₁ + ν ts ^ 2 + k)
    (hcurv : k * jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a ts ≤
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (ts • θ : 𝔼 (m + 1)))) _
        (curvVec (expMap (E := 𝔼 (m + 1)) p (ts • θ : 𝔼 (m + 1)))
          (jacobiVec (E := 𝔼 (m + 1)) p θ a ts) (radialVel (E := 𝔼 (m + 1)) p θ ts)
          (radialVel (E := 𝔼 (m + 1)) p θ ts)) (jacobiVec (E := 𝔼 (m + 1)) p θ a ts))
    (hzero : 1 / 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a) ts - ν ts * jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a ts = 0) :
    ∃ c₁ : 𝔼 (m + 1), @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ c₁ = 0 ∧ ∃ d < 0,
      HasDerivAt (fun s ↦
        1 / 2 * (deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a) s + 2 * (s - ts) * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c₁) s +
          (s - ts) ^ 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ c₁ c₁) s) -
        ν s * (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a s + 2 * (s - ts) * jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c₁ s + (s - ts) ^ 2 * jacobiGramEntry (E := 𝔼 (m + 1)) p θ c₁ c₁ s)) d ts := by
  have hdom : ∀ τ : ℝ, τ ∈ geodesicDomain p θ := fun τ ↦ by
    rw [geodesicDomain_eq_univ]; trivial
  set y := expMap (E := 𝔼 (m + 1)) p (ts • θ : 𝔼 (m + 1)) with hy
  set J : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y := jacobiVec (E := 𝔼 (m + 1)) p θ a ts with hJ
  set D : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y := jacobiCovDeriv (E := 𝔼 (m + 1)) p θ a ts with hD
  set P : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y := radialVel (E := 𝔼 (m + 1)) p θ ts with hP
  have h1 : HasDerivAt (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a) (⟪D, J⟫ + ⟪J, D⟫) ts := (jacobi_local (hdom ts) a a).1
  have h2 : HasDerivAt (deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a))
      (-⟪curvVec y J P P, J⟫ + 2 * ⟪D, D⟫ - ⟪J, curvVec y J P P⟫) ts :=
    (jacobi_local (hdom ts) a a).2.1
  have h4 : ⟪P, D⟫ = 0 := (jacobi_local (hdom ts) a a).2.2.2.trans haθ
  -- the first-order parallel correction `c₁`: `J_{c₁}(t*) = −D_t J_a(t*)`
  set L : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1)) := dExp p (ts • θ : 𝔼 (m + 1)) with hL
  have hsurj : Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : (𝔼 (m + 1)) →ₗ[ℝ] (𝔼 (m + 1))))).mp hinj
  obtain ⟨u, hu⟩ := hsurj (-D)
  have hθu : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ u = 0 := by
    rw [← inner_dExp_radial (hdom ts) hts.ne' u]
    show ⟪P, L u⟫ = 0
    rw [hu, inner_neg_right, h4, neg_zero]
  set c₁ : 𝔼 (m + 1) := ts⁻¹ • u with hc₁
  have hc₁θ : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ c₁ = 0 := by
    rw [hc₁, inner_eq_chartMetric_self]
    simp only [map_smul, smul_eq_mul]
    rw [← inner_eq_chartMetric_self, hθu, mul_zero]
  refine ⟨c₁, hc₁θ, ?_⟩
  have hJc : @Eq (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) y) (jacobiVec (E := 𝔼 (m + 1)) p θ c₁ ts) (-D) := by
    show L (ts • c₁) = -D
    rw [hc₁, smul_smul, mul_inv_cancel₀ hts.ne', one_smul]
    exact hu
  have g1 : HasDerivAt (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c₁)
      (⟪D, jacobiVec (E := 𝔼 (m + 1)) p θ c₁ ts⟫ + ⟪J, jacobiCovDeriv (E := 𝔼 (m + 1)) p θ c₁ ts⟫)
      ts := (jacobi_local (hdom ts) a c₁).1
  have g3 : ⟪D, jacobiVec (E := 𝔼 (m + 1)) p θ c₁ ts⟫ =
      ⟪J, jacobiCovDeriv (E := 𝔼 (m + 1)) p θ c₁ ts⟫ := (jacobi_local (hdom ts) a c₁).2.2.1
  have hl : HasDerivAt (fun s : ℝ ↦ s - ts) 1 ts := (hasDerivAt_id ts).sub_const ts
  have hdA : HasDerivAt (fun s ↦ deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a) s + 2 * (s - ts) * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c₁) s +
      (s - ts) ^ 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ c₁ c₁) s) (deriv (deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a)) ts + 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c₁) ts) ts := by
    have := ((hasDerivAt_deriv_jacobiGramEntry' (p := p) (θ := θ) a a ts).add
      ((hl.const_mul 2).mul (hasDerivAt_deriv_jacobiGramEntry' (p := p) (θ := θ) a c₁ ts))).add
      ((hl.pow 2).mul (hasDerivAt_deriv_jacobiGramEntry' (p := p) (θ := θ) c₁ c₁ ts))
    convert this using 1
    simp
  have hdB : HasDerivAt (fun s ↦ jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a s + 2 * (s - ts) * jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c₁ s + (s - ts) ^ 2 * jacobiGramEntry (E := 𝔼 (m + 1)) p θ c₁ c₁ s)
      (deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a) ts + 2 * jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c₁ ts) ts := by
    have := ((hasDerivAt_jacobiGramEntry' (p := p) (θ := θ) a a ts).add
      ((hl.const_mul 2).mul (hasDerivAt_jacobiGramEntry' (p := p) (θ := θ) a c₁ ts))).add
      ((hl.pow 2).mul (hasDerivAt_jacobiGramEntry' (p := p) (θ := θ) c₁ c₁ ts))
    convert this using 1
    simp
  refine ⟨_, ?_, (hdA.const_mul (1 / 2)).sub (hν.mul hdB)⟩
  -- the value of the derivative
  have hGac : jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c₁ ts = ⟪J, -D⟫ := by
    show ⟪J, jacobiVec (E := 𝔼 (m + 1)) p θ c₁ ts⟫ = _
    rw [hJc]
  have hGaa : jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a ts = ⟪J, J⟫ := rfl
  have hDac : deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ a c₁) ts = 2 * ⟪D, -D⟫ := by
    rw [g1.deriv, ← g3, hJc]
    ring
  have hJD : ⟪J, D⟫ = ⟪D, J⟫ := real_inner_comm D J
  have hJR : ⟪J, curvVec y J P P⟫ = ⟪curvVec y J P P, J⟫ := real_inner_comm _ _
  have hg : 0 < ⟪J, J⟫ := jacobiGramEntry_pos hinj hts.ne' ha0
  have hR : k * ⟪J, J⟫ ≤ ⟪curvVec y J P P, J⟫ := hcurv
  have hcs : ⟪D, J⟫ * ⟪D, J⟫ ≤ ⟪D, D⟫ * ⟪J, J⟫ := real_inner_mul_inner_self_le D J
  rw [h1.deriv, hGaa, hJD] at hzero
  have hDJ : ⟪D, J⟫ = ν ts * ⟪J, J⟫ := by linarith
  have hDD : ν ts ^ 2 * ⟪J, J⟫ ≤ ⟪D, D⟫ := by
    rw [hDJ] at hcs
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hg]
  rw [h2.deriv, hDac, h1.deriv, hGac, hGaa, inner_neg_right, inner_neg_right, hJR, hJD, sub_self]
  nlinarith [mul_pos hg hstrict]

/-- **Riccati comparison along the ray** (direction `sect ≥ k`): if `⟨R(J_a, γ′)γ′, J_a⟩ ≥ k |J_a|²`
on `(0, t₀]` for all `a ⊥ θ`, `D exp_p(τ θ)` is injective there and `0 < t₀ < T_k`, then
`½ (|J_b|²)′(t₀) ≤ (cs_k / sn_k)(t₀) |J_b(t₀)|²` for every `b ⊥ θ`. -/
theorem jacobi_riccati_le [CompleteSpace M] {p : M} {θ : 𝔼 (m + 1)}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1) {k t₀ : ℝ} (ht₀ : 0 < t₀)
    (hT : k ≤ 0 ∨ t₀ < π / √k)
    (hinj : ∀ τ ∈ Ioc 0 t₀, Injective (dExp p (τ • θ : 𝔼 (m + 1))))
    (hcurv : ∀ τ ∈ Ioc 0 t₀, ∀ a : 𝔼 (m + 1),
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ a = 0 →
      k * jacobiGramEntry (E := 𝔼 (m + 1)) p θ a a τ ≤
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1)))) _
        (curvVec (expMap (E := 𝔼 (m + 1)) p (τ • θ : 𝔼 (m + 1)))
          (jacobiVec (E := 𝔼 (m + 1)) p θ a τ) (radialVel (E := 𝔼 (m + 1)) p θ τ)
          (radialVel (E := 𝔼 (m + 1)) p θ τ)) (jacobiVec (E := 𝔼 (m + 1)) p θ a τ))
    {b : 𝔼 (m + 1)} (hθb : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ b = 0) :
    1 / 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b) t₀ ≤ cs k t₀ / sn k t₀ * jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b t₀ := by
  obtain ⟨w, hexp, hperp, hcoord⟩ := exists_coords_perp hθ
  have hne : ∀ ξ : Fin m → ℝ, ξ ≠ 0 → ∑ i, ξ i • w i ≠ 0 := by
    intro ξ hξ h0
    apply hξ
    funext j
    rw [← hcoord ξ j, h0, inner_eq_chartMetric_self, map_zero, Pi.zero_apply]
  by_contra hcon
  push Not at hcon
  have hb : b ≠ 0 := by
    rintro rfl
    have h0 : jacobiGramEntry (E := 𝔼 (m + 1)) p θ 0 0 = fun _ ↦ 0 := funext fun τ ↦ jacobiGramEntry_zero_zero τ
    rw [h0] at hcon
    simp at hcon
  have hGb : 0 < jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b t₀ := jacobiGramEntry_pos (hinj t₀ ⟨ht₀, le_rfl⟩) ht₀.ne' hb
  have hφ : cs k t₀ / sn k t₀ < 1 / 2 * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b) t₀ / jacobiGramEntry (E := 𝔼 (m + 1)) p θ b b t₀ := by
    rw [lt_div_iff₀ hGb]; exact hcon
  obtain ⟨c, hc, ν, ν', hν, hνt₀, hνlim⟩ := exists_strict_supersolution ht₀ hT hφ
  -- the quadratic forms in coordinates
  have hQ0 : ∀ s (ξ : Fin m → ℝ), ∑ i, ∑ j, ξ i * ξ j * jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j) s =
      jacobiGramEntry (E := 𝔼 (m + 1)) p θ (∑ i, ξ i • w i) (∑ i, ξ i • w i) s := fun s ξ ↦ (jacobiGramEntry_coord w ξ s).symm
  have hQ1 : ∀ s (ξ : Fin m → ℝ), ∑ i, ∑ j, ξ i * ξ j * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j)) s =
      deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ (∑ i, ξ i • w i) (∑ i, ξ i • w i)) s := fun s ξ ↦
    (deriv_jacobiGramEntry_coord w ξ s).symm
  have hg0 : ∀ i j, Continuous (jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j)) := fun i j ↦
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_jacobiGramEntry' (p := p) (θ := θ) (w i) (w j) t).continuousAt
  have hg1 : ∀ i j, Continuous (deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j))) := fun i j ↦
    continuous_iff_continuousAt.2 fun t ↦
      (hasDerivAt_deriv_jacobiGramEntry' (p := p) (θ := θ) (w i) (w j) t).continuousAt
  have hquad : ∀ (g : Fin m → Fin m → ℝ) (ξ : Fin m → ℝ) (ρ : ℝ),
      ∑ i, ∑ j, (ρ • ξ) i * (ρ • ξ) j * g i j = ρ ^ 2 * ∑ i, ∑ j, ξ i * ξ j * g i j := by
    intro g ξ ρ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hlinA : ∀ (ξ η : Fin m → ℝ) (ρ : ℝ),
      ∑ i, (ξ + ρ • η) i • w i = (∑ i, ξ i • w i) + ρ • ∑ i, η i • w i := by
    intro ξ η ρ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  set ξb : Fin m → ℝ := fun i ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) b with hξb
  have hbA : b = ∑ i, ξb i • w i := hexp b hθb
  have hξb0 : ξb ≠ 0 := by
    intro h0
    apply hb
    rw [hbA, h0]
    simp
  refine false_of_riccati_touch (m := m)
    (Q0 := fun s ξ ↦ ∑ i, ∑ j, ξ i * ξ j * jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j) s)
    (Q1 := fun s ξ ↦ ∑ i, ∑ j, ξ i * ξ j * deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j)) s) (ν := ν) hc.2
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (((continuous_apply i).comp continuous_snd).mul
        ((continuous_apply j).comp continuous_snd)).mul ((hg0 i j).comp continuous_fst))
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (((continuous_apply i).comp continuous_snd).mul
        ((continuous_apply j).comp continuous_snd)).mul ((hg1 i j).comp continuous_fst))
    (fun s ξ ρ ↦ ⟨hquad (fun i j ↦ jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j) s) ξ ρ,
      hquad (fun i j ↦ deriv (jacobiGramEntry (E := 𝔼 (m + 1)) p θ (w i) (w j)) s) ξ ρ⟩)
    (fun s hs ξ hξ ↦ by
      beta_reduce
      rw [hQ0]
      exact jacobiGramEntry_pos (hinj s ⟨hc.1.trans_le hs.1, hs.2⟩)
        (hc.1.trans_le hs.1).ne' (hne ξ hξ))
    (fun s hs ↦ (hν s hs).1.continuousAt.continuousWithinAt) hνlim hξb0 ?_ ?_
  · beta_reduce
    rw [hQ0, hQ1, ← hbA]
    rw [← lt_div_iff₀ hGb]
    exact hνt₀
  · intro ts hts ξ hξ hΨ0
    have hts0 : 0 < ts := hc.1.trans hts.1
    have htsI : ts ∈ Ioc 0 t₀ := ⟨hts0, hts.2⟩
    beta_reduce at hΨ0
    rw [hQ0, hQ1] at hΨ0
    obtain ⟨c₁, hc₁θ, d, hd, hderiv⟩ := jacobi_touch_deriv hts0 (hinj ts htsI) (hperp ξ) (hne ξ hξ)
      (hν ts hts).1 (hν ts hts).2 (hcurv ts htsI _ (hperp ξ)) hΨ0
    refine ⟨fun i ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) c₁, d, hd, ?_⟩
    refine hderiv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    beta_reduce
    rw [hQ0, hQ1, hlinA]
    beta_reduce
    rw [← hexp c₁ hc₁θ, jacobiGramEntry_expand, deriv_jacobiGramEntry_expand]

/-- **Theorem 9.1 (Hessian comparison), direction `sect ≥ k`**, as ruled on 2026-11-25 (item 1.6:
`x ≠ p`; the two comparison statements separately; rigidity deferred). Let `(Mⁿ, g)`, `n = m + 1`,
be complete (and connected), `k ∈ ℝ`, `p ∈ M`, `r = d(p, ·)`, and assume
`sect_x(∇r ∧ X) ≥ k` for every `x ∈ U_p ∖ {p}` and every `X ⊥ ∇r(x)` with `|X| = 1`. Then at every
`x ∈ U_p ∩ B_{T_k}(p) ∖ {p}`, `r` is smooth at `x` and, as quadratic forms,
`∇²r(x) ≤ (sn_k′(r) / sn_k(r)) (g − dr ⊗ dr)`: for every `v ∈ T_xM`,
`⟨∇²r(x) v, v⟩ ≤ (cs_k / sn_k)(r(x)) (|v|² − ⟨∇r(x), v⟩²)`. -/
theorem hessianComparison_le [CompleteSpace M] [ConnectedSpace M] {k : ℝ} (p : M)
    (hsect : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → ∀ X : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, X⟫ = 0 → ‖X‖ = 1 →
          k ≤ sect x (rgrad (E := 𝔼 (m + 1)) (distFn p) x) X)
    {x : M} (hx : x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p)
    (hxp : x ≠ p) (hxk : k ≤ 0 ∨ edist p x < ENNReal.ofReal (π / √k)) :
    ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (distFn p) x ∧
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x,
        ⟪rhess (𝔼 (m + 1)) (distFn p) x v, v⟫ ≤
          cs k (distFn p x) / sn k (distFn p x) *
            (‖v‖ ^ 2 - ⟪rgrad (E := 𝔼 (m + 1)) (distFn p) x, v⟫ ^ 2) := by
  obtain ⟨θ, t₀, hθ, ht₀, hmem, -, hed, hdist, hsmooth, hred⟩ := hessian_reduction hx hxp
  have hT : k ≤ 0 ∨ t₀ < π / √k := by
    rcases hxk with h | h
    · exact Or.inl h
    · rw [hed] at h
      exact Or.inr (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
  refine ⟨hsmooth, fun z ↦ ?_⟩
  obtain ⟨b, hθb, hq, hn⟩ := hred z
  rw [hq, hn, hdist]
  have hinj := (localData_of_mem_segInt hθ ht₀ hmem).choose_spec.choose_spec.2.2.2.2.2
  refine jacobi_riccati_le hθ ht₀ hT hinj (fun τ hτ a ha ↦ ?_) hθb
  obtain ⟨hU, hne, hgr, hperp⟩ := ray_data hθ ht₀ hmem hτ
  have hs := hsect _ hU hne
  rw [hgr] at hs
  exact inner_curvVec_ge_of_sect_ge (hperp a ha) hs

end RicciGeometry
