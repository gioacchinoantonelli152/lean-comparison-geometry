module

public import IntermediateCurvature.Paper.Split
public import IntermediateCurvature.Geometry.HopfRinowRiemannianComplete
public import IntermediateCurvature.Geometry.Gauss
public import IntermediateCurvature.Geometry.SegmentDomain

/-!
# Prop 4.4, critical scale (split-and-prop44 §4.6, P3)

For `b : X → V` and `q ∈ X` (in the application `X = MetricOf M`, `V = ℝᵏ`) with distortion
`D(s) = distortionFn b q s` (paper eq. (13)):

* `critScale b q c = sup {r ∈ (0, 3/4] : D(r) = c r}` (the paper's `ρ(q)`, eq. (19));
* **`critScale_spec`**: if `X` has approximate segments, `b` is Lipschitz on `B̄_{3/4}(q)`,
  `D(3/4) < c · 3/4` and `c r₀ < D(r₀)` for some `r₀ ∈ (0, 3/4)`, then `ρ = critScale b q c`
  satisfies `0 < ρ < 3/4`, `D(ρ) = c ρ` and `D(r) < c r` for all `r ∈ (ρ, 3/4]`. Proof: `D` is
  Lipschitz on `[0, 3/4]` (Lemma 4.3 in the form `distortionFn_le_add`), the zero set of
  `D(r) - c r` in `[r₀, 3/4]` is closed and nonempty (IVT), and its maximum is the sup;
  above it `D(r) - cr` cannot become positive again (IVT).
* **`exists_distortionFn_gt`**: on a complete Riemannian `n`-manifold, if `b : M → ℝᵏ` with
  `k < n` is differentiable at `q` and Lipschitz near `q`, then for every `c < 1` there are
  arbitrarily small `r₀ > 0` with `c r₀ < D(r₀)`. Proof: a unit vector `θ ∈ ker(db_q)` (rank
  `≤ k < n`) and the radial geodesic `x_t = exp_q(tθ)`: `d(q, x_t) = t` inside a normal ball and
  `|b x_t - b q| = o(t)`.
* **`anchored_cell`** (paper (21)): if `D(r) < c r` on `(ρ, 3/4]`, `C > 1`, `C (1 - c) ≥ 1/2`,
  `d(x,q) ≤ 3/4` and `|b x - b q| < ρ/2`, then `d(x,q) < C ρ`.

Deviations from the plan (§4.6 P3), all weakenings of hypotheses:
* `critScale_spec` takes `HasApproxSegments X` and Lipschitz on `closedBall q (3/4)` (the variant
  the plan recommends) instead of Lipschitz on `ball q 2`;
* `exists_distortionFn_gt` assumes `MDifferentiableAt` at `q` plus Lipschitz on `B̄_R(q)` (needed
  for `D` to be a finite supremum) instead of `C¹` on `B_R(q)`; no `2 ≤ n` hypothesis;
* `anchored_cell` is stated in any pseudometric space with the "maximality" property as a
  hypothesis (the conclusion of `critScale_spec`).
-/

@[expose] public section

noncomputable section

open Set Filter Metric Manifold Bundle
open scoped ENNReal NNReal Manifold ContDiff Topology

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Generic

variable {X : Type*} [PseudoMetricSpace X] {V : Type*} [PseudoMetricSpace V]

/-- The critical scale `ρ(q) = sup {r ∈ (0, 3/4] : D_{q,b}(r) = c r}` (paper eq. (19)). -/
def critScale (b : X → V) (q : X) (c : ℝ) : ℝ :=
  sSup {r | r ∈ Ioc (0 : ℝ) (3 / 4) ∧ distortionFn b q r = c * r}

/-- The distortion is continuous on `[0, 3/4]` if `b` is Lipschitz on `B̄_{3/4}(q)`. -/
theorem continuousOn_distortionFn (hX : HasApproxSegments X) {b : X → V} {q : X} {Λ : ℝ≥0}
    (hb : LipschitzOnWith Λ b (closedBall q (3 / 4))) :
    ContinuousOn (distortionFn b q) (Icc 0 (3 / 4)) := by
  have hL : LipschitzOnWith (2 * (1 + Λ)) (distortionFn b q) (Icc 0 (3 / 4)) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    push_cast
    rcases le_total s s' with h | h
    · obtain ⟨h1, h2⟩ := distortionFn_le_add hX hs.1 h
        (hb.mono (closedBall_subset_closedBall hs'.2))
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · obtain ⟨h1, h2⟩ := distortionFn_le_add hX hs'.1 h
        (hb.mono (closedBall_subset_closedBall hs.2))
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  exact hL.continuousOn

/-- **The critical scale** (paper (19)–(20)). -/
theorem critScale_spec (hX : HasApproxSegments X) {b : X → V} {q : X} {c : ℝ} {Λ : ℝ≥0}
    (hb : LipschitzOnWith Λ b (closedBall q (3 / 4)))
    (h34 : distortionFn b q (3 / 4) < c * (3 / 4))
    (hsmall : ∃ r₀ ∈ Ioo (0 : ℝ) (3 / 4), c * r₀ < distortionFn b q r₀) :
    0 < critScale b q c ∧ critScale b q c < 3 / 4 ∧
      distortionFn b q (critScale b q c) = c * critScale b q c ∧
      ∀ r ∈ Ioc (critScale b q c) (3 / 4), distortionFn b q r < c * r := by
  obtain ⟨r₀, hr₀, hr₀D⟩ := hsmall
  set g : ℝ → ℝ := fun r ↦ distortionFn b q r - c * r with hg
  have hgc : ContinuousOn g (Icc 0 (3 / 4)) :=
    (continuousOn_distortionFn hX hb).sub (continuousOn_const.mul continuousOn_id)
  -- IVT: a zero of `g` in `[a, 3/4]` whenever `g a ≥ 0`
  have ivt : ∀ a ∈ Icc (0 : ℝ) (3 / 4), 0 ≤ g a → ∃ z ∈ Icc a (3 / 4), g z = 0 := by
    intro a ha hga
    have := intermediate_value_Icc' ha.2 (hgc.mono (Icc_subset_Icc ha.1 le_rfl))
    exact this ⟨by simp only [hg]; linarith, hga⟩
  set S := {r | r ∈ Ioc (0 : ℝ) (3 / 4) ∧ distortionFn b q r = c * r} with hS
  set S' := {r ∈ Icc r₀ (3 / 4) | g r = 0} with hS'
  have hS'closed : IsClosed S' := by
    have := (hgc.mono (Icc_subset_Icc hr₀.1.le le_rfl)).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext r
    simp [hS', mem_Icc]
  obtain ⟨z₀, hz₀, hgz₀⟩ := ivt r₀ ⟨hr₀.1.le, hr₀.2.le⟩ (by simp only [hg]; linarith)
  have hS'ne : S'.Nonempty := ⟨z₀, hz₀, hgz₀⟩
  have hS'bdd : BddAbove S' := ⟨3 / 4, fun r hr ↦ hr.1.2⟩
  have hρS' : sSup S' ∈ S' := hS'closed.csSup_mem hS'ne hS'bdd
  have hS'S : S' ⊆ S := fun r hr ↦
    ⟨⟨hr₀.1.trans_le hr.1.1, hr.1.2⟩, by have := hr.2; simp only [hg] at this; linarith⟩
  have hSbdd : BddAbove S := ⟨3 / 4, fun r hr ↦ hr.1.2⟩
  have hρeq : critScale b q c = sSup S' := by
    refine le_antisymm (csSup_le (hS'ne.mono hS'S) fun r hr ↦ ?_)
      (csSup_le_csSup hSbdd hS'ne hS'S)
    by_cases hrr₀ : r₀ ≤ r
    · exact le_csSup hS'bdd ⟨⟨hrr₀, hr.1.2⟩, by simp only [hg]; linarith [hr.2]⟩
    · exact (le_of_not_ge hrr₀).trans hρS'.1.1
  rw [hρeq]
  obtain ⟨⟨hρ₁, hρ₂⟩, hgρ⟩ := hρS'
  have hgρ' : distortionFn b q (sSup S') = c * sSup S' := by simp only [hg] at hgρ; linarith
  have habove : ∀ r ∈ Ioc (sSup S') (3 / 4), distortionFn b q r < c * r := by
    intro r hr
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hgz⟩ := ivt r ⟨by linarith [hr.1, hr₀.1], hr.2⟩ (by simp only [hg]; linarith)
    have : z ≤ sSup S' :=
      le_csSup hS'bdd ⟨⟨by linarith [hz.1, hr.1], hz.2⟩, hgz⟩
    linarith [hz.1, hr.1]
  refine ⟨hr₀.1.trans_le hρ₁, lt_of_le_of_ne hρ₂ fun h ↦ ?_, hgρ', habove⟩
  rw [h] at hgρ'
  linarith

/-- **Anchoring of the cells** (paper (21)). -/
theorem anchored_cell {b : X → V} {q x : X} {c ρ C : ℝ} {Λ : ℝ≥0}
    (hb : LipschitzOnWith Λ b (closedBall q (3 / 4))) (hρ : 0 < ρ) (hC : 1 < C)
    (hCc : 1 / 2 ≤ C * (1 - c))
    (hcrit : ∀ r ∈ Ioc ρ (3 / 4), distortionFn b q r < c * r)
    (hx : dist x q ≤ 3 / 4) (hbx : dist (b x) (b q) < ρ / 2) : dist x q < C * ρ := by
  by_contra hcon
  push Not at hcon
  set s := dist x q with hs
  have hρs : ρ < s := lt_of_lt_of_le (by nlinarith) hcon
  have hD := hcrit s ⟨hρs, hx⟩
  have hle := le_distortionFn (hb.mono (closedBall_subset_closedBall hx))
    (x := x) (y := q) (mem_closedBall.2 le_rfl) (mem_closedBall_self (by linarith))
  rw [← hs] at hle
  have h1 : s - dist (b x) (b q) < c * s := lt_of_le_of_lt ((le_abs_self _).trans hle) hD
  -- `(1 - c) s ≥ (1 - c) C ρ ≥ ρ / 2`
  have h2 : (1 - c) * s ≥ ρ / 2 := by
    have h1c : 0 < 1 - c := by
      by_contra h; push Not at h
      nlinarith
    calc (1 - c) * s ≥ (1 - c) * (C * ρ) := mul_le_mul_of_nonneg_left hcon h1c.le
      _ = (C * (1 - c)) * ρ := by ring
      _ ≥ (1 / 2) * ρ := mul_le_mul_of_nonneg_right hCc hρ.le
      _ = ρ / 2 := by ring
  linarith

end Generic

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- The composition of `b : M → ℝᵏ` with a radial geodesic `t ↦ exp_q(t θ)` has derivative
`db_q(θ)` at `t = 0`. -/
theorem hasFDerivAt_comp_expMap_smul_zero {k : ℕ} {b : M → 𝔼 k} {q : M}
    (hb : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) b q) (θ : 𝔼 n) :
    HasFDerivAt (fun t : ℝ ↦ b (expMap (E := 𝔼 n) q (t • θ : 𝔼 n)))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) b q θ)) 0 := by
  have hγ := hasMFDerivAt_expMap_smul (p := q) (u := θ) (t := 0)
    (zero_mem_geodesicDomain q θ)
  have hγ0 : expMap (E := 𝔼 n) q ((0 : ℝ) • θ : 𝔼 n) = q := by
    rw [zero_smul]; exact expMap_zero q
  have hb' : HasMFDerivAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) b (expMap (E := 𝔼 n) q ((0 : ℝ) • θ : 𝔼 n))
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) b q) := by
    rw [hγ0]; exact hb.hasMFDerivAt
  have h := hb'.comp (0 : ℝ) hγ
  have h1 := hasMFDerivAt_iff_hasFDerivAt.mp h
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_)
  have hd : dExp q ((0 : ℝ) • θ) θ = θ := by
    rw [zero_smul, dExp, mfderiv_expMap_zero]; rfl
  change mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) b q ((1 : ℝ →L[ℝ] ℝ) r • dExp q ((0 : ℝ) • θ) θ) =
    (1 : ℝ →L[ℝ] ℝ) r • mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) b q θ
  rw [hd, map_smul]

omit [CompleteSpace M] in
/-- **Small scales are subcritical when `k < n`**: for every `c < 1` there is `r₀ ∈ (0, R)` with
`c r₀ < D_{q,b}(r₀)`. -/
theorem exists_distortionFn_gt {k : ℕ} (hk : k < n) {b : M → 𝔼 k} {q : M} {R : ℝ}
    (hR : 0 < R) {Λ : ℝ≥0}
    (hbL : LipschitzOnWith Λ (fun z : MetricOf M ↦ b (ofMetricOf z)) (closedBall (toMetricOf q) R))
    (hb : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) b q) {c : ℝ} (hc : c < 1) :
    ∃ r₀ ∈ Ioo (0 : ℝ) R,
      c * r₀ < distortionFn (fun z : MetricOf M ↦ b (ofMetricOf z)) (toMetricOf q) r₀ := by
  -- a unit kernel vector of `db_q`
  let L : (𝔼 n) →L[ℝ] (𝔼 k) := mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) b q
  have hker : LinearMap.ker (L : (𝔼 n) →ₗ[ℝ] (𝔼 k)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt
      (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; exact hk)
  obtain ⟨v, hvker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  set nv : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ v
  have hnv : 0 < nv := @norm_pos_iff (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ v |>.2 hv0
  set θ : 𝔼 n := nv⁻¹ • v
  have hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ θ = 1 := by
    rw [tnorm_smul, abs_of_pos (inv_pos.2 hnv), inv_mul_cancel₀ hnv.ne']
  have hLθ : L θ = 0 := by
    have : L v = 0 := hvker
    simp [θ, this]
  -- normal ball
  obtain ⟨r₁, hr₁, e, he⟩ := exists_isNormalBall (E := 𝔼 n) q
  have hdist : ∀ t ∈ Ico (0 : ℝ) r₁,
      edist q (expMap (E := 𝔼 n) q (t • θ : 𝔼 n)) = ENNReal.ofReal t := by
    intro t ht
    have hnorm : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (t • θ : 𝔼 n) = t :=
      tnorm_unit_smul q hθ ht.1
    have hmem : (t • θ : 𝔼 n) ∈ tangentBall (𝔼 n) q r₁ :=
      mem_tangentBall_iff_norm.2 (hnorm.trans_lt ht.2)
    rw [he.edist_expMap hmem, hnorm]
  -- little-o along the geodesic
  have hD := hasFDerivAt_comp_expMap_smul_zero hb θ
  have hLθ' : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 k) b q θ = 0 := hLθ
  rw [hLθ'] at hD
  have hD0 : HasFDerivAt (fun t : ℝ ↦ b (expMap (E := 𝔼 n) q (t • θ : 𝔼 n)))
      (0 : ℝ →L[ℝ] 𝔼 k) 0 := hD.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by
        change (1 : ℝ →L[ℝ] ℝ) x • (0 : 𝔼 k) = 0; exact smul_zero _)
  set ε : ℝ := (1 - c) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hD0).def hε
  simp only [zero_add, zero_apply, sub_zero] at hlo
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min r₁ R) ∧
      ‖b (expMap (E := 𝔼 n) q (t • θ : 𝔼 n)) - b (expMap (E := 𝔼 n) q ((0 : ℝ) • θ : 𝔼 n))‖ ≤
        ε * ‖t‖ :=
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hr₁ hR)) fun _ ht ↦ ht).and
      (nhdsWithin_le_nhds hlo)
  obtain ⟨t, ⟨ht0, htm⟩, htε⟩ := hev.exists
  have htr₁ : t < r₁ := htm.trans_le (min_le_left _ _)
  have htR : t < R := htm.trans_le (min_le_right _ _)
  have hγ0 : expMap (E := 𝔼 n) q ((0 : ℝ) • θ : 𝔼 n) = q := by
    rw [zero_smul]; exact expMap_zero q
  rw [hγ0, Real.norm_eq_abs, abs_of_pos ht0] at htε
  set x : M := expMap (E := 𝔼 n) q (t • θ : 𝔼 n)
  have hdx : dist (toMetricOf q) (toMetricOf x) = t := by
    rw [dist_toMetricOf, hdist t ⟨ht0.le, htr₁⟩, ENNReal.toReal_ofReal ht0.le]
  refine ⟨t, ⟨ht0, htR⟩, ?_⟩
  have hle := le_distortionFn (hbL.mono (closedBall_subset_closedBall htR.le))
    (x := toMetricOf q) (y := toMetricOf x) (mem_closedBall_self ht0.le)
    (mem_closedBall.2 (by rw [dist_comm, hdx]))
  rw [hdx] at hle
  have hbd : dist (b (ofMetricOf (toMetricOf q))) (b (ofMetricOf (toMetricOf x))) ≤ ε * t := by
    rw [dist_comm, dist_eq_norm]; exact htε
  have : t - ε * t ≤ distortionFn (fun z : MetricOf M ↦ b (ofMetricOf z)) (toMetricOf q) t :=
    le_trans (by linarith) ((le_abs_self _).trans hle)
  have hct : c * t < t - ε * t := by simp only [ε]; nlinarith
  linarith

end Manifold

end IntermediateCurvature
