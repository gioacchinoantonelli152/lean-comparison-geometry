module

public import RicciGeometry.Soul.InwardConeAux
public import RicciGeometry.Manifold.HopfRinowNotes

/-!
# Lemma 13.7, items 8 and 10: the cone `D_p` of inward directions

Lecture notes, Lemma 13.7, items 8 and 10 (pp. 74-77).

* `isOpen_relCone_preimage` -- `D_p` is open in `E_p` for `p ∈ bd C` (from the openness of
  `exp_p⁻¹(ri C)` in `E_p`);
* `relCone_isOpenCone` -- **item 8**: `D_p ⊆ E_p` is a nonempty open cone;
* `relCone_eq_of_closest` -- **item 10**: if `p = σ(ℓ)` realizes the distance from `x ∈ ri C` to
  `bd C` along the unit-speed minimizing geodesic `σ`, then
  `D_p = {v ∈ E_p | ⟨v, -σ̇(ℓ)⟩ > 0}`.

Proof of item 10. `e = -σ̇(ℓ)` is a unit vector with `exp_p(t e) = σ(ℓ - t) ∈ ri C`, so `e ∈ D_p`.
For `y = σ(ℓ/2)` the vector `w₀ = exp_y⁻¹ p` is minimizing and nonconjugate (reversal), with radial
velocity `-(ℓ/2) e`; by the uniform first variation `exists_decrease_nhds`, for `v` with `⟨v, e⟩ > 0`
the points `exp_p(t v')` (`v'` near `v`, small `t`) are closer to `y` than every point of `bd C`.
Hence the set of `v ∈ E_p`, `⟨v, e⟩ > 0` lying in `D_p` is nonempty (`e`), open (item 8) and
relatively closed (exit times, `exists_exit_time`, and the dichotomy `geodesic_relInt_dichotomy`)
in the half-space, which is connected. Conversely `⟨v, e⟩ ≤ 0` for `v ∈ D_p` is excluded by the
openness of `D_p` and `not_mem_relCone_of_neg_mem`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] {C : Set M}

/-- **Item 4 for a geodesic ray**: if `x ∈ ri C` and `γ_{x,u}(ℓ) ∈ C` (`ℓ > 0`), then `γ_{x,u}(s) ∈ ri C`
for `0 ≤ s < ℓ`. -/
theorem mem_relInt_of_geodesic_endpoint (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {x : M} {u : TangentSpace 𝓘(ℝ, 𝔼 n) x} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hx : x ∈ relInt (n := n) C) (h1 : geodesic x u ℓ ∈ C) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) ℓ) :
    geodesic x u s ∈ relInt (n := n) C := by
  have hg : ∀ t : ℝ, geodesic x (((ℓ • (u : 𝔼 n) : 𝔼 n)) : TangentSpace 𝓘(ℝ, 𝔼 n) x) t =
      geodesic x u (ℓ * t) := fun t ↦
    geodesic_smul (E := 𝔼 n) (mem_geodesicDomain_univ _ _ _)
  have h2 := geodesic_mem_relInt hne htc hcpt hx
    (v := ((ℓ • (u : 𝔼 n) : 𝔼 n) : TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (by rw [hg, mul_one]; exact h1) (t := s / ℓ)
    ⟨div_nonneg hs.1 hℓ.le, (div_lt_one hℓ).2 hs.2⟩
  rwa [hg, mul_div_cancel₀ _ hℓ.ne'] at h2

/-- `D_p` is open in `E_p` for `p ∈ bd C`. -/
theorem isOpen_relCone_preimage (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relBd (n := n) C) :
    IsOpen {v : relTangent (n := n) C p | (v : 𝔼 n) ∈ relCone (n := n) C p} := by
  have hO := isOpen_expMap_preimage_relInt hne htc hcpt hp.1
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨hv0, t, ht, hvN⟩
  have hm : Continuous fun v' : relTangent (n := n) C p ↦ t • v' := continuous_id.const_smul t
  refine Filter.mem_of_superset ((hO.preimage hm).mem_nhds ?_) ?_
  · show expMap (E := 𝔼 n) p (t • (v : 𝔼 n) : 𝔼 n) ∈ relInt (n := n) C
    exact hvN
  · intro v' hv'
    have hv'' : expMap (E := 𝔼 n) p (t • (v' : 𝔼 n) : 𝔼 n) ∈ relInt (n := n) C := hv'
    refine ⟨fun h0 ↦ ?_, t, ht, hv''⟩
    have h00 : expMap (E := 𝔼 n) p (0 : 𝔼 n) = p := expMap_zero p
    rw [h0, smul_zero, h00] at hv''
    exact hp.2 hv''

/-- **Lemma 13.7 (8)**. For `p ∈ bd C`, `D_p` is a nonempty open cone in `E_p`. -/
theorem relCone_isOpenCone (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relBd (n := n) C) :
    relCone (n := n) C p ⊆ relTangent (n := n) C p ∧ (relCone (n := n) C p).Nonempty ∧
      IsOpen (((↑) : relTangent (n := n) C p → 𝔼 n) ⁻¹' relCone (n := n) C p) ∧
      ∀ c : ℝ, 0 < c → ∀ v ∈ relCone (n := n) C p, c • v ∈ relCone (n := n) C p := by
  refine ⟨Submodule.subset_span, ?_, isOpen_relCone_preimage hne htc hcpt hp, ?_⟩
  · obtain ⟨y, hy⟩ := relInt_nonempty (n := n) hne
    obtain ⟨v, hv, -, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) p y
    refine ⟨v, fun h0 ↦ hp.2 ?_, 1, one_pos, by rw [one_smul, hv]; exact hy⟩
    have h00 : expMap (E := 𝔼 n) p (0 : 𝔼 n) = p := expMap_zero p
    rw [h0, h00] at hv
    exact hv ▸ hy
  · rintro c hc v ⟨hv0, t, ht, hvN⟩
    refine ⟨smul_ne_zero hc.ne' hv0, t / c, div_pos ht hc, ?_⟩
    rwa [smul_smul, div_mul_cancel₀ _ hc.ne']

/-- **The inward unit vector at a closest point is in `D_p`.** Under the hypotheses of item 10,
`e = -σ̇(ℓ)` is a unit vector at `p = σ(ℓ)` with `exp_p(t e) = σ(ℓ - t) ∈ ri C` for `0 < t ≤ ℓ`. -/
theorem inward_mem_relCone_of_closest (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {x : M} {u : TangentSpace 𝓘(ℝ, 𝔼 n) x} {ℓ : ℝ}
    (hx : x ∈ relInt (n := n) C) (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1)
    (hmin : edist x (geodesic x u ℓ) = ENNReal.ofReal ℓ)
    (hp : geodesic x u ℓ ∈ relBd (n := n) C) :
    (-(geodesicFlow (⟨x, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ℓ).2 : 𝔼 n) ∈
        relCone (n := n) C (geodesic x u ℓ) ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x u ℓ)) _
        (-(geodesicFlow (⟨x, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ℓ).2 : 𝔼 n) = 1 := by
  set p : M := geodesic x u ℓ with hpdef
  set ξ : TangentBundle 𝓘(ℝ, 𝔼 n) M := ⟨x, u⟩ with hξ
  set e : 𝔼 n := -(geodesicFlow ξ ℓ).2 with hedef
  set N : Set M := relInt (n := n) C with hN
  have hℓ : 0 < ℓ := by
    by_contra h
    push Not at h
    rw [ENNReal.ofReal_of_nonpos h] at hmin
    exact hp.2 ((edist_eq_zero.1 hmin) ▸ hx)
  have he1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e = 1 := by
    have h1 := tnorm_geodesicFlow (E := 𝔼 n) x u ℓ
    rw [hu] at h1
    show @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesicFlow ξ ℓ).1) _ (-(geodesicFlow ξ ℓ).2) = 1
    rw [norm_neg]; exact h1
  have hep : ∀ τ : ℝ, geodesic p (e : TangentSpace 𝓘(ℝ, 𝔼 n) p) τ = geodesic x u (ℓ - τ) := fun τ ↦
    geodesic_reverse (E := 𝔼 n) ξ ℓ τ
  have hσN : ∀ s ∈ Ico (0 : ℝ) ℓ, geodesic x u s ∈ N := fun s hs ↦
    mem_relInt_of_geodesic_endpoint hne htc hcpt hℓ hx hp.1 hs
  have hexpe : ∀ t : ℝ, expMap (E := 𝔼 n) p (t • e : 𝔼 n) = geodesic x u (ℓ - t) := fun t ↦
    (expMap_smul_eq (E := 𝔼 n) p e t).trans (hep t)
  refine ⟨⟨fun h0 ↦ ?_, ℓ / 2, by positivity, ?_⟩, he1⟩
  · have h5 := (tnorm_eq_zero (E := 𝔼 n) p).2 h0
    rw [he1] at h5
    exact one_ne_zero h5
  · rw [hexpe]
    exact hσN _ ⟨by linarith, by linarith⟩

/-- **Lemma 13.7 (10)**. -/
theorem relCone_eq_of_closest (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {x : M} {u : TangentSpace 𝓘(ℝ, 𝔼 n) x} {ℓ : ℝ}
    (hx : x ∈ relInt (n := n) C) (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1)
    (hmin : edist x (geodesic x u ℓ) = ENNReal.ofReal ℓ)
    (hp : geodesic x u ℓ ∈ relBd (n := n) C)
    (hreal : Metric.infEDist x (relBd (n := n) C) = edist x (geodesic x u ℓ)) :
    relCone (n := n) C (geodesic x u ℓ) =
      {v | v ∈ relTangent (n := n) C (geodesic x u ℓ) ∧
        0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x u ℓ)) _ v
          (-(geodesicFlow (⟨x, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ℓ).2)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hk : setDim (n := 0) C = 0 := Nat.le_zero.1 (setDim_le (n := 0) C)
    exact hp.2 (subset_relInt_of_isEmbeddedSubmanifold (singleton_subset_iff.2 hp.1)
      (by rw [hk]; exact isEmbeddedSubmanifold_singleton _) (mem_singleton _))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℝ (𝔼 n) = m + 1 :=
    ⟨n - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
  set p : M := geodesic x u ℓ with hpdef
  set ξ : TangentBundle 𝓘(ℝ, 𝔼 n) M := ⟨x, u⟩ with hξ
  set e : 𝔼 n := -(geodesicFlow ξ ℓ).2 with hedef
  set N : Set M := relInt (n := n) C with hN
  set E : Submodule ℝ (𝔼 n) := relTangent (n := n) C p with hE
  have hℓ : 0 < ℓ := by
    by_contra h
    push Not at h
    rw [ENNReal.ofReal_of_nonpos h] at hmin
    exact hp.2 ((edist_eq_zero.1 hmin) ▸ hx)
  -- the reversed unit vector `e` at `p`
  have he1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e = 1 := by
    have h1 := tnorm_geodesicFlow (E := 𝔼 n) x u ℓ
    rw [hu] at h1
    show @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesicFlow ξ ℓ).1) _ (-(geodesicFlow ξ ℓ).2) = 1
    rw [norm_neg]; exact h1
  have hep : ∀ τ : ℝ, geodesic p (e : TangentSpace 𝓘(ℝ, 𝔼 n) p) τ = geodesic x u (ℓ - τ) := fun τ ↦
    geodesic_reverse (E := 𝔼 n) ξ ℓ τ
  have hσN : ∀ s ∈ Ico (0 : ℝ) ℓ, geodesic x u s ∈ N := fun s hs ↦
    mem_relInt_of_geodesic_endpoint hne htc hcpt hℓ hx hp.1 hs
  have hexpe : ∀ t : ℝ, expMap (E := 𝔼 n) p (t • e : 𝔼 n) = geodesic x u (ℓ - t) := fun t ↦
    (expMap_smul_eq (E := 𝔼 n) p e t).trans (hep t)
  have hinner_e : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e e = 1 := by
    have := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ e
    rw [he1, one_pow] at this
    exact this
  have he_cone : e ∈ relCone (n := n) C p := by
    refine ⟨fun h0 ↦ ?_, ℓ / 2, by positivity, ?_⟩
    · have h5 := (tnorm_eq_zero (E := 𝔼 n) p).2 h0
      rw [he1] at h5
      exact one_ne_zero h5
    · rw [hexpe]
      exact hσN _ ⟨by linarith, by linarith⟩
  have he_E : e ∈ E := Submodule.subset_span he_cone
  -- `ℓ e` is a minimizing vector at `p`
  have hx_e : expMap (E := 𝔼 n) p (ℓ • e : 𝔼 n) = x := by
    rw [hexpe, sub_self]; exact geodesic_zero x u
  have hseg : (ℓ • e : 𝔼 n) ∈ segDom (𝔼 n) p := by
    show edist p (expMap (E := 𝔼 n) p (ℓ • e : 𝔼 n)) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (ℓ • e : 𝔼 n))
    rw [hx_e, tnorm_smul, he1, mul_one, abs_of_pos hℓ, edist_comm]
    exact hmin
  have ht₀ : ℓ / 2 ∈ Ioo (0 : ℝ) ℓ := ⟨by positivity, by linarith⟩
  obtain ⟨hθ1, hxq, hseg', hdyx⟩ := reverse_facts (E := 𝔼 n) he1 hseg ht₀
  have hinj := injective_dExp_reverse (E := 𝔼 n) hm he1 hseg ht₀
  have hrad := dExp_reverse_radial (n := n) (M := M) p e (ℓ / 2)
  set q : M := (geodesicFlow (⟨p, e⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) (ℓ / 2)).1 with hq
  set θ : 𝔼 n := -(geodesicFlow (⟨p, e⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) (ℓ / 2)).2 with hθ
  -- distances from `q` to `bd C`
  have hqx : edist q x = ENNReal.ofReal (ℓ - ℓ / 2) := by rw [← hx_e]; exact hdyx
  have hbd : ∀ b ∈ relBd (n := n) C, ENNReal.ofReal (ℓ / 2) ≤ edist q b := by
    intro b hb
    have h1 : ENNReal.ofReal ℓ ≤ edist x b := by
      rw [← hmin, ← hreal]; exact Metric.infEDist_le_edist_of_mem hb
    have h2 : edist x b ≤ edist x q + edist q b := edist_triangle _ _ _
    have h3 : ENNReal.ofReal (ℓ - (ℓ - ℓ / 2)) ≤ edist q b :=
      ofReal_sub_le_of_le_add (by linarith) (by rw [edist_comm]; exact hqx.le) (h1.trans h2)
    have h4 : ℓ - (ℓ - ℓ / 2) = ℓ / 2 := by ring
    rwa [h4] at h3
  have hw0n : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ ((ℓ / 2) • θ : 𝔼 n) = ℓ / 2 := by
    rw [tnorm_smul, hθ1, mul_one, abs_of_pos (by positivity)]
  have hqp : edist q p = ENNReal.ofReal (ℓ / 2) := by
    have h3 : edist q (expMap (E := 𝔼 n) q ((ℓ / 2) • θ : 𝔼 n)) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ ((ℓ / 2) • θ : 𝔼 n)) := hseg'
    exact ((congrArg (edist q) hxq).symm.trans h3).trans (congrArg ENNReal.ofReal hw0n)
  -- uniform first variation
  have hdec : ∀ v : 𝔼 n, 0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v e →
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ Nv ∈ 𝓝 v, ∀ v' ∈ Nv, ∀ t ∈ Ioo (0 : ℝ) t₀,
        expMap (E := 𝔼 n) p (t • v' : 𝔼 n) ∉ relBd (n := n) C := by
    intro v hv
    have hRv : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (-((ℓ / 2) • e : 𝔼 n)) v < 0 := by
      have h1 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (-((ℓ / 2) • e : 𝔼 n)) v =
          -((ℓ / 2) * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e v) := by
        exact (@inner_neg_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ _ ((ℓ / 2) • e : 𝔼 n) v).trans
          (congrArg Neg.neg (@real_inner_smul_left (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ e v (ℓ / 2)))
      have h2 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e v =
          @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v e := real_inner_comm _ _
      rw [h1, h2]
      have : 0 < (ℓ / 2) * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v e := by positivity
      linarith
    obtain ⟨t₀, ht₀pos, Nv, hNv, hlt⟩ := exists_decrease_nhds (y := q) (p := p)
      (w₀ := ((ℓ / 2) • θ : 𝔼 n)) hinj hxq (by rw [hw0n]; exact hqp) hrad hRv
    refine ⟨t₀, ht₀pos, Nv, hNv, fun v' hv' t ht hB ↦ ?_⟩
    have h1 := hlt v' hv' t ht
    have h2 := hbd _ hB
    rw [hqp] at h1
    exact absurd h1 (not_lt.2 h2)
  -- the half-space `H` and the open set `D_p`
  have hopenE : IsOpen {v : E | (v : 𝔼 n) ∈ relCone (n := n) C p} :=
    isOpen_relCone_preimage hne htc hcpt hp
  obtain ⟨B, hB⟩ := exists_innerBilin (n := n) p
  let f : E →ₗ[ℝ] ℝ := ((B.flip e : (𝔼 n) →L[ℝ] ℝ) : (𝔼 n) →ₗ[ℝ] ℝ).comp E.subtype
  have hf : ∀ v : E, f v = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (v : 𝔼 n) e := fun v ↦ by
    show B (v : 𝔼 n) e = _
    exact hB _ _
  set H : Set E := {v | 0 < f v} with hH
  have hHpre : IsPreconnected H := (convex_halfSpace_gt f.isLinear 0).isPreconnected
  set eE : E := ⟨e, he_E⟩ with heE
  have hfe : f eE = 1 := by rw [hf]; exact hinner_e
  have hHsub : H ⊆ {v : E | (v : 𝔼 n) ∈ relCone (n := n) C p} := by
    refine hHpre.subset_of_closure_inter_subset hopenE ⟨eE, by rw [hH]; show 0 < f eE; rw [hfe]; exact one_pos, he_cone⟩ ?_
    rintro v ⟨hvcl, hvH⟩
    have hvpos : 0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (v : 𝔼 n) e := by
      have h1 : 0 < f v := hvH
      rwa [hf] at h1
    have hv0 : (v : 𝔼 n) ≠ 0 := by
      intro h
      have h5 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (v : 𝔼 n) e = 0 := by
        rw [h]; exact @inner_zero_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ _ e
      rw [h5] at hvpos
      exact lt_irrefl _ hvpos
    obtain ⟨t₀, ht₀pos, Nv, hNv, hno⟩ := hdec (v : 𝔼 n) hvpos
    obtain ⟨W₀, hW₀sub, hW₀o, hvW₀⟩ := _root_.mem_nhds_iff.1 hNv
    set W : Set E := ((↑) : E → 𝔼 n) ⁻¹' W₀ with hW
    have hWo : IsOpen W := hW₀o.preimage continuous_subtype_val
    have hray : ∀ v' ∈ W ∩ {v : E | (v : 𝔼 n) ∈ relCone (n := n) C p},
        ∀ t ∈ Ioo (0 : ℝ) t₀, expMap (E := 𝔼 n) p (t • (v' : 𝔼 n) : 𝔼 n) ∈ N := by
      rintro v' ⟨hv'W, hv'0, t', ht', hv'N⟩ t ht
      by_contra hnot
      have hs : ∀ s ∈ Ioc (0 : ℝ) t', expMap (E := 𝔼 n) p (s • (v' : 𝔼 n) : 𝔼 n) ∈ N := by
        intro s hs
        have := expMap_smul_mem_relInt_of_mem hne htc hcpt hp.1 (v := (t' • (v' : 𝔼 n) : 𝔼 n)) hv'N
          (t := s / t') ⟨div_pos hs.1 ht', (div_le_one ht').2 hs.2⟩
        rwa [smul_smul, div_mul_cancel₀ _ ht'.ne'] at this
      set δ : ℝ := min 1 (t' / t) with hδ
      have hδ0 : 0 < δ := lt_min one_pos (div_pos ht' ht.1)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδt : δ * t ≤ t' := by
        have : δ ≤ t' / t := min_le_right _ _
        calc δ * t ≤ t' / t * t := mul_le_mul_of_nonneg_right this ht.1.le
          _ = t' := div_mul_cancel₀ _ ht.1.ne'
      have hδN : expMap (E := 𝔼 n) p (δ • (t • (v' : 𝔼 n) : 𝔼 n) : 𝔼 n) ∈ N := by
        rw [smul_smul]; exact hs (δ * t) ⟨mul_pos hδ0 ht.1, hδt⟩
      obtain ⟨τ, hτ, hτB⟩ := exists_exit_time hne htc hcpt hp.1 hδ0 hδ1 hδN hnot
      have hτt : τ * t < t₀ := by nlinarith [hτ.2, ht.1, ht.2]
      refine hno (v' : 𝔼 n) (hW₀sub hv'W) (τ * t)
        ⟨mul_pos (lt_of_lt_of_le hδ0 hτ.1) ht.1, hτt⟩ ?_
      rw [mul_smul]; exact hτB
    have hvcl' : v ∈ closure (W ∩ {v : E | (v : 𝔼 n) ∈ relCone (n := n) C p}) :=
      hWo.inter_closure ⟨hvW₀, hvcl⟩
    have hexpC : ∀ t ∈ Ioo (0 : ℝ) t₀, expMap (E := 𝔼 n) p (t • (v : 𝔼 n) : 𝔼 n) ∈ C := by
      intro t ht
      have hcont : Continuous fun v' : E ↦ expMap (E := 𝔼 n) p (t • (v' : 𝔼 n) : 𝔼 n) :=
        (continuous_expMap_fiber (E := 𝔼 n) p).comp (continuous_subtype_val.const_smul t)
      have := map_mem_closure hcont hvcl' (fun v' hv' ↦ hray v' hv' t ht)
      exact closure_minimal (relInt_subset (n := n) C) hcpt.isClosed this
    set t₁ : ℝ := t₀ / 2 with ht₁def
    have ht₁ : t₁ ∈ Ioo (0 : ℝ) t₀ := ⟨by positivity, by linarith⟩
    set w : 𝔼 n := t₁ • (v : 𝔼 n) with hwdef
    have hg : ∀ s : ℝ, geodesic p (w : TangentSpace 𝓘(ℝ, 𝔼 n) p) s = expMap (E := 𝔼 n) p (s • w : 𝔼 n) :=
      fun s ↦ (expMap_smul_eq (E := 𝔼 n) p w s).symm
    have h1 : geodesic p (w : TangentSpace 𝓘(ℝ, 𝔼 n) p) 1 ∈ C := by
      rw [hg, one_smul]; exact hexpC t₁ ht₁
    rcases geodesic_relInt_dichotomy hne htc hcpt hp.1 h1 with hd | hd
    · have h2 := hd (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [hg] at h2
      refine ⟨hv0, t₁ / 2, by positivity, ?_⟩
      have e1 : (t₁ / 2) • (v : 𝔼 n) = ((1 / 2 : ℝ) • w : 𝔼 n) := by
        rw [hwdef, smul_smul]; congr 1; ring
      rw [e1]; exact h2
    · exfalso
      have h2 := hd 1 ⟨zero_le_one, le_rfl⟩
      rw [hg, one_smul] at h2
      exact hno (v : 𝔼 n) (hW₀sub hvW₀) t₁ ht₁ h2
  ext v
  constructor
  · intro hv
    have hvE : v ∈ E := Submodule.subset_span hv
    refine ⟨hvE, ?_⟩
    by_contra hneg
    push Not at hneg
    set vE : E := ⟨v, hvE⟩ with hvEdef
    have hfv : f vE ≤ 0 := by rw [hf]; exact hneg
    have hpath : Continuous fun η : ℝ ↦ vE - η • eE :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hev : ∀ᶠ η in 𝓝 (0 : ℝ), (vE - η • eE) ∈ {v : E | (v : 𝔼 n) ∈ relCone (n := n) C p} :=
      hpath.continuousAt.eventually_mem (hopenE.mem_nhds (by simpa using hv))
    obtain ⟨η, hη, hηpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hv₂ : ((vE - η • eE : E) : 𝔼 n) ∈ relCone (n := n) C p := hη
    have hmemH : (-(vE - η • eE) : E) ∈ H := by
      rw [hH]
      show 0 < f (-(vE - η • eE))
      rw [map_neg, map_sub, map_smul, hfe]
      have : (0 : ℝ) < η := hηpos
      simp only [smul_eq_mul, mul_one]
      linarith
    have h3 := hHsub hmemH
    refine not_mem_relCone_of_neg_mem hne htc hcpt hp hv₂ ?_
    exact h3
  · rintro ⟨hvE, hvpos⟩
    have : (⟨v, hvE⟩ : E) ∈ H := by
      rw [hH]; show 0 < f ⟨v, hvE⟩; rw [hf]; exact hvpos
    exact hHsub this

end RicciGeometry
