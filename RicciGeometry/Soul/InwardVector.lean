module

public import RicciGeometry.Soul.InwardCone
public import RicciGeometry.Soul.InwardVectorAux
public import RicciGeometry.Soul.RelTangentCont

/-!
# Lemma 13.7, item 9: the inward unit vector

Lecture notes, Lemma 13.7 (9) (pp. 74-77, "limiting argument from 10 (exercise)").

* `exists_closest_data` -- for `x ∈ ri C` (and `bd C ≠ ∅`) a unit-speed minimizing geodesic from `x`
  to a nearest point of `bd C`, i.e. the hypotheses of item 10;
* `exists_weak_inward` -- for `p ∈ bd C` there is `w ∈ E_p`, `w ≠ 0`, with `⟨w, v⟩ ≥ 0` for all
  `v ∈ D_p`;
* `exists_inward_unit` -- **item 9**: `∃ e ∈ E_p`, `‖e‖ = 1`, `⟨e, v⟩ > 0` for every `v ∈ D_p`;
* `exists_inward_vector` -- the form needed by `distBd_concave_core` (`hinward`).

Proof of the weak form (the printed limit). Take `x → p` along an ultrafilter inside `ri C`, the
nearest points `b_x ∈ bd C` (so `b_x → p`), and the inward unit vectors `e_x = -σ̇_x(ℓ_x) ∈ D_{b_x}`
(item 10). The normalized coordinates of `e_x` in the trivialization at `p` converge in `TM`
(`exists_coord_limit`) to some `w ≠ 0`, which lies in `E_p` since the graph of `p ↦ E_p` is closed
(item 6, `isClosed_relTangent_graph`). For `v ∈ D_p` let `y = exp_p(t₀ v)` with `t₀ v` in a normal
ball; the reversed minimizing vectors `ν_x` from `b_x` to `y` lie in `D_{b_x}` so `⟨ν_x, e_x⟩ > 0`
(item 10), they converge in `TM` to a minimizing vector from `p` to `y`, which is `t₀ v` by
injectivity of `exp_p` on the normal ball (`exists_reversed_limit`), and the pairing passes to the
limit (`inner_limit_nonneg`). Strictness follows from the openness of `D_p` in `E_p` (item 8).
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

/-- **A unit-speed minimizing geodesic to a nearest point of `bd C`.** -/
theorem exists_closest_data (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) (hBne : (relBd (n := n) C).Nonempty) {x : M}
    (hx : x ∈ relInt (n := n) C) :
    ∃ (u : 𝔼 n) (ℓ : ℝ), @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1 ∧
      edist x (geodesic x (u : TangentSpace 𝓘(ℝ, 𝔼 n) x) ℓ) = ENNReal.ofReal ℓ ∧
      geodesic x (u : TangentSpace 𝓘(ℝ, 𝔼 n) x) ℓ ∈ relBd (n := n) C ∧
      Metric.infEDist x (relBd (n := n) C) =
        edist x (geodesic x (u : TangentSpace 𝓘(ℝ, 𝔼 n) x) ℓ) := by
  have hBcl : IsClosed (relBd (n := n) C) := isClosed_relBd hne htc hcpt
  have hBcpt : IsCompact (relBd (n := n) C) := hcpt.of_isClosed_subset hBcl (relBd_subset C)
  obtain ⟨b, hbB, hbx⟩ := hBcpt.exists_infEDist_eq_edist hBne x
  obtain ⟨v, hv1, hv2, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) x b
  have h00 : expMap (E := 𝔼 n) x (0 : 𝔼 n) = x := expMap_zero x
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [h00] at hv1
    exact hbB.2 (hv1 ▸ hx)
  set ℓ : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v with hℓ
  have hℓ0 : 0 < ℓ := lt_of_le_of_ne (tnorm_nonneg x v) (Ne.symm ((tnorm_eq_zero x).not.mpr hv0))
  set u : 𝔼 n := ℓ⁻¹ • v with hudef
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1 := by
    rw [hudef, tnorm_smul, abs_of_pos (inv_pos.mpr hℓ0), ← hℓ, inv_mul_cancel₀ hℓ0.ne']
  have hℓu : (ℓ • u : 𝔼 n) = v := by rw [hudef, smul_smul, mul_inv_cancel₀ hℓ0.ne', one_smul]
  have hgeo : geodesic x (u : TangentSpace 𝓘(ℝ, 𝔼 n) x) ℓ = b :=
    (expMap_smul_eq (E := 𝔼 n) x u ℓ).symm.trans ((congrArg (expMap (E := 𝔼 n) x) hℓu).trans hv1)
  refine ⟨u, ℓ, hu, ?_, ?_, ?_⟩
  · rw [hgeo]; exact hv2
  · rw [hgeo]; exact hbB
  · rw [hgeo]; exact hbx

/-- **Item 9, weak form.** For `p ∈ bd C` there is `w ∈ E_p`, `w ≠ 0`, with `⟨w, v⟩_p ≥ 0` for all
`v ∈ D_p`. -/
theorem exists_weak_inward (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relBd (n := n) C) :
    ∃ w : 𝔼 n, w ∈ relTangent (n := n) C p ∧ w ≠ 0 ∧
      ∀ v ∈ relCone (n := n) C p, 0 ≤ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w v := by
  set N : Set M := relInt (n := n) C with hN
  have hBne : (relBd (n := n) C).Nonempty := ⟨p, hp⟩
  have hdata : ∀ x : M, ∃ (u : 𝔼 n) (ℓ : ℝ), x ∈ N →
      (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1 ∧
        edist x (geodesic x (u : TangentSpace 𝓘(ℝ, 𝔼 n) x) ℓ) = ENNReal.ofReal ℓ ∧
        geodesic x (u : TangentSpace 𝓘(ℝ, 𝔼 n) x) ℓ ∈ relBd (n := n) C ∧
        Metric.infEDist x (relBd (n := n) C) =
          edist x (geodesic x (u : TangentSpace 𝓘(ℝ, 𝔼 n) x) ℓ)) := by
    intro x
    by_cases hx : x ∈ N
    · obtain ⟨u, ℓ, h⟩ := exists_closest_data hne htc hcpt hBne hx
      exact ⟨u, ℓ, fun _ ↦ h⟩
    · exact ⟨0, 0, fun h ↦ absurd h hx⟩
  choose! u ℓ hu using hdata
  set bf : M → M := fun x ↦ geodesic x (u x : TangentSpace 𝓘(ℝ, 𝔼 n) x) (ℓ x) with hbf
  set ef : M → 𝔼 n := fun x ↦
    -(geodesicFlow (⟨x, u x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) (ℓ x)).2 with hef
  -- the ultrafilter
  have hclos : (𝓝[N] p).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, hN, closure_relInt hne htc hcpt]; exact hp.1
  set 𝒰 : Ultrafilter M := Ultrafilter.of (𝓝[N] p) with h𝒰def
  have h𝒰 : (𝒰 : Filter M) ≤ 𝓝[N] p := Ultrafilter.of_le _
  have hxN : ∀ᶠ x in (𝒰 : Filter M), x ∈ N := h𝒰 self_mem_nhdsWithin
  have hxp : Tendsto (fun x : M ↦ x) (𝒰 : Filter M) (𝓝 p) := h𝒰.trans nhdsWithin_le_nhds
  -- the nearest points converge to `p`
  have hbd : ∀ x ∈ N, edist (bf x) p ≤ 2 * edist x p := by
    intro x hx
    have h1 : edist x (bf x) ≤ edist x p := by
      rw [← (hu x hx).2.2.2]
      exact Metric.infEDist_le_edist_of_mem hp
    calc edist (bf x) p ≤ edist (bf x) x + edist x p := edist_triangle _ _ _
      _ ≤ edist x p + edist x p := by rw [edist_comm]; exact add_le_add h1 le_rfl
      _ = 2 * edist x p := (two_mul _).symm
  have hb_tend : Tendsto bf (𝒰 : Filter M) (𝓝 p) := by
    have h0 : Tendsto (fun x : M ↦ edist x p) (𝒰 : Filter M) (𝓝 0) := tendsto_iff_edist_tendsto_0.1 hxp
    have h2 : Tendsto (fun x : M ↦ 2 * edist x p) (𝒰 : Filter M) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      simpa using this
    exact tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h2 (Eventually.of_forall fun _ ↦ zero_le)
      (hxN.mono fun x hx ↦ hbd x hx))
  -- the inward vectors
  have hein : ∀ x ∈ N, ef x ∈ relCone (n := n) C (bf x) ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (bf x)) _ (ef x) = 1 := fun x hx ↦
    inward_mem_relCone_of_closest hne htc hcpt hx (hu x hx).1 (hu x hx).2.1 (hu x hx).2.2.1
  have he_ne : ∀ᶠ x in (𝒰 : Filter M), ef x ≠ 0 := by
    filter_upwards [hxN] with x hx
    exact (hein x hx).1.1
  obtain ⟨r, w, hrpos, hw0, hZ⟩ := exists_coord_limit 𝒰 hb_tend he_ne
  -- `w ∈ E_p` (closed graph)
  have hgraph : ∀ᶠ x in (𝒰 : Filter M), (⟨bf x, r x • ef x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈
      {z : TangentBundle 𝓘(ℝ, 𝔼 n) M | z.1 ∈ C ∧ (z.2 : 𝔼 n) ∈ relTangent (n := n) C z.1} := by
    filter_upwards [hxN] with x hx
    refine ⟨relBd_subset (n := n) C (hu x hx).2.2.1, ?_⟩
    show (r x • ef x : 𝔼 n) ∈ relTangent (n := n) C (bf x)
    exact Submodule.smul_mem (relTangent (n := n) C (bf x)) (r x)
      (Submodule.subset_span (hein x hx).1)
  have hwE : w ∈ relTangent (n := n) C p :=
    ((isClosed_relTangent_graph hne htc hcpt).mem_of_tendsto hZ hgraph).2
  refine ⟨w, hwE, hw0, fun v hv ↦ ?_⟩
  obtain ⟨hv0, t', ht', hvN⟩ := hv
  -- a small multiple of `v` inside a normal ball
  obtain ⟨r₀, hr₀, e₀, hnb⟩ := exists_isNormalBall (E := 𝔼 n) (M := M) p
  set nv : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v with hnv
  have hnvnn : 0 ≤ nv := tnorm_nonneg p v
  set t₀ : ℝ := min t' (r₀ / (2 * (nv + 1))) with ht₀
  have ht₀pos : 0 < t₀ := lt_min ht' (by positivity)
  have ht₀t' : t₀ ≤ t' := min_le_left _ _
  have hy : expMap (E := 𝔼 n) p (t₀ • v : 𝔼 n) ∈ N := by
    have h1 := expMap_smul_mem_relInt_of_mem hne htc hcpt hp.1 (v := (t' • v : 𝔼 n)) hvN
      (t := t₀ / t') ⟨div_pos ht₀pos ht', (div_le_one ht').2 ht₀t'⟩
    rwa [smul_smul, div_mul_cancel₀ _ ht'.ne'] at h1
  set y : M := expMap (E := 𝔼 n) p (t₀ • v : 𝔼 n) with hydef
  have htn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (t₀ • v : 𝔼 n) < r₀ := by
    rw [tnorm_smul, abs_of_pos ht₀pos, ← hnv]
    have h1 : t₀ ≤ r₀ / (2 * (nv + 1)) := min_le_right _ _
    calc t₀ * nv ≤ r₀ / (2 * (nv + 1)) * nv := mul_le_mul_of_nonneg_right h1 hnvnn
      _ < r₀ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  obtain ⟨ν, d, hν, hd1, hd2, hνt⟩ := exists_reversed_limit (n := n) 𝒰 hb_tend (y := y)
  -- `d = t₀ v`
  have htmem : (t₀ • v : 𝔼 n) ∈ tangentBall (𝔼 n) p r₀ := by
    show (t₀ • v : 𝔼 n) ∈ @Metric.ball (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ 0 r₀
    exact mem_ball_zero_iff.2 htn
  have hdist : edist p y = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (t₀ • v : 𝔼 n)) :=
    hnb.edist_expMap htmem
  have hdn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ d =
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (t₀ • v : 𝔼 n) :=
    (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).1 (hd2.symm.trans hdist)
  have hdmem : d ∈ tangentBall (𝔼 n) p r₀ := by
    show d ∈ @Metric.ball (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ 0 r₀
    exact mem_ball_zero_iff.2 (hdn.trans_lt htn)
  have hdeq : d = (t₀ • v : 𝔼 n) := hnb.injOn_expMap hdmem htmem hd1
  -- positivity from item 10
  have hpos : ∀ᶠ x in (𝒰 : Filter M),
      0 ≤ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (bf x)) _ (ν x) ((r x • ef x : 𝔼 n)) := by
    filter_upwards [hxN, hrpos] with x hx hr
    have hcone : ν x ∈ relCone (n := n) C (bf x) := by
      refine ⟨fun h0 ↦ ?_, 1, one_pos, ?_⟩
      · have h1 := (hν x).1
        have h00 : expMap (E := 𝔼 n) (bf x) (0 : 𝔼 n) = bf x := expMap_zero (bf x)
        rw [h0, h00] at h1
        exact (hu x hx).2.2.1.2 (show bf x ∈ N from h1 ▸ hy)
      · rw [one_smul, (hν x).1]; exact hy
    have hrel : relCone (n := n) C (bf x) = {v | v ∈ relTangent (n := n) C (bf x) ∧
        0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (bf x)) _ v (ef x)} :=
      relCone_eq_of_closest hne htc hcpt hx (hu x hx).1 (hu x hx).2.1 (hu x hx).2.2.1
        (hu x hx).2.2.2
    rw [hrel] at hcone
    have h2 : 0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (bf x)) _ (ν x) (ef x) := hcone.2
    have h3 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (bf x)) _ (ν x) ((r x • ef x : 𝔼 n)) =
        r x * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (bf x)) _ (ν x) (ef x) :=
      @real_inner_smul_right (TangentSpace 𝓘(ℝ, 𝔼 n) (bf x)) _ _ (ν x) (ef x) (r x)
    rw [h3]
    exact (mul_pos hr h2).le
  have hlim := inner_limit_nonneg 𝒰 hb_tend hνt hZ hpos
  rw [hdeq] at hlim
  have h1 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (t₀ • v : 𝔼 n) w =
      t₀ * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v w :=
    @real_inner_smul_left (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ v w t₀
  rw [h1] at hlim
  have h2 : 0 ≤ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v w :=
    (mul_nonneg_iff_of_pos_left ht₀pos).1 hlim
  exact (@real_inner_comm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ v w).symm ▸ h2

/-- **Lemma 13.7 (9).** For `p ∈ bd C` there is a unit vector `e ∈ E_p` with `⟨e, v⟩ > 0` for every
`v ∈ D_p`. -/
theorem exists_inward_unit (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relBd (n := n) C) :
    ∃ e ∈ relTangent (n := n) C p, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e = 1 ∧
      ∀ v ∈ relCone (n := n) C p, 0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e v := by
  obtain ⟨w, hwE, hw0, hweak⟩ := exists_weak_inward hne htc hcpt hp
  set nw : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w with hnw
  have hnwpos : 0 < nw := lt_of_le_of_ne (tnorm_nonneg p w) (Ne.symm ((tnorm_eq_zero p).not.mpr hw0))
  set e : 𝔼 n := nw⁻¹ • w with hedef
  have heE : e ∈ relTangent (n := n) C p := Submodule.smul_mem _ _ hwE
  have he1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e = 1 := by
    rw [hedef, tnorm_smul, abs_of_pos (inv_pos.mpr hnwpos), ← hnw, inv_mul_cancel₀ hnwpos.ne']
  have hee : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e e = 1 := by
    have := @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ e
    rw [he1, one_pow] at this
    exact this
  have hweak' : ∀ v ∈ relCone (n := n) C p, 0 ≤ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e v := by
    intro v hv
    have h1 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e v =
        nw⁻¹ * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w v :=
      @real_inner_smul_left (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ w v nw⁻¹
    rw [h1]
    exact mul_nonneg (inv_nonneg.2 hnwpos.le) (hweak v hv)
  refine ⟨e, heE, he1, fun v hv ↦ ?_⟩
  by_contra hneg
  push Not at hneg
  have hv0 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e v = 0 := le_antisymm hneg (hweak' v hv)
  have hopenE : IsOpen {v : relTangent (n := n) C p | (v : 𝔼 n) ∈ relCone (n := n) C p} :=
    isOpen_relCone_preimage hne htc hcpt hp
  set vE : relTangent (n := n) C p := ⟨v, Submodule.subset_span hv⟩ with hvE
  set eE : relTangent (n := n) C p := ⟨e, heE⟩ with heEdef
  have hpath : Continuous fun η : ℝ ↦ vE - η • eE :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), (vE - η • eE) ∈
      {v : relTangent (n := n) C p | (v : 𝔼 n) ∈ relCone (n := n) C p} :=
    hpath.continuousAt.eventually_mem (hopenE.mem_nhds (by simpa using hv))
  obtain ⟨η, hη, hηpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hv₂ : ((vE - η • eE : relTangent (n := n) C p) : 𝔼 n) ∈ relCone (n := n) C p := hη
  have h3 := hweak' _ hv₂
  have h4 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e ((vE - η • eE : relTangent (n := n) C p) : 𝔼 n) =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e v - η * 1 := by
    have e1 : ((vE - η • eE : relTangent (n := n) C p) : 𝔼 n) = v - (η • e : 𝔼 n) := rfl
    rw [e1]
    exact (@inner_sub_right ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ _ e v (η • e : 𝔼 n)).trans
      (congrArg (fun t ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e v - t)
        ((@real_inner_smul_right (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ e e η).trans
          (congrArg (fun t ↦ η * t) hee)))
  rw [h4, hv0] at h3
  have : (0 : ℝ) < η := hηpos
  linarith

/-- **Item 9 in the form of `distBd_concave_core`'s hypothesis `hinward`.** -/
theorem exists_inward_vector (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relBd (n := n) C) :
    ∃ e : 𝔼 n, ∀ w : 𝔼 n, w ≠ 0 →
      (∃ t : ℝ, 0 < t ∧ expMap (E := 𝔼 n) p (t • w : 𝔼 n) ∈ relInt (n := n) C) →
        0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ e w := by
  obtain ⟨e, -, -, he⟩ := exists_inward_unit hne htc hcpt hp
  exact ⟨e, fun w hw0 hw ↦ he w ⟨hw0, hw⟩⟩

end RicciGeometry
