module

public import RicciGeometry.Soul.DistFirstVariation
public import RicciGeometry.Soul.InwardLocal
public import RicciGeometry.Soul.BoundedFlow

/-!
# Decrease of `d_S` along the flow of an inward field

Lecture notes p. 79, step (4) of the sketch.

Setting: `S` compact nonempty in a complete connected Riemannian manifold, `X` a smooth field that
is inward at every point off `S` and vanishes on `S`, and `Φ` a flow of `X` (`IsFlow X Φ`, e.g.
from `exists_isFlow_of_norm_le_one`). Write `d x = (infEDist x S).toReal`. Then:

* `dist_flow_antitone` -- `t ↦ d (Φ t p)` is antitone on `ℝ` (the printed inequality (4));
* `exists_dist_flow_rate` -- on a compact `K` disjoint from `S` there is a uniform rate `c > 0`:
  while the orbit stays in `K`, `d (Φ b p) ≤ d (Φ a p) - c (b - a)`;
* `exists_time_mem_tube` -- every orbit enters `{d_S < δ}` in finite forward time;
* `infEDist_flow_lt_of_le` -- and it stays there.

The first variation is `dist_upperDini`, combined with Mathlib's
`image_le_of_liminf_slope_right_le_deriv_boundary`.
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

variable {S : Set M}

/-- **Existence of a unit endpoint vector**: for compact nonempty `S` and `x ∉ S`, some unit `u`
has `geodesic x u d(x, S) ∈ S` (a minimizing geodesic to a nearest point). -/
theorem exists_endpoint_unit (hS : IsCompact S) (hne : S.Nonempty) {x : M} (hx : x ∉ S) :
    ∃ u : TangentSpace 𝓘(ℝ, 𝔼 n) x, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1 ∧
      geodesic (E := 𝔼 n) x u (Metric.infEDist x S).toReal ∈ S := by
  obtain ⟨b, hbS, hbx⟩ := hS.exists_infEDist_eq_edist hne x
  obtain ⟨v, hv1, hv2, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) x b
  have h00 : expMap (E := 𝔼 n) x (0 : 𝔼 n) = x := expMap_zero x
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [h00] at hv1
    exact hx (hv1 ▸ hbS)
  set ℓ : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v with hℓ
  have hℓ0 : 0 < ℓ := lt_of_le_of_ne (tnorm_nonneg x v) (Ne.symm ((tnorm_eq_zero x).not.mpr hv0))
  set u : 𝔼 n := ℓ⁻¹ • v with hudef
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1 := by
    rw [hudef, tnorm_smul, abs_of_pos (inv_pos.mpr hℓ0), ← hℓ, inv_mul_cancel₀ hℓ0.ne']
  have hℓu : (ℓ • u : 𝔼 n) = v := by rw [hudef, smul_smul, mul_inv_cancel₀ hℓ0.ne', one_smul]
  have hgeo : geodesic x (u : TangentSpace 𝓘(ℝ, 𝔼 n) x) ℓ = b :=
    (expMap_smul_eq (E := 𝔼 n) x u ℓ).symm.trans ((congrArg (expMap (E := 𝔼 n) x) hℓu).trans hv1)
  have hd : (Metric.infEDist x S).toReal = ℓ := by
    rw [hbx, hv2, ENNReal.toReal_ofReal hℓ0.le]
  refine ⟨u, hu, ?_⟩
  rw [hd, hgeo]; exact hbS

include n in
/-- Sublevel sets of `d_S` are compact for compact `S`. -/
theorem isCompact_dist_le (hS : IsCompact S) (hne : S.Nonempty) (r : ℝ) :
    IsCompact {x : M | (Metric.infEDist x S).toReal ≤ r} := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨s₁, hs₁, hmax⟩ := hS.exists_isMaxOn ⟨s₀, hs₀⟩
    (f := fun s : M ↦ edist s₀ s) (continuous_const.edist continuous_id).continuousOn
  have hfin : ∀ a b : M, edist a b ≠ ⊤ := edist_ne_top_of_connectedSpace
  have hcl : IsClosed {x : M | (Metric.infEDist x S).toReal ≤ r} :=
    isClosed_le (continuous_infEDist_toReal S) continuous_const
  refine (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) (M := M) s₀
    (r := edist s₀ s₁ + ENNReal.ofReal r) (ENNReal.add_ne_top.2 ⟨hfin _ _, ENNReal.ofReal_ne_top⟩)
    ).of_isClosed_subset hcl fun x hx ↦ ?_
  obtain ⟨s, hsS, hs⟩ := hS.exists_infEDist_eq_edist ⟨s₀, hs₀⟩ x
  have h1 : edist x s ≤ ENNReal.ofReal r := by
    rw [← hs]
    have hne' : Metric.infEDist x S ≠ ⊤ :=
      (lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem hs₀) (lt_top_iff_ne_top.2 (hfin x s₀))).ne
    rw [← ENNReal.ofReal_toReal hne']
    exact ENNReal.ofReal_le_ofReal hx
  rw [mem_closedEBall]
  calc edist x s₀ = edist s₀ x := edist_comm _ _
    _ ≤ edist s₀ s + edist s x := edist_triangle _ _ _
    _ ≤ edist s₀ s₁ + ENNReal.ofReal r := by
        rw [edist_comm s x]
        exact add_le_add (hmax hsS) h1

section Flow

variable {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {Φ : ℝ → M → M}

/-- Along an orbit the upper Dini derivative of `d_S` at `t` is at most `-⟪X, u⟫`
(any unit endpoint vector `u`). -/
theorem flow_dist_upperDini (hΦ : IsFlow X Φ) (p : M) (t : ℝ) (hx : Φ t p ∉ S)
    (u : TangentSpace 𝓘(ℝ, 𝔼 n) (Φ t p))
    (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (Φ t p)) _ u = 1)
    (hg : geodesic (E := 𝔼 n) (Φ t p) u (Metric.infEDist (Φ t p) S).toReal ∈ S) :
    ∀ ε > 0, ∀ᶠ z in 𝓝[>] t,
      slope (fun s ↦ (Metric.infEDist (Φ s p) S).toReal) t z ≤
        -(@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (Φ t p)) _ (X (Φ t p)) u) + ε := by
  intro ε hε
  have key : ∀ (z : M) (hz : Φ 0 (Φ t p) = z) (hz' : z ∉ S) (u : TangentSpace 𝓘(ℝ, 𝔼 n) z),
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ u = 1 →
      geodesic (E := 𝔼 n) z u (Metric.infEDist z S).toReal ∈ S →
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ((Metric.infEDist (Φ s (Φ t p)) S).toReal - (Metric.infEDist z S).toReal) / s ≤
          -(@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (X z) u) + ε := by
    intro z hz
    subst hz
    intro hz' u hu hg
    exact dist_upperDini (S := S) (γ := fun s ↦ Φ s (Φ t p)) hz' (hΦ.hasMFDerivAt 0 (Φ t p)) hu hg ε hε
  have h0 := key (Φ t p) (hΦ.zero _) hx u hu hg
  have hT : Tendsto (fun z : ℝ ↦ z - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℝ ↦ z - t) (𝓝 t) (𝓝 (t - t)) :=
        (continuous_id.sub continuous_const).tendsto t
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using sub_pos.2 hz
  filter_upwards [hT.eventually h0] with z hz
  rw [slope_def_field]
  have hΦz : Φ z p = Φ (z - t) (Φ t p) := by
    rw [← hΦ.add]; congr 1; ring
  rw [hΦz]
  exact hz

/-- A point of `S` is fixed by the flow when `X = 0` on `S`. -/
theorem flow_fixed_of_mem (hΦ : IsFlow X Φ)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hX0 : ∀ x ∈ S, X x = 0) {x : M} (hx : x ∈ S) (t : ℝ) : Φ t x = x := by
  have hX1 : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :=
    hX.of_le (by exact_mod_cast le_top)
  have hc : IsMIntegralCurve (fun _ : ℝ ↦ x) X := by
    intro s
    have h := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, 𝔼 n)) x s
    have e : (1 : ℝ →L[ℝ] ℝ).smulRight (X x) = 0 := by
      rw [hX0 x hx]; ext; simp
    rw [e]; exact h
  have := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (I := 𝓘(ℝ, 𝔼 n)) (t₀ := (0 : ℝ))
    (γ := fun t ↦ Φ t x) (γ' := fun _ ↦ x) hX1 (hΦ.curve x) hc (hΦ.zero x)
  exact congrFun this t

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem soul_infEDist_ne_top_of_nonempty (hne : S.Nonempty) (x : M) : Metric.infEDist x S ≠ ⊤ := by
  obtain ⟨y, hy⟩ := hne
  exact (lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem hy)
    (lt_top_iff_ne_top.2 (edist_ne_top_of_connectedSpace x y))).ne

/-- **Uniform margin on a compact set off `S`**: an inward field has `⟪X x, u⟫ ≥ c > 0` for all
`x` in a compact `K` disjoint from `S` and all unit endpoint vectors `u` at `x`. -/
theorem exists_margin_of_isCompact (hSc : IsCompact S)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hin : ∀ x, x ∉ S → IsInwardAt (n := n) S x (X x)) {K : Set M} (hK : IsCompact K)
    (hKS : Disjoint K S) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ u : TangentSpace 𝓘(ℝ, 𝔼 n) x,
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1 →
        geodesic (E := 𝔼 n) x u (Metric.infEDist x S).toReal ∈ S →
          c ≤ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (X x) u := by
  set F : TangentBundle 𝓘(ℝ, 𝔼 n) M → ℝ :=
    fun v ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ (X v.proj) v.2 with hF
  have hFsm : ContMDiff 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, ℝ) ∞ F := by
    have hNproj : ContMDiff 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n).tangent ∞
        (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ (⟨v.proj, X v.proj⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :=
      hX.comp (contMDiff_proj (TangentSpace 𝓘(ℝ, 𝔼 n) : M → Type _))
    have hid : ContMDiff 𝓘(ℝ, 𝔼 n).tangent (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)) ∞
        (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ (⟨v.proj, v.2⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :=
      contMDiff_id
    exact ContMDiff.inner_bundle (IM := 𝓘(ℝ, 𝔼 n).tangent)
      (b := fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.proj)
      (v := fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ X v.proj)
      (w := fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.2) hNproj hid
  have hB : IsCompact {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ K ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 = 1 ∧
      geodesic (E := 𝔼 n) v.proj v.2 (Metric.infEDist v.proj S).toReal ∈ S} :=
    isCompact_geodesicEndpointSet hSc.isClosed hK
  by_cases hne : {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ K ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 = 1 ∧
      geodesic (E := 𝔼 n) v.proj v.2 (Metric.infEDist v.proj S).toReal ∈ S}.Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := hB.exists_isMinOn hne hFsm.continuous.continuousOn
    have hpos : 0 < F v₀ :=
      hin v₀.proj (fun h ↦ Set.disjoint_left.1 hKS hv₀.1 h) v₀.2 hv₀.2.1 hv₀.2.2
    refine ⟨F v₀, hpos, fun x hx u hu hg ↦ ?_⟩
    exact hmin (show (⟨x, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ _ from ⟨hx, hu, hg⟩)
  · refine ⟨1, one_pos, fun x hx u hu hg ↦ ?_⟩
    exact absurd ⟨⟨x, u⟩, hx, hu, hg⟩ hne

variable (hSc : IsCompact S) (hne : S.Nonempty)
  (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
    (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
  (hin : ∀ x, x ∉ S → IsInwardAt (n := n) S x (X x)) (hX0 : ∀ x ∈ S, X x = 0)
  (hΦ : IsFlow X Φ)

include hΦ in
theorem continuous_dist_flow (p : M) :
    Continuous fun t : ℝ ↦ (Metric.infEDist (Φ t p) S).toReal :=
  (continuous_infEDist_toReal S).comp (hΦ.continuous.comp (continuous_id.prodMk continuous_const))

include hSc hne hX hin hX0 hΦ in
/-- **Printed (4): `d_S` decreases along the flow.** `t ↦ d(Φ_t p, S)` is antitone on `ℝ`. -/
theorem dist_flow_antitone (p : M) :
    Antitone fun t : ℝ ↦ (Metric.infEDist (Φ t p) S).toReal := by
  intro a b hab
  have hbound : ∀ x ∈ Ico a b, ∀ r : ℝ, (fun _ : ℝ ↦ (0 : ℝ)) x < r →
      ∃ᶠ z in 𝓝[>] x, slope (fun t : ℝ ↦ (Metric.infEDist (Φ t p) S).toReal) x z < r := by
    intro x _ r hr
    have hr' : 0 < r := hr
    by_cases hxS : Φ x p ∈ S
    · refine (eventually_nhdsWithin_of_forall fun z _ ↦ ?_).frequently
      have hfix : Φ z p = Φ x p := by
        have : Φ z p = Φ (z - x) (Φ x p) := by rw [← hΦ.add]; congr 1; ring
        rw [this]; exact flow_fixed_of_mem hΦ hX hX0 hxS _
      show slope _ x z < r
      rw [slope_def_field, hfix, sub_self, zero_div]; exact hr'
    · obtain ⟨u, hu, hg⟩ := exists_endpoint_unit (n := n) hSc hne hxS
      have hpos := hin _ hxS u hu hg
      have h := flow_dist_upperDini hΦ p x hxS u hu hg (r / 2) (by linarith)
      exact (h.mono fun z hz ↦ lt_of_le_of_lt hz (by linarith)).frequently
  have := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun t : ℝ ↦ (Metric.infEDist (Φ t p) S).toReal) (a := a) (b := b)
    (continuous_dist_flow hΦ p).continuousOn (B := fun _ ↦ (Metric.infEDist (Φ a p) S).toReal)
    (B' := fun _ ↦ 0) le_rfl continuousOn_const (fun x _ ↦ hasDerivWithinAt_const x _ _) hbound
    (x := b) ⟨hab, le_rfl⟩
  exact this

include hSc hne hX hin hΦ in
/-- **Uniform rate** on a compact set `K` off `S`: while the orbit stays in `K`,
`d(Φ_b p) ≤ d(Φ_a p) - c (b - a)`, with `c > 0` depending only on `K`. -/
theorem exists_dist_flow_rate {K : Set M} (hK : IsCompact K) (hKS : Disjoint K S) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : M) (a b : ℝ), a ≤ b → (∀ t ∈ Icc a b, Φ t p ∈ K) →
      (Metric.infEDist (Φ b p) S).toReal ≤
        (Metric.infEDist (Φ a p) S).toReal - c * (b - a) := by
  obtain ⟨c, hc, hmargin⟩ := exists_margin_of_isCompact hSc hX hin hK hKS
  refine ⟨c, hc, fun p a b hab hK' ↦ ?_⟩
  have hbound : ∀ x ∈ Ico a b, ∀ r : ℝ, (fun _ : ℝ ↦ -c) x < r →
      ∃ᶠ z in 𝓝[>] x, slope (fun t : ℝ ↦ (Metric.infEDist (Φ t p) S).toReal) x z < r := by
    intro x hx r hr
    have hr' : -c < r := hr
    have hxK : Φ x p ∈ K := hK' x ⟨hx.1, hx.2.le⟩
    have hxS : Φ x p ∉ S := fun h ↦ Set.disjoint_left.1 hKS hxK h
    obtain ⟨u, hu, hg⟩ := exists_endpoint_unit (n := n) hSc hne hxS
    have hm := hmargin _ hxK u hu hg
    have h := flow_dist_upperDini hΦ p x hxS u hu hg ((r + c) / 2) (by linarith)
    exact (h.mono fun z hz ↦ lt_of_le_of_lt hz (by linarith)).frequently
  have hB' : ∀ x ∈ Ico a b, HasDerivWithinAt
      (fun t : ℝ ↦ (Metric.infEDist (Φ a p) S).toReal - c * (t - a)) (-c) (Ici x) x := by
    intro x _
    have h : HasDerivAt (fun t : ℝ ↦ (Metric.infEDist (Φ a p) S).toReal - c * (t - a)) (-c) x := by
      have := (((hasDerivAt_id x).sub_const a).const_mul c).const_sub
        (Metric.infEDist (Φ a p) S).toReal
      simpa using this
    exact h.hasDerivWithinAt
  have hBc : ContinuousOn (fun t : ℝ ↦ (Metric.infEDist (Φ a p) S).toReal - c * (t - a))
      (Icc a b) := by fun_prop
  have := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun t : ℝ ↦ (Metric.infEDist (Φ t p) S).toReal) (a := a) (b := b)
    (continuous_dist_flow hΦ p).continuousOn
    (B := fun t : ℝ ↦ (Metric.infEDist (Φ a p) S).toReal - c * (t - a)) (B' := fun _ ↦ -c)
    (by simp) hBc hB' hbound (x := b) ⟨hab, le_rfl⟩
  exact this

include hSc hne hX hin hX0 hΦ in
/-- **Entry into the tube** (`exists_time_mem_tube`): every orbit enters `{d_S < δ}` in finite
forward time. -/
theorem exists_time_mem_tube {δ : ℝ} (hδ : 0 < δ) (p : M) :
    ∃ T : ℝ, 0 ≤ T ∧ Metric.infEDist (Φ T p) S < ENNReal.ofReal δ := by
  by_contra hcon
  have hge : ∀ T : ℝ, 0 ≤ T → δ ≤ (Metric.infEDist (Φ T p) S).toReal := fun T hT ↦ by
    by_contra hlt
    exact hcon ⟨T, hT, (ENNReal.lt_ofReal_iff_toReal_lt
      (soul_infEDist_ne_top_of_nonempty hne _)).2 (not_le.1 hlt)⟩
  set r : ℝ := (Metric.infEDist p S).toReal with hr
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hKc : IsCompact {x : M | δ ≤ (Metric.infEDist x S).toReal ∧
      (Metric.infEDist x S).toReal ≤ r} :=
    (isCompact_dist_le (n := n) hSc hne r).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_infEDist_toReal S)).inter
        (isClosed_le (continuous_infEDist_toReal S) continuous_const)) fun x hx ↦ hx.2
  have hKS : Disjoint {x : M | δ ≤ (Metric.infEDist x S).toReal ∧
      (Metric.infEDist x S).toReal ≤ r} S := by
    refine Set.disjoint_left.2 fun x hx hxS ↦ ?_
    have := hx.1
    rw [Metric.infEDist_zero_of_mem hxS, ENNReal.toReal_zero] at this
    linarith
  obtain ⟨c, hc, hrate⟩ := exists_dist_flow_rate hSc hne hX hin hΦ hKc hKS
  have hmem : ∀ T : ℝ, 0 ≤ T → Φ T p ∈ {x : M | δ ≤ (Metric.infEDist x S).toReal ∧
      (Metric.infEDist x S).toReal ≤ r} := fun T hT ↦ by
    refine ⟨hge T hT, ?_⟩
    have h0 : (Metric.infEDist (Φ T p) S).toReal ≤ (Metric.infEDist (Φ 0 p) S).toReal :=
      dist_flow_antitone hSc hne hX hin hX0 hΦ p hT
    rwa [hΦ.zero] at h0
  have hT0 : 0 ≤ r / c := div_nonneg hr0 hc.le
  have h1 := hrate p 0 (r / c) hT0 fun t ht ↦ hmem t ht.1
  rw [hΦ.zero, ← hr, sub_zero, mul_div_cancel₀ _ hc.ne', sub_self] at h1
  have h2 := hge (r / c) hT0
  linarith

include hSc hne hX hin hX0 hΦ in
/-- Once inside the tube `{d_S < δ}`, the orbit stays there. -/
theorem infEDist_flow_lt_of_le {δ : ℝ} {p : M} {T t : ℝ} (hTt : T ≤ t)
    (h : Metric.infEDist (Φ T p) S < ENNReal.ofReal δ) :
    Metric.infEDist (Φ t p) S < ENNReal.ofReal δ := by
  rw [ENNReal.lt_ofReal_iff_toReal_lt (soul_infEDist_ne_top_of_nonempty hne _)] at h ⊢
  exact lt_of_le_of_lt (dist_flow_antitone hSc hne hX hin hX0 hΦ p hTt) h

end Flow

end RicciGeometry
