module

public import RicciGeometry.Soul.NormalBundle
public import RicciGeometry.Soul.TangentBundleOps
public import IntermediateCurvature.Geometry.HopfRinowRiemannianComplete
public import IntermediateCurvature.Geometry.ConjugateSymm
public import IntermediateCurvature.Metric.LengthSpace

/-!
# Local inward fields with margin

Lecture notes p. 79 (step 1).

Let `S` be closed in a complete connected Riemannian manifold, `w` inward at `p`
(`IsInwardAt S p w`). Then `exists_local_inward_field` produces a field `N` that is smooth on an
open neighbourhood `W` of `p`, with `N p = w`, and a uniform margin `c₀ > 0`:
`⟪N x, u⟫ ≥ c₀` for every `x ∈ W` and every unit `u ∈ T_xM` with `geodesic x u d(x, S) ∈ S`.

The proof is the printed contradiction argument, run with compactness: the set of unit vectors
over a compact set whose geodesic of length `d(x, S)` ends in `S` is compact
(`isCompact_geodesicEndpointSet`, continuity of `exp` in the initial vector and of `d_S`).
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- `v ↦ exp (v.proj, v.2)` is continuous on `TM` (completeness). -/
theorem continuous_expMap_tangent :
    Continuous (fun q : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ expMap (E := 𝔼 n) q.1 q.2) := by
  have h := (contMDiffOn_expMap (E := 𝔼 n) (M := M)).continuousOn
  have hu : expDomain (𝔼 n) M = univ :=
    eq_univ_of_forall fun q ↦ mem_expDomain_of_completeSpace (E := 𝔼 n) q.1 q.2
  rw [hu] at h
  exact continuousOn_univ.mp h

section Conn

variable [ConnectedSpace M]

/-- `x ↦ d(x, S)` (as a real number) is continuous on a connected `M`. -/
theorem continuous_infEDist_toReal (S : Set M) :
    Continuous (fun x : M ↦ (Metric.infEDist x S).toReal) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp only [Metric.infEDist_empty, ENNReal.toReal_top]
    exact continuous_const
  · refine ENNReal.continuousOn_toReal.comp_continuous Metric.continuous_infEDist fun x ↦ ?_
    exact ((Metric.infEDist_le_edist_of_mem hy).trans_lt
      (lt_top_iff_ne_top.2 (edist_ne_top_of_connectedSpace x y))).ne

/-- The endpoint set over a compact set is closed. -/
theorem isClosed_geodesicEndpointSet {S : Set M} (hS : IsClosed S) {K : Set M}
    (hK : IsCompact K) :
    IsClosed {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ K ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 = 1 ∧
      geodesic (E := 𝔼 n) v.proj v.2 (Metric.infEDist v.proj S).toReal ∈ S} := by
  have hd : Continuous (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦
      (Metric.infEDist v.proj S).toReal) :=
    (continuous_infEDist_toReal S).comp (FiberBundle.continuous_proj (𝔼 n) _)
  have hsm : Continuous (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦
      tangentSMul (Metric.infEDist v.proj S).toReal v) :=
    (contMDiff_tangentSMul (n := n) (M := M)).continuous.comp (hd.prodMk continuous_id)
  have hG : Continuous (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦
      geodesic (E := 𝔼 n) v.proj v.2 (Metric.infEDist v.proj S).toReal) := by
    refine ((continuous_expMap_tangent (n := n) (M := M)).comp hsm).congr fun v ↦ ?_
    exact expMap_smul_eq (E := 𝔼 n) v.proj v.2 _
  have h1 : IsClosed {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ K} :=
    hK.isClosed.preimage (FiberBundle.continuous_proj (𝔼 n) _)
  have h2 : IsClosed {v : TangentBundle 𝓘(ℝ, 𝔼 n) M |
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 = 1} :=
    isClosed_eq continuous_norm_tangent continuous_const
  have h3 : IsClosed {v : TangentBundle 𝓘(ℝ, 𝔼 n) M |
      geodesic (E := 𝔼 n) v.proj v.2 (Metric.infEDist v.proj S).toReal ∈ S} :=
    hS.preimage hG
  exact h1.inter (h2.inter h3)

/-- **Compactness of the endpoint set.** For closed `S` and compact `K`, the unit vectors over `K`
whose geodesic of length `d(x, S)` ends in `S` form a compact set. -/
theorem isCompact_geodesicEndpointSet {S : Set M} (hS : IsClosed S) {K : Set M}
    (hK : IsCompact K) :
    IsCompact {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ K ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 = 1 ∧
      geodesic (E := 𝔼 n) v.proj v.2 (Metric.infEDist v.proj S).toReal ∈ S} := by
  refine (isCompact_tangent_norm_le (n := n) hK 1).of_isClosed_subset
    (isClosed_geodesicEndpointSet hS hK) ?_
  rintro v ⟨h1, h2, -⟩
  exact ⟨h1, h2.le⟩

/-- **Uniform margin from pointwise positivity.** If `F` is continuous over an open `U ∋ p` and
positive on the endpoint vectors at `p`, then it is bounded below by some `c > 0` on the endpoint
vectors over a neighbourhood `W ⊆ U` of `p`. -/
theorem exists_margin {S : Set M} (hS : IsClosed S) {F : TangentBundle 𝓘(ℝ, 𝔼 n) M → ℝ}
    {U : Set M} (hU : IsOpen U) {p : M} (hpU : p ∈ U)
    (hF : ContinuousOn F {v | v.proj ∈ U})
    (hp : ∀ u : TangentSpace 𝓘(ℝ, 𝔼 n) p, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u = 1 →
      geodesic p u (Metric.infEDist p S).toReal ∈ S →
        0 < F (⟨p, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ W, ∀ u : TangentSpace 𝓘(ℝ, 𝔼 n) x, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1 →
        geodesic x u (Metric.infEDist x S).toReal ∈ S →
          c ≤ F (⟨x, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  obtain ⟨K₁, hK₁c, hpK₁, hK₁U⟩ := exists_compact_subset hU hpU
  set B : Set M → Set (TangentBundle 𝓘(ℝ, 𝔼 n) M) := fun K ↦ {v | v.proj ∈ K ∧
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 = 1 ∧
      geodesic (E := 𝔼 n) v.proj v.2 (Metric.infEDist v.proj S).toReal ∈ S} with hB
  have hB₁ : IsCompact (B K₁) := isCompact_geodesicEndpointSet hS hK₁c
  have hFB₁ : ContinuousOn F (B K₁) := hF.mono fun v hv ↦ hK₁U hv.1
  -- the bad vectors over `K₁`
  have hCclosed : IsClosed (B K₁ ∩ F ⁻¹' Iic 0) :=
    hFB₁.preimage_isClosed_of_isClosed (isClosed_geodesicEndpointSet hS hK₁c) isClosed_Iic
  have hC : IsCompact (B K₁ ∩ F ⁻¹' Iic 0) :=
    hB₁.of_isClosed_subset hCclosed inter_subset_left
  have hπC : IsClosed ((fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.proj) '' (B K₁ ∩ F ⁻¹' Iic 0)) :=
    (hC.image (FiberBundle.continuous_proj (𝔼 n) _)).isClosed
  have hpπC : p ∉ (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.proj) '' (B K₁ ∩ F ⁻¹' Iic 0) := by
    rintro ⟨v, ⟨⟨-, hv2, hv3⟩, hvF⟩, hvp⟩
    obtain ⟨x, u⟩ := v
    change x = p at hvp
    subst hvp
    exact absurd (hp u hv2 hv3) (not_lt.2 hvF)
  have hW₁ : IsOpen (interior K₁ \
      (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.proj) '' (B K₁ ∩ F ⁻¹' Iic 0)) :=
    isOpen_interior.sdiff hπC
  obtain ⟨K₂, hK₂c, hpK₂, hK₂W⟩ := exists_compact_subset hW₁ ⟨hpK₁, hpπC⟩
  have hB₂ : IsCompact (B K₂) := isCompact_geodesicEndpointSet hS hK₂c
  have hK₂K₁ : K₂ ⊆ interior K₁ := fun x hx ↦ (hK₂W hx).1
  have hK₂U : K₂ ⊆ U := fun x hx ↦ hK₁U (interior_subset (hK₂K₁ hx))
  have hFB₂ : ContinuousOn F (B K₂) := hF.mono fun v hv ↦ hK₂U hv.1
  refine ⟨interior K₂, isOpen_interior, hpK₂, (interior_subset.trans hK₂U), ?_⟩
  by_cases hne : (B K₂).Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := hB₂.exists_isMinOn hne hFB₂
    have hpos : 0 < F v₀ := by
      by_contra hneg
      have hneg' : F v₀ ≤ 0 := not_lt.1 hneg
      have hv₀C : v₀ ∈ B K₁ ∩ F ⁻¹' Iic 0 :=
        ⟨⟨interior_subset (hK₂K₁ hv₀.1), hv₀.2⟩, hneg'⟩
      exact (hK₂W hv₀.1).2 ⟨v₀, hv₀C, rfl⟩
    refine ⟨F v₀, hpos, fun x hx u hu hg ↦ ?_⟩
    exact hmin (show (⟨x, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ B K₂ from
      ⟨interior_subset hx, hu, hg⟩)
  · refine ⟨1, one_pos, fun x hx u hu hg ↦ ?_⟩
    exact absurd ⟨⟨x, u⟩, interior_subset hx, hu, hg⟩ hne

/-- **Local inward fields with margin** (G-1). Let `S` be closed and `w ∈ T_pM` inward at `p`.
There are a field `N`, smooth on an open neighbourhood `W` of `p`, with `N p = w`, `‖N‖ < ‖w‖ + 1`
on `W`, and a margin `c₀ > 0` with `⟪N x, u⟫ ≥ c₀` for all `x ∈ W` and unit `u ∈ T_xM` such that
`geodesic x u d(x, S) ∈ S`. -/
theorem exists_local_inward_field {S : Set M} (hS : IsClosed S) {p : M}
    {w : TangentSpace 𝓘(ℝ, 𝔼 n) p} (hw : IsInwardAt (n := n) S p w) :
    ∃ (N : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (W : Set M) (c₀ : ℝ),
      0 < c₀ ∧ IsOpen W ∧ p ∈ W ∧ N p = w ∧
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
        (fun x ↦ (⟨x, N x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) W ∧
      (∀ x ∈ W, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (N x) <
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w + 1) ∧
      ∀ x ∈ W, ∀ u : TangentSpace 𝓘(ℝ, 𝔼 n) x,
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ u = 1 →
          geodesic x u (Metric.infEDist x S).toReal ∈ S →
            c₀ ≤ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (N x) u := by
  set e := trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) p with he
  have hpU : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  set f : 𝔼 n := (e (⟨p, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).2 with hf
  set N : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := fun x ↦ e.symm x f with hN
  have hNp : N p = w := Pretrivialization.symm_apply_apply_mk e.toPretrivialization hpU w
  have hNsm : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, N x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) e.baseSet := by
    rw [Bundle.Trivialization.contMDiffOn_section_baseSet_iff e]
    refine (contMDiffOn_const (c := f)).congr fun x hx ↦ ?_
    have := Pretrivialization.apply_mk_symm e.toPretrivialization hx f
    have h2 := congrArg Prod.snd this
    exact h2
  -- the pairing with `N` is continuous over the base set
  set F : TangentBundle 𝓘(ℝ, 𝔼 n) M → ℝ :=
    fun v ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ (N v.proj) v.2 with hF
  have hFsm : ContMDiffOn 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, ℝ) ∞ F
      {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ e.baseSet} := by
    have hNproj : ContMDiffOn 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n).tangent ∞
        (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ (⟨v.proj, N v.proj⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M))
        {v : TangentBundle 𝓘(ℝ, 𝔼 n) M | v.proj ∈ e.baseSet} :=
      ContMDiffOn.comp hNsm (contMDiff_proj (TangentSpace 𝓘(ℝ, 𝔼 n) : M → Type _)).contMDiffOn
        fun v hv ↦ hv
    have hid : ContMDiff 𝓘(ℝ, 𝔼 n).tangent (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)) ∞
        (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ (⟨v.proj, v.2⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :=
      contMDiff_id
    exact ContMDiffOn.inner_bundle (IM := 𝓘(ℝ, 𝔼 n).tangent)
      (b := fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.proj)
      (v := fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ N v.proj)
      (w := fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ v.2) hNproj hid.contMDiffOn
  have hp : ∀ u : TangentSpace 𝓘(ℝ, 𝔼 n) p, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u = 1 →
      geodesic p u (Metric.infEDist p S).toReal ∈ S →
        0 < F (⟨p, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) := fun u hu hg ↦ by
    show 0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (N p) u
    rw [hNp]; exact hw u hu hg
  obtain ⟨W₀, hW₀o, hpW₀, hW₀U, c, hc, hmargin⟩ :=
    exists_margin hS e.open_baseSet hpU hFsm.continuousOn hp
  -- the norm bound
  have hnormc : ContinuousOn (fun x : M ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (N x)) e.baseSet :=
    (continuous_norm_tangent (n := n) (M := M)).comp_continuousOn hNsm.continuousOn
  have hWo : IsOpen (e.baseSet ∩ (fun x : M ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (N x)) ⁻¹'
      Iio (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w + 1)) :=
    hnormc.isOpen_inter_preimage e.open_baseSet isOpen_Iio
  refine ⟨N, W₀ ∩ (e.baseSet ∩ (fun x : M ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (N x)) ⁻¹'
      Iio (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w + 1)), c, hc, hW₀o.inter hWo,
    ⟨hpW₀, hpU, ?_⟩, hNp, hNsm.mono (fun x hx ↦ hW₀U hx.1), fun x hx ↦ hx.2.2,
    fun x hx u hu hg ↦ hmargin x hx.1 u hu hg⟩
  show @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (N p) < _
  rw [hNp]; linarith

end Conn

end RicciGeometry
