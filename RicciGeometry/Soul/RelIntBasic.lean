module

public import RicciGeometry.Soul.Propagation

/-!
# Lemma 13.7, item 5 and the basic consequences of item 4

Lecture notes, Lemma 13.7 (p. 74), items 3 (total convexity of `N`), 5, and the dichotomy below.

For `C` nonempty, compact, totally convex in a complete connected `M`, with `N = ri C`:

* `relInt_nonempty`, `isClosed_relBd` -- `N ≠ ∅` and `bd C = C \ N` is closed;
* `isTotallyConvex_relInt` -- `N` is totally convex (13.7(3), second half);
* `closure_relInt` -- `N̄ = C` (13.7(5)), via a geodesic from a point of `N` to any `p ∈ C`
  (Hopf-Rinow) and item 4;
* `isConnected_relInt` -- `N` is connected (13.7(5)), by geodesics inside `N`;
* `relCone_eq_of_mem_relInt` -- `D_p = T_pN \ {0}` for `p ∈ N`, stated for the printed set `{v ≠ 0 | ∃ t > 0, exp_p(tv) ∈ N}`;
* `geodesic_relInt_dichotomy` -- a geodesic segment with endpoints in `C` has either its open part
  in `N` or all of it in `bd C`.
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

variable {C : Set M}

/-- `ri C` is nonempty for nonempty `C`. -/
theorem relInt_nonempty (hne : C.Nonempty) : (relInt (n := n) C).Nonempty := by
  obtain ⟨Q, hQC, hQne, hQ⟩ := exists_of_setDim (n := n) hne
  obtain ⟨p, hp⟩ := hQne
  exact ⟨p, subset_relInt_of_isEmbeddedSubmanifold hQC hQ hp⟩

/-- `ri C` is relatively open in `C`: there is an open `O` with `C ∩ O = ri C`. -/
theorem exists_isOpen_inter_eq_relInt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) : ∃ O : Set M, IsOpen O ∧ C ∩ O = relInt (n := n) C := by
  choose! U hU hxU hUeq using fun p (hp : p ∈ relInt (n := n) C) ↦
    exists_relInt_inter_eq hne htc hcpt p hp
  refine ⟨⋃ p ∈ relInt (n := n) C, U p, isOpen_biUnion fun p hp ↦ hU p hp, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hzC, hzO⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hzO
    have : z ∈ C ∩ U p := ⟨hzC, hzp⟩
    rw [← hUeq p hp] at this
    exact this.1
  · intro z hz
    exact ⟨relInt_subset C hz, mem_iUnion₂.2 ⟨z, hz, hxU z hz⟩⟩

/-- `bd C = C \ ri C` is closed. -/
theorem isClosed_relBd (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) : IsClosed (relBd (n := n) C) := by
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_inter_eq_relInt hne htc hcpt
  have : relBd (n := n) C = C ∩ Oᶜ := by
    rw [relBd, ← hOeq]
    ext z
    exact ⟨fun h ↦ ⟨h.1, fun hO ↦ h.2 ⟨h.1, hO⟩⟩, fun h ↦ ⟨h.1, fun h2 ↦ h.2 h2.2⟩⟩
  rw [this]
  exact hcpt.isClosed.inter hO.isClosed_compl

/-- **Total convexity of `ri C`** (13.7 (3), second half). -/
theorem isTotallyConvex_relInt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) : IsTotallyConvex (n := n) (relInt (n := n) C) := by
  intro x v hx hdom h1 t ht
  rcases ht.2.eq_or_lt with h | h
  · rw [h]; exact h1
  · exact geodesic_mem_relInt hne htc hcpt hx (relInt_subset C h1) ⟨ht.1, h⟩

/-- Every point of `M` is reached by a geodesic from any other point at time `1`. -/
theorem exists_geodesic_one_eq (x p : M) :
    ∃ v : 𝔼 n, geodesic x v 1 = p := by
  obtain ⟨v, -, hv⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) x p
  refine ⟨v, ?_⟩
  rw [← expMap_smul_eq (E := 𝔼 n) x v 1, one_smul]
  exact hv

/-- **Lemma 13.7 (5), first half.** `closure (ri C) = C`. -/
theorem closure_relInt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) : closure (relInt (n := n) C) = C := by
  refine Subset.antisymm (closure_minimal (relInt_subset C) hcpt.isClosed) fun p hp ↦ ?_
  obtain ⟨x, hx⟩ := relInt_nonempty (n := n) hne
  obtain ⟨v, hv⟩ := exists_geodesic_one_eq (n := n) x p
  have hcc := continuous_geodesic_curve (n := n) x v
  have h1 : geodesic x v 1 ∈ C := hv ▸ hp
  have hmem : ∀ t ∈ Ico (0 : ℝ) 1, geodesic x v t ∈ relInt (n := n) C :=
    fun t ht ↦ geodesic_mem_relInt hne htc hcpt hx h1 ht
  -- `p` is the limit of `geodesic x v t`, `t → 1⁻`
  have hlim : Tendsto (fun t : ℝ ↦ geodesic x v t) (𝓝[<] 1) (𝓝 p) := by
    have := hcc.continuousAt (x := (1 : ℝ)).tendsto
    rw [hv] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hIoo] with t ht using hmem t ⟨ht.1.le, ht.2⟩

/-- **Lemma 13.7 (5), second half.** `ri C` is connected. -/
theorem isConnected_relInt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) : IsConnected (relInt (n := n) C) := by
  obtain ⟨x, hx⟩ := relInt_nonempty (n := n) hne
  refine ⟨⟨x, hx⟩, isPreconnected_of_forall x fun y hy ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_geodesic_one_eq (n := n) x y
  have hstc := isTotallyConvex_relInt hne htc hcpt
  have hsub : (geodesic x v) '' Icc (0 : ℝ) 1 ⊆ relInt (n := n) C := by
    rintro _ ⟨t, ht, rfl⟩
    exact hstc x v hx (mem_geodesicDomain_univ (E := 𝔼 n) x v 1) (hv ▸ hy) t ht
  refine ⟨(geodesic x v) '' Icc (0 : ℝ) 1, hsub, ⟨0, ⟨le_rfl, zero_le_one⟩, geodesic_zero _ _⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, hv⟩, ?_⟩
  exact isPreconnected_Icc.image _ (continuous_geodesic_curve (n := n) x v).continuousOn

/-- **`D_p = T_pN \ {0}` on `N`**: the set on the left is the printed
`D_p = {v ≠ 0 : exp_p(tv) ∈ N for some t > 0}` (`relCone C p`). -/
theorem relCone_eq_of_mem_relInt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relInt (n := n) C) :
    {v : 𝔼 n | v ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧
      expMap (E := 𝔼 n) p (t • v : 𝔼 n) ∈ relInt (n := n) C} =
      submanifoldTangent (n := n) (setDim (n := n) C) (relInt (n := n) C) p \ {0} := by
  ext v
  constructor
  · rintro ⟨hv0, t, ht, hN⟩
    refine ⟨?_, hv0⟩
    have hN' := isEmbeddedSubmanifold_relInt hne htc hcpt
    obtain ⟨U₁, W, φ, hl, hpU₁⟩ := hN' p hp
    have himg : φ '' W = relInt (n := n) C ∩ U₁ := hl.2.2.2.2.1
    obtain ⟨w₀, hw₀W, hw₀p⟩ : p ∈ φ '' W := himg ▸ ⟨hp, hpU₁⟩
    obtain ⟨U, hU, hpU, hUeq⟩ := exists_relInt_inter_eq hne htc hcpt p hp
    have hUN : C ∩ U ⊆ relInt (n := n) C := fun z hz ↦ by
      rw [← hUeq] at hz; exact hz.1
    have hcc := continuous_geodesic_curve (n := n) p v
    have hO : IsOpen (U ∩ U₁) := hU.inter hl.1
    obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff.1
      (hcc.continuousAt.eventually (hO.mem_nhds (show geodesic p v 0 ∈ U ∩ U₁ by
        have h0 : geodesic p v 0 = p := geodesic_zero (E := 𝔼 n) p v
        rw [h0]; exact ⟨hpU, hpU₁⟩)))
    obtain ⟨t', ht'def⟩ : ∃ t' : ℝ, t' = min t (ε / 2) := ⟨_, rfl⟩
    have ht'pos : 0 < t' := ht'def ▸ lt_min ht (half_pos hε)
    have ht't : t' ≤ t := ht'def ▸ min_le_left _ _
    have ht'ε : t' ≤ ε / 2 := ht'def ▸ min_le_right _ _
    have hstc := isTotallyConvex_relInt hne htc hcpt
    have hexp : ∀ s : ℝ, expMap (E := 𝔼 n) p (s • v : 𝔼 n) = geodesic p v s := fun s ↦
      expMap_smul_eq (E := 𝔼 n) p v s
    have hN1 : geodesic p ((t • v : 𝔼 n)) 1 ∈ relInt (n := n) C := by
      rw [← expMap_smul_eq (E := 𝔼 n) p (t • v : 𝔼 n) 1, one_smul, hexp]
      rw [← hexp]; exact hN
    have hseg1 := hstc p (t • v : 𝔼 n) hp (mem_geodesicDomain_univ (E := 𝔼 n) p _ 1) hN1
    have hgs : ∀ s : ℝ, geodesic p (t • v : 𝔼 n) s = geodesic p v (t * s) := fun s ↦
      geodesic_smul (E := 𝔼 n) (mem_geodesicDomain_univ _ _ _)
    have hu : ∀ s ∈ Icc (0 : ℝ) 1,
        expMap (E := 𝔼 n) (φ w₀) (s • (t' • v) : 𝔼 n) ∈ U ∩ U₁ := by
      intro s hs
      rw [hw₀p, smul_smul, hexp]
      refine hεO ?_
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> nlinarith [hs.1, hs.2]
    have huN : expMap (E := 𝔼 n) (φ w₀) (t' • v : 𝔼 n) ∈ relInt (n := n) C := by
      rw [hw₀p, hexp]
      have := hseg1 (t' / t) ⟨div_nonneg ht'pos.le ht.le, (div_le_one ht).2 ht't⟩
      rw [hgs, mul_div_cancel₀ _ ht.ne'] at this
      exact this
    obtain ⟨ξ, hξ⟩ := mem_range_mfderiv_of_segment htc (relInt_subset C) hl hw₀W hUN hu huN
    refine ⟨U₁, W, φ, hl, w₀, hw₀W, hw₀p, t'⁻¹ • ξ, ?_⟩
    rw [map_smul, hξ]
    show t'⁻¹ • (t' • v : 𝔼 n) = v
    rw [smul_smul, inv_mul_cancel₀ ht'pos.ne', one_smul]
  · rintro ⟨hv, hv0⟩
    refine ⟨hv0, ?_⟩
    have hgeo := isTotallyGeodesicSet_relInt hne htc hcpt p hp v hv
    obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff.1 hgeo
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rw [expMap_smul_eq (E := 𝔼 n)]
    exact hεN (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)

/-- **The dichotomy.** A geodesic segment with endpoints in `C` has either its interior
in `ri C`, or all of it in `bd C`. -/
theorem geodesic_relInt_dichotomy (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {x : M} {v : TangentSpace 𝓘(ℝ, 𝔼 n) x} (hx : x ∈ C)
    (h1 : geodesic x v 1 ∈ C) :
    (∀ t ∈ Ioo (0 : ℝ) 1, geodesic x v t ∈ relInt (n := n) C) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, geodesic x v t ∈ relBd (n := n) C := by
  have hcC : ∀ t ∈ Icc (0 : ℝ) 1, geodesic x v t ∈ C := fun t ht ↦
    htc x v hx (mem_geodesicDomain_univ (E := 𝔼 n) x v 1) h1 t ht
  -- if `c(t₀) ∈ ri C` for some `t₀ ∈ [0, 1]`, the whole open segment is in `ri C`
  have key : ∀ t₀ ∈ Icc (0 : ℝ) 1, geodesic x v t₀ ∈ relInt (n := n) C →
      ∀ t ∈ Ioo (0 : ℝ) 1, geodesic x v t ∈ relInt (n := n) C := by
    intro t₀ ht₀ hN t ht
    obtain ⟨w, hw⟩ := geodesic_reparam (n := n) (mem_geodesicDomain_univ (E := 𝔼 n) x v t₀)
    have hwg : ∀ τ : ℝ, geodesic (geodesic x v t₀) w τ = geodesic x v (t₀ + τ) := fun τ ↦
      (hw τ).2 (mem_geodesicDomain_univ (E := 𝔼 n) x v _)
    have hfwd : ∀ σ : ℝ, geodesic (geodesic x v t₀) ((1 - t₀) • w : 𝔼 n) σ =
        geodesic x v (t₀ + (1 - t₀) * σ) := fun σ ↦
      (geodesic_smul (E := 𝔼 n) (mem_geodesicDomain_univ _ _ _)).trans (hwg _)
    have hbwd : ∀ σ : ℝ, geodesic (geodesic x v t₀) ((-t₀) • w : 𝔼 n) σ =
        geodesic x v (t₀ + (-t₀) * σ) := fun σ ↦
      (geodesic_smul (E := 𝔼 n) (mem_geodesicDomain_univ _ _ _)).trans (hwg _)
    rcases le_or_gt t t₀ with hle | hgt
    · -- backward from `c(t₀)` to `c(0) = x`
      rcases hle.eq_or_lt with rfl | hlt
      · exact hN
      have ht₀pos : 0 < t₀ := ht.1.trans hlt
      have h1' : geodesic (geodesic x v t₀) ((-t₀) • w : 𝔼 n) 1 ∈ C := by
        rw [hbwd]
        have : t₀ + (-t₀) * 1 = 0 := by ring
        rw [this, geodesic_zero]; exact hx
      have := geodesic_mem_relInt hne htc hcpt hN h1' (t := (t₀ - t) / t₀)
        ⟨div_nonneg (by linarith) ht₀pos.le, by
          rw [div_lt_one ht₀pos]; linarith [ht.1]⟩
      rw [hbwd] at this
      have e : t₀ + (-t₀) * ((t₀ - t) / t₀) = t := by field_simp; ring
      rwa [e] at this
    · have h1' : geodesic (geodesic x v t₀) ((1 - t₀) • w : 𝔼 n) 1 ∈ C := by
        rw [hfwd]
        have : t₀ + (1 - t₀) * 1 = 1 := by ring
        rw [this]; exact h1
      have hpos : 0 < 1 - t₀ := by linarith [ht.2]
      have := geodesic_mem_relInt hne htc hcpt hN h1' (t := (t - t₀) / (1 - t₀))
        ⟨div_nonneg (by linarith) hpos.le, by
          rw [div_lt_one hpos]; linarith [ht.2]⟩
      rw [hfwd] at this
      have e : t₀ + (1 - t₀) * ((t - t₀) / (1 - t₀)) = t := by field_simp; ring
      rwa [e] at this
  by_cases hex : ∃ t₀ ∈ Icc (0 : ℝ) 1, geodesic x v t₀ ∈ relInt (n := n) C
  · left
    obtain ⟨t₀, ht₀, hN⟩ := hex
    exact key t₀ ht₀ hN
  · right
    push Not at hex
    intro t ht
    exact ⟨hcC t ht, hex t ht⟩

end RicciGeometry
