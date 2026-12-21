module

public import RicciGeometry.Soul.SoulTheorem
public import RicciGeometry.Soul.SubmanifoldOpen
public import RicciGeometry.Soul.BusemannInfRay
public import RicciGeometry.Soul.BusemannInfCompact

/-!
# The soul filtration

* `isEmbeddedSubmanifold_of_isOpen` -- an open set is an embedded `n`-submanifold;
* `relInt_eq_interior_of_interior_nonempty` -- a set with nonempty interior has `ri C = int C`;
* `exists_soul_filtration_aux` -- the enriched induction of `exists_soul_aux_of_facts`:
  the soul `S ⊆ C` built from `C` has, for every `p ∈ C \ S`, a compact totally convex `C'`
  with `p ∈ bd C'` and `S ⊆ ri C'`;
* `exists_soul_filtration` -- the soul built on p. 78 has this property for every `p ∉ S`.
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

/-- An open subset of `M` is an embedded `n`-dimensional submanifold (supporting). -/
theorem isEmbeddedSubmanifold_of_isOpen {V : Set M} (hV : IsOpen V) :
    IsEmbeddedSubmanifold (n := n) n V := by
  intro p hp
  set c : PartialEquiv M (𝔼 n) := extChartAt 𝓘(ℝ, 𝔼 n) p with hc
  have hsrc : IsOpen c.source := isOpen_extChartAt_source p
  have htgt : IsOpen c.target := isOpen_extChartAt_target p
  have hsymm : ContinuousOn c.symm c.target := continuousOn_extChartAt_symm p
  have hcont : ContinuousOn c c.source := continuousOn_extChartAt p
  have hW : IsOpen (c.target ∩ c.symm ⁻¹' V) := hsymm.isOpen_inter_preimage htgt hV
  have hpsrc : p ∈ c.source := mem_extChartAt_source p
  refine ⟨V ∩ c.source, c.target ∩ c.symm ⁻¹' V, c.symm, ⟨hV.inter hsrc, hW, ?_, ?_, ?_, ?_⟩,
    ⟨hp, hpsrc⟩⟩
  · exact (contMDiffOn_extChartAt_symm p).mono inter_subset_left
  · intro w hw
    have hwt : w ∈ c.target := hw.1
    have hqs : c.symm w ∈ c.source := c.map_target hwt
    have hφ : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ c.symm w :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt (htgt.mem_nhds hwt)
    have hmdφ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) c.symm w := hφ.mdifferentiableAt (by simp)
    have hmdc : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) c (c.symm w) :=
      mdifferentiableAt_extChartAt (by rw [hc, extChartAt_source] at hqs; exact hqs)
    have hcomp := mfderiv_comp w hmdc hmdφ
    have hev : (c ∘ c.symm) =ᶠ[𝓝 w] id :=
      Filter.mem_of_superset (htgt.mem_nhds hwt) fun y hy ↦ c.right_inv hy
    rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    intro ξ η hξη
    have h1 : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) c (c.symm w)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) c.symm w ξ) = ξ :=
      (congrArg (fun L : (𝔼 n) →L[ℝ] (𝔼 n) ↦ L ξ) hcomp).symm
    have h2 : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) c (c.symm w)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) c.symm w η) = η :=
      (congrArg (fun L : (𝔼 n) →L[ℝ] (𝔼 n) ↦ L η) hcomp).symm
    rw [← h1, ← h2, hξη]
  · ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.2, hV.mem_nhds hw.2 |> fun _ ↦ hw.2, c.map_target hw.1⟩
    · rintro ⟨hyV, -, hys⟩
      refine ⟨c y, ⟨c.map_source hys, ?_⟩, c.left_inv hys⟩
      show c.symm (c y) ∈ V
      rwa [c.left_inv hys]
  · set W : Set (𝔼 n) := c.target ∩ c.symm ⁻¹' V with hWdef
    let f₁ : W → c.source := fun w ↦ ⟨c.symm w, c.map_target w.2.1⟩
    have hf₁ : Continuous f₁ := by
      refine Continuous.subtype_mk ?_ _
      exact (hsymm.mono inter_subset_left).domRestrict
    let g₁ : c.source → 𝔼 n := c.source.domRestrict c
    have hg₁ : Continuous g₁ := hcont.domRestrict
    have hgf : g₁ ∘ f₁ = Subtype.val := by
      funext w
      exact c.right_inv w.2.1
    have hind : IsInducing f₁ :=
      IsInducing.of_comp hf₁ hg₁ (by rw [hgf]; exact IsInducing.subtypeVal)
    have hinj : Injective (W.domRestrict c.symm) := by
      intro w w' h
      apply Subtype.ext
      have h' : c.symm w = c.symm w' := h
      have := congrArg c h'
      rwa [show c (c.symm w) = w from c.right_inv w.2.1,
        show c (c.symm w') = w' from c.right_inv w'.2.1] at this
    exact ⟨(IsInducing.subtypeVal.comp hind), hinj⟩

/-- A set with nonempty interior has `ri C = int C` and `dim C = n` (supporting). -/
theorem relInt_eq_interior_of_interior_nonempty (hint : (interior C).Nonempty) :
    relInt (n := n) C = interior C := by
  have hQ : IsEmbeddedSubmanifold (n := n) n (interior C) :=
    isEmbeddedSubmanifold_of_isOpen isOpen_interior
  have hdim : setDim (n := n) C = n :=
    le_antisymm (setDim_le C) (le_setDim interior_subset hint hQ)
  apply Subset.antisymm
  · rintro x ⟨Q, ⟨hQC, hQe⟩, hxQ⟩
    rw [hdim] at hQe
    exact interior_maximal hQC (isOpen_of_isEmbeddedSubmanifold_dim hQe) hxQ
  · exact subset_relInt_of_isEmbeddedSubmanifold interior_subset (by rw [hdim]; exact hQ)

/-- The enriched strong induction of `exists_soul_aux_of_facts`: the soul
`S ⊆ C` has, for every `p ∈ C \ S`, a compact totally convex `C'` with `p ∈ bd C'` and
`S ⊆ ri C'`. -/
theorem exists_soul_filtration_aux (hK : NonnegSectionalCurvature n M) :
    ∀ (m : ℕ) (C : Set M), setDim (n := n) C = m → m < n → C.Nonempty →
      IsTotallyConvex (n := n) C → IsCompact C →
      ∃ S : Set M, IsCompact S ∧ IsConnected S ∧ ∃ k : ℕ, k < n ∧
        IsEmbeddedSubmanifold (n := n) k S ∧ IsTotallyGeodesicSet (n := n) k S ∧
        IsTotallyConvex (n := n) S ∧ S ⊆ C ∧
        ∀ p ∈ C, p ∉ S → ∃ C' : Set M, IsCompact C' ∧ IsTotallyConvex (n := n) C' ∧
          p ∈ relBd (n := n) C' ∧ S ⊆ relInt (n := n) C' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro C hdim hlt hne htc hcpt
    by_cases hbd : (relBd (n := n) C).Nonempty
    · obtain ⟨h, hh⟩ := exists_isGreatest_distRelBd (n := n) hne hcpt
      obtain ⟨hpos, hpart, hdimeq, hlt'⟩ := dimension_reduction hK hne htc hcpt hbd hh
      obtain ⟨hne', hcpt', htc'⟩ := hpart h ⟨hpos.le, le_rfl⟩
      have hlt'' : setDim (n := n) (relBdSuperlevel (n := n) C h) < m := hdim ▸ hlt'
      obtain ⟨S, hSc, hSconn, k, hk, hSe, hSg, hStc, hSsub, hfilt⟩ :=
        ih _ hlt'' _ rfl (hlt''.trans hlt) hne' htc' hcpt'
      refine ⟨S, hSc, hSconn, k, hk, hSe, hSg, hStc,
        hSsub.trans (relBdSuperlevel_subset h), ?_⟩
      intro p hpC hpS
      by_cases hph : h ≤ distRelBd (n := n) C p
      · exact hfilt p ⟨hpC, hph⟩ hpS
      · push Not at hph
        have hs : distRelBd (n := n) C p ∈ Ico (0 : ℝ) h := ⟨distRelBd_nonneg p, hph⟩
        obtain ⟨-, hcpt_s, htc_s⟩ := hpart _ ⟨hs.1, hs.2.le⟩
        obtain ⟨-, hri⟩ := hdimeq _ hs
        refine ⟨_, hcpt_s, htc_s, ⟨⟨hpC, le_rfl⟩, ?_⟩, ?_⟩
        · rw [hri]
          rintro ⟨-, hlt⟩
          exact lt_irrefl _ hlt
        · rw [hri]
          intro x hx
          exact ⟨(hSsub hx).1, hs.2.trans_le (hSsub hx).2⟩
    · have hCN : C = relInt (n := n) C :=
        Subset.antisymm (fun x hx ↦ by_contra fun h ↦ hbd ⟨x, hx, h⟩) (relInt_subset C)
      refine ⟨C, hcpt, ?_, m, hlt, ?_, ?_, htc, subset_rfl, fun p hpC hpS ↦ absurd hpC hpS⟩
      · have := isConnected_relInt hne htc hcpt
        rwa [← hCN] at this
      · have := isEmbeddedSubmanifold_relInt hne htc hcpt
        rwa [← hCN, hdim] at this
      · have := isTotallyGeodesicSet_relInt hne htc hcpt
        rwa [← hCN, hdim] at this

/-- **The soul filtration** (lecture notes p. 79, step 1): the soul constructed on
p. 78 has, for every `p ∉ S`, a compact totally convex `C` with `p ∈ bd C` and `S ⊆ ri C`. -/
theorem exists_soul_filtration (hnc : ¬ CompactSpace M) (hK : NonnegSectionalCurvature n M) :
    ∃ S : Set M, IsCompact S ∧ IsConnected S ∧ ∃ k : ℕ, k < n ∧
      IsEmbeddedSubmanifold (n := n) k S ∧ IsTotallyGeodesicSet (n := n) k S ∧
      IsTotallyConvex (n := n) S ∧
      ∀ p ∉ S, ∃ C : Set M, IsCompact C ∧ IsTotallyConvex (n := n) C ∧
        p ∈ relBd (n := n) C ∧ S ⊆ relInt (n := n) C := by
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  obtain ⟨x₀, hx₀⟩ := exists_isMaxOn_busemannInf hK hnc o
  have hne : ({x | busemannInf (n := n) o x₀ ≤ busemannInf (n := n) o x} : Set M).Nonempty :=
    ⟨x₀, show busemannInf (n := n) o x₀ ≤ busemannInf (n := n) o x₀ from le_rfl⟩
  have hint := interior_maxSet_busemannInf_eq_empty (n := n) hnc o x₀ hx₀
  obtain ⟨S, hSc, hSconn, k, hk, hSe, hSg, hStc, hSsub, hfilt⟩ :=
    exists_soul_filtration_aux hK _ _ rfl (setDim_lt_of_interior_eq_empty hne hint) hne
      (isTotallyConvex_superlevel_busemannInf hK hnc o _)
      (isCompact_superlevel_busemannInf hK hnc o _)
  refine ⟨S, hSc, hSconn, k, hk, hSe, hSg, hStc, fun p hpS ↦ ?_⟩
  by_cases hpC : p ∈ {x | busemannInf (n := n) o x₀ ≤ busemannInf (n := n) o x}
  · exact hfilt p hpC hpS
  · have hlt : busemannInf (n := n) o p < busemannInf (n := n) o x₀ := not_le.1 hpC
    have hex : ∃ x : M, busemannInf (n := n) o p ≤ busemannInf (n := n) o x := ⟨x₀, hlt.le⟩
    have hI := interior_superlevel_busemannInf hnc o hex
    have hri : relInt (n := n) {x | busemannInf (n := n) o p ≤ busemannInf (n := n) o x} =
        {x | busemannInf (n := n) o p < busemannInf (n := n) o x} := by
      rw [relInt_eq_interior_of_interior_nonempty, hI]
      rw [hI]
      exact ⟨x₀, hlt⟩
    refine ⟨_, isCompact_superlevel_busemannInf hK hnc o _,
      isTotallyConvex_superlevel_busemannInf hK hnc o _, ⟨(le_refl _ : busemannInf (n := n) o p ≤ busemannInf (n := n) o p), ?_⟩, ?_⟩
    · rw [hri]
      exact fun h ↦ lt_irrefl (busemannInf (n := n) o p) (show _ < _ from h)
    · rw [hri]
      exact fun x hx ↦ hlt.trans_le (hSsub hx)

end RicciGeometry
