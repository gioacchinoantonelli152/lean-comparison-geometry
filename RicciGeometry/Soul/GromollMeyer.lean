module

public import RicciGeometry.Soul.GromollMeyerAux
public import RicciGeometry.Soul.DistBdConcave
public import RicciGeometry.Soul.SoulFiltration
public import RicciGeometry.Soul.SoulNoCrit
public import RicciGeometry.Soul.SoulPoint
public import RicciGeometry.Soul.DimensionReduction

/-!
# Gromoll-Meyer: with `sec > 0` the soul is a point

Lecture notes, Lecture 13, p. 80.

* `relBdSuperlevel_max_eq_singleton` -- core lemma: with `sec > 0` the top superlevel `C^h` of
  `ρ_C = d(·, bd C)` is a point (two points of `C^h` would give a minimizing geodesic on which
  `ρ_C` is strictly larger at the midpoint, `distBd_core_strict`);
* `exists_soul_point_filtration` -- the soul constructed with the filtration is a point:
  start the construction at `C_p = {f ≥ f(p)}` with `f(p) < max f` (so `bd C_p ≠ ∅`);
* `exists_soul_singleton` -- **Gromoll-Meyer**;
* `diffeomorph_euclidean_of_posSect` -- corollary: `sec > 0`, complete, connected, noncompact
  implies `M ≅ ℝⁿ` (with `soul_point_diffeomorph`'s argument, the point soul has the filtration).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section GM

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

variable {C : Set M}

/-- **Core lemma of Gromoll-Meyer**: with `sec > 0` the top superlevel `C^h` is a point. -/
theorem relBdSuperlevel_max_eq_singleton (hK : PosSectionalCurvature n M) (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C) (hcpt : IsCompact C)
    (hbd : (relBd (n := n) C).Nonempty) {h : ℝ}
    (hh : IsGreatest (distRelBd (n := n) C '' C) h) :
    ∃ p : M, relBdSuperlevel (n := n) C h = {p} := by
  have hK0 := nonneg_of_posSect hK
  obtain ⟨hpos, hpart, -, -⟩ := dimension_reduction hK0 hne htc hcpt hbd hh
  obtain ⟨⟨p, hp⟩, -, -⟩ := hpart h ⟨hpos.le, le_rfl⟩
  refine ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun y hy ↦ ?_⟩⟩
  by_contra hyp
  have hBcl := isClosed_relBd hne htc hcpt
  have hρ : ∀ x ∈ relBdSuperlevel (n := n) C h, distRelBd (n := n) C x = h := fun x hx ↦
    le_antisymm (hh.2 ⟨x, hx.1, rfl⟩) hx.2
  have hN : ∀ x ∈ relBdSuperlevel (n := n) C h, x ∈ relInt (n := n) C := fun x hx ↦ by
    by_contra hn
    have h1 := distRelBd_eq_zero_of_mem_relBd (n := n) (C := C) (show x ∈ relBd (n := n) C from ⟨hx.1, hn⟩)
    have h2 := hρ x hx
    linarith
  obtain ⟨v, hv1, hmin, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 n) p y
  have hgeo1 : geodesic p v 1 = y := hv1
  have hv0 : v ≠ 0 := by
    intro h0
    subst h0
    have h00 : expMap (E := 𝔼 n) p (0 : 𝔼 n) = p := expMap_zero p
    exact hyp (hv1.symm.trans h00)
  have hq : geodesic p v (1 / 2) ∈ C :=
    htc p v hp.1 (mem_geodesicDomain_univ (E := 𝔼 n) p v 1) (hgeo1 ▸ hy.1) (1 / 2)
      ⟨by norm_num, by norm_num⟩
  have hqle : distRelBd (n := n) C (geodesic p v (1 / 2)) ≤ h := hh.2 ⟨_, hq, rfl⟩
  have hx1 : geodesic p v 1 ∈ relInt (n := n) C := hgeo1 ▸ hN y hy
  have hmin' : edist p (geodesic p v 1) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v) := hgeo1 ▸ hmin
  have key := distBd_core_strict hK hcpt hBcl hbd (relTangent (n := n) C)
    (fun p hp ↦ isOpen_expMap_preimage_relInt hne htc hcpt (relBd_subset C hp))
    (fun p _ w' t hw' ht h ↦ Submodule.subset_span ⟨hw', t, ht, h⟩)
    (fun p hp ↦ exists_inward_vector hne htc hcpt hp) v (hN p hp) hx1 hmin' hv0
    (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    (by
      have h1 := hρ p hp
      have h2 := hρ y hy
      show distRelBd (n := n) C p = distRelBd (n := n) C (geodesic p v 1)
      rw [hgeo1, h1, h2])
  have h1 := hρ p hp
  have : distRelBd (n := n) C p < distRelBd (n := n) C (geodesic p v (1 / 2)) := key
  linarith

/-- The soul is a point under `sec > 0`, with its filtration property (supporting). -/
theorem exists_soul_point_filtration (hnc : ¬ CompactSpace M) (hK : PosSectionalCurvature n M) :
    ∃ p : M, IsCompact ({p} : Set M) ∧ IsConnected ({p} : Set M) ∧ ∃ k : ℕ, k < n ∧
      IsEmbeddedSubmanifold (n := n) k ({p} : Set M) ∧
      IsTotallyGeodesicSet (n := n) k ({p} : Set M) ∧
      IsTotallyConvex (n := n) ({p} : Set M) ∧
      ∀ q ∉ ({p} : Set M), ∃ C : Set M, IsCompact C ∧ IsTotallyConvex (n := n) C ∧
        q ∈ relBd (n := n) C ∧ ({p} : Set M) ⊆ relInt (n := n) C := by
  have hK0 := nonneg_of_posSect hK
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  obtain ⟨x₀, hx₀⟩ := exists_isMaxOn_busemannInf hK0 hnc o
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : M, busemannInf (n := n) o p₀ < busemannInf (n := n) o x₀ := by
    by_contra hcon
    push Not at hcon
    apply hnc
    have : ({x | busemannInf (n := n) o x₀ ≤ busemannInf (n := n) o x} : Set M) = univ :=
      eq_univ_of_forall hcon
    exact isCompact_univ_iff.1 (this ▸ isCompact_superlevel_busemannInf hK0 hnc o _)
  have hCpc : IsCompact {x | busemannInf (n := n) o p₀ ≤ busemannInf (n := n) o x} :=
    isCompact_superlevel_busemannInf hK0 hnc o _
  have hCptc := isTotallyConvex_superlevel_busemannInf hK0 hnc o
    (busemannInf (n := n) o p₀)
  have hCpne : ({x | busemannInf (n := n) o p₀ ≤ busemannInf (n := n) o x} : Set M).Nonempty :=
    ⟨p₀, (le_rfl : busemannInf (n := n) o p₀ ≤ busemannInf (n := n) o p₀)⟩
  have hex : ∃ x : M, busemannInf (n := n) o p₀ ≤ busemannInf (n := n) o x := ⟨x₀, hp₀.le⟩
  have hI := interior_superlevel_busemannInf hnc o hex
  have hri : relInt (n := n) {x | busemannInf (n := n) o p₀ ≤ busemannInf (n := n) o x} =
      {x | busemannInf (n := n) o p₀ < busemannInf (n := n) o x} := by
    rw [relInt_eq_interior_of_interior_nonempty, hI]
    rw [hI]
    exact ⟨x₀, hp₀⟩
  have hbd : (relBd (n := n) {x | busemannInf (n := n) o p₀ ≤ busemannInf (n := n) o x}).Nonempty :=
    ⟨p₀, (le_rfl : busemannInf (n := n) o p₀ ≤ busemannInf (n := n) o p₀), by
      rw [hri]; exact fun hmem ↦ lt_irrefl (busemannInf (n := n) o p₀)
        (show busemannInf (n := n) o p₀ < busemannInf (n := n) o p₀ from hmem)⟩
  set Cp : Set M := {x | busemannInf (n := n) o p₀ ≤ busemannInf (n := n) o x} with hCp
  obtain ⟨h, hh⟩ := exists_isGreatest_distRelBd (n := n) hCpne hCpc
  obtain ⟨hpos, hpart, hdimeq, hlt'⟩ := dimension_reduction hK0 hCpne hCptc hCpc hbd hh
  obtain ⟨hne', hcpt', htc'⟩ := hpart h ⟨hpos.le, le_rfl⟩
  obtain ⟨p', hp'⟩ := relBdSuperlevel_max_eq_singleton hK hCpne hCptc hCpc hbd hh
  have hltn : setDim (n := n) (relBdSuperlevel (n := n) Cp h) < n :=
    lt_of_lt_of_le hlt' (setDim_le Cp)
  obtain ⟨S, hSc, hSconn, k, hk, hSe, hSg, hStc, hSsub, hfilt⟩ :=
    exists_soul_filtration_aux hK0 _ _ rfl hltn hne' htc' hcpt'
  have hSp : S = {p'} := by
    have hsub : S ⊆ {p'} := hp' ▸ hSsub
    exact (hSconn.nonempty.subset_singleton_iff).1 hsub
  refine ⟨p', ?_⟩
  rw [← hSp]
  refine ⟨hSc, hSconn, k, hk, hSe, hSg, hStc, fun q hqS ↦ ?_⟩
  by_cases hqC : q ∈ Cp
  · have hqh : q ∉ relBdSuperlevel (n := n) Cp h := fun hq ↦ hqS (by
      have : q ∈ ({p'} : Set M) := hp' ▸ hq
      rwa [← hSp] at this)
    have hph : ¬ h ≤ distRelBd (n := n) Cp q := fun hh' ↦ hqh ⟨hqC, hh'⟩
    push Not at hph
    have hs : distRelBd (n := n) Cp q ∈ Ico (0 : ℝ) h := ⟨distRelBd_nonneg q, hph⟩
    obtain ⟨-, hcpt_s, htc_s⟩ := hpart _ ⟨hs.1, hs.2.le⟩
    obtain ⟨-, hri'⟩ := hdimeq _ hs
    refine ⟨_, hcpt_s, htc_s, ⟨⟨hqC, le_rfl⟩, ?_⟩, ?_⟩
    · rw [hri']
      rintro ⟨-, hlt⟩
      exact lt_irrefl _ hlt
    · rw [hri']
      intro x hx
      exact ⟨(hSsub hx).1, hs.2.trans_le (hSsub hx).2⟩
  · have hlt : busemannInf (n := n) o q < busemannInf (n := n) o p₀ := not_le.1 hqC
    have hex' : ∃ x : M, busemannInf (n := n) o q ≤ busemannInf (n := n) o x :=
      ⟨x₀, (hlt.trans hp₀).le⟩
    have hI' := interior_superlevel_busemannInf hnc o hex'
    have hri'' : relInt (n := n) {x | busemannInf (n := n) o q ≤ busemannInf (n := n) o x} =
        {x | busemannInf (n := n) o q < busemannInf (n := n) o x} := by
      rw [relInt_eq_interior_of_interior_nonempty, hI']
      rw [hI']
      exact ⟨x₀, hlt.trans hp₀⟩
    refine ⟨_, isCompact_superlevel_busemannInf hK0 hnc o _,
      isTotallyConvex_superlevel_busemannInf hK0 hnc o _,
      ⟨(le_refl _ : busemannInf (n := n) o q ≤ busemannInf (n := n) o q), ?_⟩, ?_⟩
    · rw [hri'']
      exact fun h ↦ lt_irrefl (busemannInf (n := n) o q) (show _ < _ from h)
    · rw [hri'']
      exact fun x hx ↦ hlt.trans_le (hSsub hx).1

/-- **Gromoll-Meyer** (p. 80): with `sec > 0` the soul is a point. -/
theorem exists_soul_singleton (hnc : ¬ CompactSpace M) (hK : PosSectionalCurvature n M) :
    ∃ p : M, IsCompact ({p} : Set M) ∧ IsConnected ({p} : Set M) ∧ ∃ k : ℕ, k < n ∧
      IsEmbeddedSubmanifold (n := n) k ({p} : Set M) ∧
      IsTotallyGeodesicSet (n := n) k ({p} : Set M) ∧
      IsTotallyConvex (n := n) ({p} : Set M) := by
  obtain ⟨p, h1, h2, k, hk, h3, h4, h5, -⟩ := exists_soul_point_filtration hnc hK
  exact ⟨p, h1, h2, k, hk, h3, h4, h5⟩

/-- **Corollary** (Gromoll-Meyer): `sec > 0`, complete, connected and
noncompact implies `M ≅ ℝⁿ`. -/
theorem diffeomorph_euclidean_of_posSect (hnc : ¬ CompactSpace M)
    (hK : PosSectionalCurvature n M) :
    Nonempty ((𝔼 n) ≃ₘ⟮𝓘(ℝ, 𝔼 n), 𝓘(ℝ, 𝔼 n)⟯ M) := by
  obtain ⟨p, hSc, -, -, -, -, -, -, hfilt⟩ := exists_soul_point_filtration hnc hK
  refine diffeomorph_euclidean_of_noCriticalPoints p fun q hq ↦ ?_
  obtain ⟨C, hCc, hCtc, hqC, hSC⟩ := hfilt q hq
  exact exists_isInwardAt_of_filtration (singleton_nonempty p) hSc ⟨q, hqC.1⟩ hCtc hCc hq hqC hSC

end GM

end RicciGeometry
