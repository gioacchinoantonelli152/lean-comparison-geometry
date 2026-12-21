module

public import RicciGeometry.Soul.DimensionReductionAux

/-!
# Lemma 13.8, dimension reduction (lecture notes p. 77-78)

For `C ⊆ M` nonempty, compact, totally convex with `bd C ≠ ∅`, `h = max ρ_C`, `C^t = {x ∈ C | t ≤ ρ_C x}`:

* `dimension_reduction_pos` -- `0 < h`;
* `relBdSuperlevel_nonempty`, `isCompact_relBdSuperlevel`,
  `isTotallyConvex_relBdSuperlevel_of_facts` -- 13.8 (1); total convexity uses the concavity of
  `ρ_C` on `C` (`DistBdConcaveFacts`, the one unproved input);
* `dimension_reduction_dim_eq` -- 13.8 (2), unconditional;
* `dimension_reduction_lt` -- 13.8 (3), unconditional;
* `dimension_reduction_of_facts` -- the three items together, conditional on `DistBdConcaveFacts C`.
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

/-- `h = max ρ_C` exists (supporting). -/
theorem exists_isGreatest_distRelBd (hne : C.Nonempty) (hcpt : IsCompact C) :
    ∃ h : ℝ, IsGreatest (distRelBd (n := n) C '' C) h := by
  by_cases hbd : (relBd (n := n) C).Nonempty
  · obtain ⟨x, hx, hmax⟩ := hcpt.exists_isMaxOn hne (continuous_distRelBd hbd).continuousOn
    exact ⟨_, ⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  · rw [not_nonempty_iff_eq_empty] at hbd
    obtain ⟨x, hx⟩ := hne
    refine ⟨0, ⟨x, hx, ?_⟩, ?_⟩
    · simp [distRelBd, hbd]
    · rintro _ ⟨y, hy, rfl⟩
      simp [distRelBd, hbd]

theorem relBdSuperlevel_subset (t : ℝ) : relBdSuperlevel (n := n) C t ⊆ C := fun _ h ↦ h.1

theorem relBdSuperlevel_nonempty {h t : ℝ} (hh : IsGreatest (distRelBd (n := n) C '' C) h)
    (ht : t ≤ h) : (relBdSuperlevel (n := n) C t).Nonempty := by
  obtain ⟨x, hx, hxh⟩ := hh.1
  exact ⟨x, hx, by rw [hxh]; exact ht⟩

theorem isCompact_relBdSuperlevel (hcpt : IsCompact C) (hbd : (relBd (n := n) C).Nonempty)
    (t : ℝ) : IsCompact (relBdSuperlevel (n := n) C t) :=
  hcpt.inter_right (isClosed_le continuous_const (continuous_distRelBd hbd))

/-- 13.8 (1), total convexity of `C^t`, from the concavity of `ρ_C` on `C`. -/
theorem isTotallyConvex_relBdSuperlevel_of_facts (hfacts : DistBdConcaveFacts (n := n) C)
    (htc : IsTotallyConvex (n := n) C) (t : ℝ) :
    IsTotallyConvex (n := n) (relBdSuperlevel (n := n) C t) := by
  intro x v hx hdom hx1 s hs
  have hcC : geodesic x v s ∈ C := htc x v hx.1 hdom hx1.1 s hs
  have hc := (hfacts x v hx.1 hx1.1).2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) (sub_nonneg.2 hs.2) hs.1
    (by ring : (1 - s) + s = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, geodesic_zero] at hc
  refine ⟨hcC, ?_⟩
  have h2 : t ≤ distRelBd (n := n) C x := hx.2
  have h3 : t ≤ distRelBd (n := n) C (geodesic x v 1) := hx1.2
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h2), mul_nonneg hs.1 (sub_nonneg.2 h3)]

/-- If an embedded `dim C`-submanifold `Q` lies in `C^t`, then `ρ_C > t` on `Q`. -/
theorem lt_distRelBd_of_embedded_subset (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) (hbd : (relBd (n := n) C).Nonempty) {t : ℝ} {Q : Set M}
    (hQ : Q ⊆ relBdSuperlevel (n := n) C t)
    (hQe : IsEmbeddedSubmanifold (n := n) (setDim (n := n) C) Q) {x : M} (hx : x ∈ Q) :
    t < distRelBd (n := n) C x := by
  have hQC : Q ⊆ C := fun y hy ↦ (hQ hy).1
  have hQN : Q ⊆ relInt (n := n) C := subset_relInt_of_isEmbeddedSubmanifold hQC hQe
  have hN := isEmbeddedSubmanifold_relInt hne htc hcpt
  obtain ⟨U, hU, hxU, hUQ⟩ :=
    exists_isOpen_inter_subset_of_isEmbeddedSubmanifold hQe hN hQN hx
  obtain ⟨y, hy, hyx⟩ := exists_mem_relInt_inter_lt hne htc hcpt hbd (hQN hx) (hU.mem_nhds hxU)
  have hyQ : y ∈ Q := hUQ ⟨hy.1, hy.2⟩
  have h1 := (hQ hyQ).2
  linarith

/-- `0 < h`. -/
theorem dimension_reduction_pos (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) (hbd : (relBd (n := n) C).Nonempty) {h : ℝ}
    (hh : IsGreatest (distRelBd (n := n) C '' C) h) : 0 < h := by
  obtain ⟨x, hx⟩ := relInt_nonempty (n := n) hne
  exact lt_of_lt_of_le (distRelBd_pos hbd (isClosed_relBd hne htc hcpt) hx)
    (hh.2 ⟨x, relInt_subset C hx, rfl⟩)

/-- **Lemma 13.8 (2)**: for `t < h`, `dim C^t = dim C` and `ri C^t = {ρ_C > t}` (inside `C`). -/
theorem dimension_reduction_dim_eq (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) (hbd : (relBd (n := n) C).Nonempty) {h : ℝ}
    (hh : IsGreatest (distRelBd (n := n) C '' C) h) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) h) :
    setDim (n := n) (relBdSuperlevel (n := n) C t) = setDim (n := n) C ∧
      relInt (n := n) (relBdSuperlevel (n := n) C t) =
        {x | x ∈ C ∧ t < distRelBd (n := n) C x} := by
  have hρc := continuous_distRelBd (n := n) (C := C) hbd
  obtain ⟨xs, hxs, hxsh⟩ := hh.1
  set G : Set M := {x | x ∈ C ∧ t < distRelBd (n := n) C x} with hG
  have hGeq : G = relInt (n := n) C ∩ {x | t < distRelBd (n := n) C x} := by
    ext x
    constructor
    · rintro ⟨hxC, hxt⟩
      refine ⟨?_, hxt⟩
      by_contra hxN
      have := distRelBd_eq_zero_of_mem_relBd (n := n) (C := C) ⟨hxC, hxN⟩
      linarith [ht.1]
    · rintro ⟨hxN, hxt⟩
      exact ⟨relInt_subset C hxN, hxt⟩
  have hGe : IsEmbeddedSubmanifold (n := n) (setDim (n := n) C) G := by
    rw [hGeq]
    exact isEmbeddedSubmanifold_inter_isOpen (isEmbeddedSubmanifold_relInt hne htc hcpt)
      (isOpen_lt continuous_const hρc)
  have hGsub : G ⊆ relBdSuperlevel (n := n) C t := fun x hx ↦ ⟨hx.1, hx.2.le⟩
  have hGne : G.Nonempty := ⟨xs, hxs, by rw [hxsh]; exact ht.2⟩
  have hCt : (relBdSuperlevel (n := n) C t).Nonempty := hGne.mono hGsub
  have hdim : setDim (n := n) (relBdSuperlevel (n := n) C t) = setDim (n := n) C :=
    le_antisymm (setDim_mono hCt (relBdSuperlevel_subset t)) (le_setDim hGsub hGne hGe)
  refine ⟨hdim, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨Q, ⟨hQ, hQe⟩, hxQ⟩
    rw [hdim] at hQe
    exact ⟨(hQ hxQ).1, lt_distRelBd_of_embedded_subset hne htc hcpt hbd hQ hQe hxQ⟩
  · intro x hx
    exact subset_relInt_of_isEmbeddedSubmanifold hGsub (by rw [hdim]; exact hGe) hx

/-- **Lemma 13.8 (3)**: `dim C^h < dim C`. -/
theorem dimension_reduction_lt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) (hbd : (relBd (n := n) C).Nonempty) {h : ℝ}
    (hh : IsGreatest (distRelBd (n := n) C '' C) h) :
    setDim (n := n) (relBdSuperlevel (n := n) C h) < setDim (n := n) C := by
  have hne' : (relBdSuperlevel (n := n) C h).Nonempty := relBdSuperlevel_nonempty hh le_rfl
  refine lt_of_le_of_ne (setDim_mono hne' (relBdSuperlevel_subset h)) fun heq ↦ ?_
  obtain ⟨Q, hQ, hQne, hQe⟩ := exists_of_setDim (n := n) hne'
  rw [heq] at hQe
  obtain ⟨x, hx⟩ := hQne
  have h1 := lt_distRelBd_of_embedded_subset hne htc hcpt hbd hQ hQe hx
  exact absurd (hh.2 ⟨x, (hQ hx).1, rfl⟩) (not_le.2 h1)

/-- **Lemma 13.8**, conditional on the concavity of `ρ_C` on `C` (`DistBdConcaveFacts C`). -/
theorem dimension_reduction_of_facts (hfacts : DistBdConcaveFacts (n := n) C)
    (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C) (hcpt : IsCompact C)
    (hbd : (relBd (n := n) C).Nonempty) {h : ℝ}
    (hh : IsGreatest (distRelBd (n := n) C '' C) h) :
    0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) h, (relBdSuperlevel (n := n) C t).Nonempty ∧
      IsCompact (relBdSuperlevel (n := n) C t) ∧
      IsTotallyConvex (n := n) (relBdSuperlevel (n := n) C t)) ∧
    (∀ t ∈ Ico (0 : ℝ) h, setDim (n := n) (relBdSuperlevel (n := n) C t) = setDim (n := n) C ∧
      relInt (n := n) (relBdSuperlevel (n := n) C t) =
        {x | x ∈ C ∧ t < distRelBd (n := n) C x}) ∧
    setDim (n := n) (relBdSuperlevel (n := n) C h) < setDim (n := n) C :=
  ⟨dimension_reduction_pos hne htc hcpt hbd hh,
    fun t ht ↦ ⟨relBdSuperlevel_nonempty hh ht.2, isCompact_relBdSuperlevel hcpt hbd t,
      isTotallyConvex_relBdSuperlevel_of_facts hfacts htc t⟩,
    fun _ ht ↦ dimension_reduction_dim_eq hne htc hcpt hbd hh ht,
    dimension_reduction_lt hne htc hcpt hbd hh⟩

end RicciGeometry
