module

public import RicciGeometry.Soul.DimensionReduction
public import RicciGeometry.Soul.BusemannInfCompact
public import RicciGeometry.Soul.BusemannInfRay
public import RicciGeometry.Soul.TotallyGeodesic

/-!
# Theorem 13.1, existence of the soul (lecture notes p. 70, 78)

* `interior_maxSet_busemannInf_eq_empty` -- p. 78 step 1: the maximum set of `f = busemannInf o`
  has empty interior (Prop 13.6 (5));
* `exists_soul_aux_of_facts` -- the strong induction on `dim C`: iterate `C ↦ C^h`
  (Lemma 13.8) until `bd C = ∅`;
* `exists_soul_of_facts` -- Theorem 13.1 (existence), conditional on the concavity of `ρ_C`
  (`DistBdConcaveFacts`) for every nonempty compact totally convex `C` with `bd C ≠ ∅`.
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

/-- **p. 78, step 1**: the maximum set of `f = busemannInf o` has empty interior (supporting). -/
theorem interior_maxSet_busemannInf_eq_empty (hnc : ¬ CompactSpace M) (o x₀ : M)
    (hmax : ∀ x, busemannInf (n := n) o x ≤ busemannInf (n := n) o x₀) :
    interior {x | busemannInf (n := n) o x₀ ≤ busemannInf (n := n) o x} = ∅ := by
  rw [interior_superlevel_busemannInf hnc o ⟨x₀, le_rfl⟩]
  refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  exact absurd (hmax x) (not_le.2 hx)

/-- The strong induction, conditional on the concavity facts. -/
theorem exists_soul_aux_of_facts
    (hfacts : ∀ C : Set M, C.Nonempty → IsTotallyConvex (n := n) C → IsCompact C →
      (relBd (n := n) C).Nonempty → DistBdConcaveFacts (n := n) C) :
    ∀ (m : ℕ) (C : Set M), setDim (n := n) C = m → m < n → C.Nonempty →
      IsTotallyConvex (n := n) C → IsCompact C →
      ∃ S : Set M, IsCompact S ∧ IsConnected S ∧ ∃ k : ℕ, k < n ∧
        IsEmbeddedSubmanifold (n := n) k S ∧ IsTotallyGeodesicSet (n := n) k S ∧
        IsTotallyConvex (n := n) S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro C hdim hlt hne htc hcpt
    by_cases hbd : (relBd (n := n) C).Nonempty
    · obtain ⟨h, hh⟩ := exists_isGreatest_distRelBd (n := n) hne hcpt
      obtain ⟨hpos, hpart, -, hlt'⟩ :=
        dimension_reduction_of_facts (hfacts C hne htc hcpt hbd) hne htc hcpt hbd hh
      obtain ⟨hne', hcpt', htc'⟩ := hpart h ⟨hpos.le, le_rfl⟩
      have hlt'' : setDim (n := n) (relBdSuperlevel (n := n) C h) < m := hdim ▸ hlt'
      exact ih _ hlt'' _ rfl (hlt''.trans hlt) hne' htc' hcpt'
    · have hCN : C = relInt (n := n) C :=
        Subset.antisymm (fun x hx ↦ by_contra fun h ↦ hbd ⟨x, hx, h⟩) (relInt_subset C)
      refine ⟨C, hcpt, ?_, m, hlt, ?_, ?_, htc⟩
      · have := isConnected_relInt hne htc hcpt
        rwa [← hCN] at this
      · have := isEmbeddedSubmanifold_relInt hne htc hcpt
        rwa [← hCN, hdim] at this
      · have := isTotallyGeodesicSet_relInt hne htc hcpt
        rwa [← hCN, hdim] at this

/-- **Theorem 13.1, existence of the soul**, conditional on the concavity of
`ρ_C` on every nonempty compact totally convex `C` with `bd C ≠ ∅`; the helper version of
`exists_soul`. -/
theorem exists_soul_of_facts (hnc : ¬ CompactSpace M) (hK : NonnegSectionalCurvature n M)
    (hfacts : ∀ C : Set M, C.Nonempty → IsTotallyConvex (n := n) C → IsCompact C →
      (relBd (n := n) C).Nonempty → DistBdConcaveFacts (n := n) C) :
    ∃ S : Set M, IsCompact S ∧ IsConnected S ∧ ∃ k : ℕ, k < n ∧
      IsEmbeddedSubmanifold (n := n) k S ∧ IsTotallyGeodesicSet (n := n) k S ∧
      IsTotallyConvex (n := n) S := by
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  obtain ⟨x₀, hx₀⟩ := exists_isMaxOn_busemannInf hK hnc o
  have hne : ({x | busemannInf (n := n) o x₀ ≤ busemannInf (n := n) o x} : Set M).Nonempty :=
    ⟨x₀, (le_refl _ : busemannInf (n := n) o x₀ ≤ busemannInf (n := n) o x₀)⟩
  have hint := interior_maxSet_busemannInf_eq_empty (n := n) hnc o x₀ hx₀
  exact exists_soul_aux_of_facts hfacts _ _ rfl (setDim_lt_of_interior_eq_empty hne hint) hne
    (isTotallyConvex_superlevel_busemannInf hK hnc o _)
    (isCompact_superlevel_busemannInf hK hnc o _)

end RicciGeometry
