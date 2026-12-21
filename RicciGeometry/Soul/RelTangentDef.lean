module

public import RicciGeometry.Soul.RelIntBasic

/-!
# `D_p` and `E_p`, item 7 of Lemma 13.7

Lecture notes, Lemma 13.7 (p. 74).

* `relCone C p` -- `D_p = {v ≠ 0 | exp_p(tv) ∈ ri C for some t > 0}` (printed set);
* `relTangent C p` -- `E_p := span D_p`;
* `relCone_eq_submanifoldTangent_diff` -- `D_p = T_pN \ {0}` for `p ∈ N` (rfl-compatible bridge
  with `relCone_eq_of_mem_relInt`);
* `relTangent_eq_submanifoldTangent` -- Lemma 13.7 (7): `E_p = T_pN` for `p ∈ N`.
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

/-- `D_p` (p. 74). -/
def relCone (C : Set M) (p : M) : Set (𝔼 n) :=
  {v | v ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ expMap (E := 𝔼 n) p (t • v : 𝔼 n) ∈ relInt (n := n) C}

/-- `E_p`. -/
def relTangent (C : Set M) (p : M) : Submodule ℝ (𝔼 n) :=
  Submodule.span ℝ (relCone (n := n) C p)

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] {C : Set M}

/-- `D_p = T_pN \ {0}` on `N`. -/
theorem relCone_eq_submanifoldTangent_diff (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relInt (n := n) C) :
    relCone (n := n) C p =
      submanifoldTangent (n := n) (setDim (n := n) C) (relInt (n := n) C) p \ {0} :=
  relCone_eq_of_mem_relInt hne htc hcpt hp

/-- **Lemma 13.7 (7).** `E_p = T_pN` for `p ∈ ri C`. -/
theorem relTangent_eq_submanifoldTangent (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ relInt (n := n) C) :
    (relTangent (n := n) C p : Set (𝔼 n)) =
      submanifoldTangent (n := n) (setDim (n := n) C) (relInt (n := n) C) p := by
  obtain ⟨E, hE, -⟩ := exists_submodule_submanifoldTangent (n := n)
    (isEmbeddedSubmanifold_relInt hne htc hcpt) hp
  have hcone : relCone (n := n) C p = (E : Set (𝔼 n)) \ {0} := by
    rw [relCone_eq_submanifoldTangent_diff hne htc hcpt hp, hE]
  have hspan : relTangent (n := n) C p = E := by
    refine le_antisymm ?_ ?_
    · rw [relTangent, hcone]
      exact Submodule.span_le.2 sdiff_subset
    · intro v hv
      by_cases h0 : v = 0
      · rw [h0]; exact Submodule.zero_mem _
      · refine Submodule.subset_span ?_
        rw [hcone]
        exact ⟨hv, h0⟩
  rw [hspan, hE]

end RicciGeometry
