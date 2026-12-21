module

public import RicciGeometry.Topology.ProperHomotopy
public import Mathlib.Topology.Homotopy.Contractible

/-!
# A closed smooth manifold of positive dimension is not contractible (CM-4)

Corollary of the proper homotopy theorem `surjective_of_properHomotopy_id`: a contraction of a compact
space is a proper homotopy from the identity, so its endpoint (a constant map) is surjective and the
space is a point; but a charted space modelled on `𝔼 k`, `k > 0`, has at least two points.  This is the
smooth form; the topological statement stays the unproved input `ClosedManifoldNotContractibleInput`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A nonempty charted space modelled on `𝔼 k`, `k > 0`, has two distinct points. -/
theorem ChartedSpace.nontrivial_of_pos {k : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (𝔼 k) X] [Nonempty X] (hk : 0 < k) : Nontrivial X := by
  obtain ⟨p⟩ := ‹Nonempty X›
  set φ := chartAt (𝔼 k) p with hφ
  have hp : p ∈ φ.source := mem_chart_source _ _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hp)
  set w : 𝔼 k := φ p + (ε / 2) • EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : ℝ) with hw
  have hwt : w ∈ φ.target := by
    apply hball
    rw [Metric.mem_ball, hw]
    rw [dist_self_add_left, norm_smul]
    simp [abs_of_pos hε]
    linarith
  refine ⟨⟨φ.symm w, p, fun h ↦ ?_⟩⟩
  have h2 : w = φ p := φ.symm.injOn hwt (φ.map_source hp) (h.trans (φ.left_inv hp).symm)
  have h3 : (ε / 2) • EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : ℝ) = 0 := by
    have := h2
    rw [hw] at this
    simpa using this
  have h4 := congrArg (fun v : 𝔼 k ↦ v ⟨0, hk⟩) h3
  simp at h4
  linarith

/-- **A closed smooth manifold of positive dimension is not contractible.** -/
theorem closedSmoothManifold_not_contractible (k : ℕ) (X : Type u) [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace (𝔼 k) X] [IsManifold 𝓘(ℝ, 𝔼 k) ∞ X]
    (hk : 0 < k) : ¬ ContractibleSpace X := by
  intro hc
  obtain ⟨p, ⟨F⟩⟩ := id_nullhomotopic X
  have : Nonempty X := ⟨p⟩
  have : SigmaCompactSpace X := inferInstance
  have hsurj := surjective_of_properHomotopy_id (n := k) F.toContinuousMap
    (fun m ↦ by simp)
    (fun K hK ↦ (hK.isClosed.preimage F.toContinuousMap.continuous).isCompact)
  have hsub : Subsingleton X := ⟨fun a b ↦ by
    obtain ⟨x, hx⟩ := hsurj a
    obtain ⟨y, hy⟩ := hsurj b
    have e1 : F (1, x) = p := by simp
    have e2 : F (1, y) = p := by simp
    simp only [] at hx hy
    exact hx.symm.trans (e1.trans (e2.symm.trans hy))⟩
  have := ChartedSpace.nontrivial_of_pos (k := k) (X := X) hk
  exact not_subsingleton X hsub

end RicciGeometry
