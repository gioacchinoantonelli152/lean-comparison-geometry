module

public import RicciGeometry.BV.JoiningLemma

/-!
# Countable gluing of approximants (supporting for inner regularity)

Combinatorics of the countable joining used for inner regularity of `|Df|` on open sets:
an exhaustion `V i ⋐ V (i+1)` of an open set with Lipschitz cutoffs `ψ i` (`ψ i = 1` near `closure (V i)`,
`tsupport (ψ i) ⊆ V (i+1)`) and a sequence `u i` of functions is glued recursively by
`W 0 = u 0`, `W (k+1) = ψ k * W k + (1 - ψ k) * u (k+1)`; the limit `glueLim` coincides with `W j` on `V j`.
Near a point `x` of `V (j+1)` not in `V j`, `glueLim = ψ j u j + (1 - ψ j) u (j+1)` (`glueLim_eventuallyEq`).

* `exists_open_exhaustion`: open exhaustion of an open set with compact closures;
* `exhaustAnnulus V i`: the open sets `V 1`, `V (k+2) ∖ closure (V k)` on which `u i` is an approximant;
* `cutZ`, `cutS`: compact subsets of the annuli carrying the `L¹` errors.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

section Exhaustion

variable {M : Type u} [TopologicalSpace M] [LocallyCompactSpace M] [T2Space M]
  [SecondCountableTopology M]

/-- An open set of a locally compact second countable Hausdorff space has an open exhaustion
`V i` with compact closures, `closure (V i) ⊆ V (i+1)`, and `⋃ V i = A`. -/
theorem exists_open_exhaustion {A : Set M} (hA : IsOpen A) :
    ∃ V : ℕ → Set M, (∀ i, IsOpen (V i)) ∧ (∀ i, IsCompact (closure (V i))) ∧
      (∀ i, closure (V i) ⊆ V (i + 1)) ∧ (∀ i, V i ⊆ A) ∧ ⋃ i, V i = A := by
  obtain ⟨K, hK, -, hKc⟩ := exists_compact_exhaustion hA
  have step : ∀ (C : Set M), IsCompact C → C ⊆ A → ∃ V : Set M, IsOpen V ∧ C ⊆ V ∧
      closure V ⊆ A ∧ IsCompact (closure V) := fun C hC hCA ↦ by
    obtain ⟨V, h1, h2, h3, h4⟩ := exists_open_between_and_isCompact_closure hC hA hCA
    exact ⟨V, h1, h2, h3, h4⟩
  choose! F hF using step
  let seq : ℕ → {V : Set M // IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ A} := fun i ↦
    Nat.rec ⟨F ∅ , (hF ∅ isCompact_empty (empty_subset _)).1,
      (hF ∅ isCompact_empty (empty_subset _)).2.2.2, (hF ∅ isCompact_empty (empty_subset _)).2.2.1⟩
      (fun k V ↦ ⟨F (closure V.1 ∪ K k), (hF _ (V.2.2.1.union (hK k).1)
          (union_subset V.2.2.2 (hK k).2)).1, (hF _ (V.2.2.1.union (hK k).1)
          (union_subset V.2.2.2 (hK k).2)).2.2.2, (hF _ (V.2.2.1.union (hK k).1)
          (union_subset V.2.2.2 (hK k).2)).2.2.1⟩) i
  refine ⟨fun i ↦ (seq i).1, fun i ↦ (seq i).2.1, fun i ↦ (seq i).2.2.1, fun i ↦ ?_,
    fun i ↦ subset_closure.trans (seq i).2.2.2, ?_⟩
  · have := (hF _ ((seq i).2.2.1.union (hK i).1) (union_subset (seq i).2.2.2 (hK i).2)).2.1
    exact (subset_union_left.trans this)
  · refine subset_antisymm (iUnion_subset fun i ↦ subset_closure.trans (seq i).2.2.2) fun x hx ↦ ?_
    obtain ⟨j, hj⟩ := hKc {x} (singleton_subset_iff.2 hx) isCompact_singleton
    have := (hF _ ((seq j).2.2.1.union (hK j).1) (union_subset (seq j).2.2.2 (hK j).2)).2.1
    exact mem_iUnion.2 ⟨j + 1, this (subset_union_right (hj rfl))⟩

end Exhaustion

section Glue

variable {M : Type u} [PseudoEMetricSpace M]

/-- The open sets on which the `i`-th approximant lives: `V 1`, then `V (k+2) ∖ closure (V k)`. -/
def exhaustAnnulus (V : ℕ → Set M) : ℕ → Set M
  | 0 => V 1
  | k + 1 => V (k + 2) \ closure (V k)

/-- Auxiliary open sets `cutG ψ i`: `∅`, then the interior of `{ψ k = 1}` for `i = k + 1`. -/
def cutG (ψ : ℕ → M → ℝ) : ℕ → Set M
  | 0 => ∅
  | k + 1 => interior {y | ψ k y = 1}

/-- Compact set on which the `L¹` error of `u i` is controlled. -/
def cutZ (ψ : ℕ → M → ℝ) (i : ℕ) : Set M := tsupport (ψ i) \ cutG ψ i

/-- Compact set on which `∇ψ i` lives (part of `tsupport (ψ i)` where `ψ i` is not locally `1`). -/
def cutS (ψ : ℕ → M → ℝ) (i : ℕ) : Set M := tsupport (ψ i) \ cutG ψ (i + 1)

/-- The recursive gluing `W 0 = u 0`, `W (k+1) = ψ k W k + (1 - ψ k) u (k+1)`. -/
def glueSeq (ψ : ℕ → M → ℝ) (u : ℕ → M → ℝ) : ℕ → M → ℝ
  | 0 => u 0
  | k + 1 => fun x ↦ ψ k x * glueSeq ψ u k x + (1 - ψ k x) * u (k + 1) x

open Classical in
/-- The limit gluing: at `x`, `glueSeq` at the first index with `x ∈ V i`. -/
def glueLim (V : ℕ → Set M) (ψ : ℕ → M → ℝ) (u : ℕ → M → ℝ) : M → ℝ := fun x ↦
  glueSeq ψ u (if h : ∃ i, x ∈ V i then Nat.find h else 0) x

/-- Hypotheses of the countable gluing. -/
structure GlueData (V : ℕ → Set M) (ψ : ℕ → M → ℝ) (L : ℕ → ℝ≥0) : Prop where
  isOpen : ∀ i, IsOpen (V i)
  closure_subset : ∀ i, closure (V i) ⊆ V (i + 1)
  lip : ∀ i, LipschitzWith (L i) (ψ i)
  mem : ∀ i x, ψ i x ∈ Icc (0 : ℝ) 1
  one : ∀ i, ∀ᶠ x in 𝓝ˢ (closure (V i)), ψ i x = 1
  isCompact : ∀ i, IsCompact (tsupport (ψ i))
  tsupport_subset : ∀ i, tsupport (ψ i) ⊆ V (i + 1)

variable {V : ℕ → Set M} {ψ : ℕ → M → ℝ} {L : ℕ → ℝ≥0} {u : ℕ → M → ℝ}

theorem isOpen_cutG (ψ : ℕ → M → ℝ) (i : ℕ) : IsOpen (cutG ψ i) := by
  cases i with
  | zero => exact isOpen_empty
  | succ k => exact isOpen_interior

namespace GlueData

variable (hG : GlueData V ψ L)
include hG

theorem V_subset_succ (i : ℕ) : V i ⊆ V (i + 1) := subset_closure.trans (hG.closure_subset i)

theorem V_mono : Monotone V := monotone_nat_of_le_succ hG.V_subset_succ

theorem closure_subset_tsupport (i : ℕ) : closure (V i) ⊆ tsupport (ψ i) := fun x hx ↦
  subset_tsupport _ (Function.mem_support.2
    (by rw [(eventually_nhdsSet_iff_forall.1 (hG.one i) x hx).self_of_nhds]; exact one_ne_zero))

theorem eventually_one_of_mem_closure {i : ℕ} {x : M} (hx : x ∈ closure (V i)) :
    ∀ᶠ y in 𝓝 x, ψ i y = 1 := eventually_nhdsSet_iff_forall.1 (hG.one i) x hx

theorem closure_subset_cutG (i : ℕ) : closure (V i) ⊆ cutG ψ (i + 1) := by
  intro x hx
  exact mem_interior_iff_mem_nhds.2 (hG.eventually_one_of_mem_closure hx)

theorem cutG_subset (i : ℕ) : cutG ψ i ⊆ V i := by
  cases i with
  | zero => exact empty_subset _
  | succ k =>
    refine interior_subset.trans fun x hx ↦ hG.tsupport_subset k (subset_tsupport _ ?_)
    refine Function.mem_support.2 ?_
    rw [show ψ k x = 1 from hx]; exact one_ne_zero

theorem cutG_subset_succ (i : ℕ) : cutG ψ i ⊆ cutG ψ (i + 1) :=
  (hG.cutG_subset i).trans (subset_closure.trans (hG.closure_subset_cutG i))

theorem isCompact_cutZ (i : ℕ) : IsCompact (cutZ ψ i) :=
  (hG.isCompact i).diff (isOpen_cutG ψ i)

theorem isCompact_cutS (i : ℕ) : IsCompact (cutS ψ i) :=
  (hG.isCompact i).diff (isOpen_cutG ψ (i + 1))

theorem cutZ_subset_annulus (i : ℕ) : cutZ ψ i ⊆ exhaustAnnulus V i := by
  cases i with
  | zero => exact fun x hx ↦ hG.tsupport_subset 0 hx.1
  | succ k =>
    exact fun x hx ↦ ⟨hG.tsupport_subset _ hx.1, fun h ↦ hx.2 (hG.closure_subset_cutG k h)⟩

theorem cutS_subset_cutZ (i : ℕ) : cutS ψ i ⊆ cutZ ψ i := fun x hx ↦
  ⟨hx.1, fun h ↦ hx.2 (hG.cutG_subset_succ i h)⟩

theorem cutS_subset_cutZ_succ (i : ℕ) : cutS ψ i ⊆ cutZ ψ (i + 1) := fun x hx ↦
  ⟨hG.closure_subset_tsupport (i + 1) (subset_closure (hG.tsupport_subset i hx.1)), hx.2⟩

theorem glueSeq_succ_eq {k : ℕ} {x : M} (hx : x ∈ V k) : glueSeq ψ u (k + 1) x = glueSeq ψ u k x := by
  have : ψ k x = 1 := (eventually_nhdsSet_iff_forall.1 (hG.one k) x (subset_closure hx)).self_of_nhds
  simp [glueSeq, this]

theorem glueSeq_eq_of_le {j i : ℕ} (hji : j ≤ i) {x : M} (hx : x ∈ V j) :
    glueSeq ψ u i x = glueSeq ψ u j x := by
  induction i, hji using Nat.le_induction with
  | base => rfl
  | succ i hji ih => rw [hG.glueSeq_succ_eq (hG.V_mono hji hx), ih]

theorem glueLim_eq {j : ℕ} {x : M} (hx : x ∈ V j) : glueLim V ψ u x = glueSeq ψ u j x := by
  classical
  have h : ∃ i, x ∈ V i := ⟨j, hx⟩
  simp only [glueLim, dif_pos h]
  have h1 : Nat.find h ≤ j := Nat.find_min' h hx
  have h2 : x ∈ V (Nat.find h) := Nat.find_spec h
  exact (hG.glueSeq_eq_of_le h1 h2).symm

theorem glueLim_eventuallyEq {j : ℕ} {x : M} (hx : x ∈ V (j + 1)) (hj : j = 0 ∨ x ∉ V j) :
    glueLim V ψ u =ᶠ[𝓝 x] fun y ↦ ψ j y * u j y + (1 - ψ j y) * u (j + 1) y := by
  have h1 : glueLim V ψ u =ᶠ[𝓝 x] glueSeq ψ u (j + 1) :=
    eventuallyEq_of_mem ((hG.isOpen _).mem_nhds hx) fun y hy ↦ hG.glueLim_eq hy
  have h2 : glueSeq ψ u j =ᶠ[𝓝 x] u j := by
    rcases j with _ | k
    · exact Eventually.of_forall fun _ ↦ rfl
    · have hj' : x ∉ V (k + 1) := hj.resolve_left (by omega)
      have : x ∉ tsupport (ψ k) := fun h ↦ hj' (hG.tsupport_subset k h)
      have h0 : ψ k =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 this
      filter_upwards [h0] with y hy
      simp [glueSeq, hy]
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1]
  simp only [glueSeq, hy2]

theorem exists_reg {x : M} (hx : ∃ i, x ∈ V i) :
    ∃ j, x ∈ V (j + 1) ∧ (j = 0 ∨ x ∉ V j) := by
  classical
  have h2 : x ∈ V (Nat.find hx) := Nat.find_spec hx
  rcases hi : Nat.find hx with _ | j
  · exact ⟨0, hG.V_subset_succ 0 (hi ▸ h2), Or.inl rfl⟩
  · refine ⟨j, hi ▸ h2, Or.inr fun h ↦ ?_⟩
    have := Nat.find_min' hx h
    omega

end GlueData

end Glue

end RicciGeometry
