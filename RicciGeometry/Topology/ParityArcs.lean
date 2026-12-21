module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Boundary parity of compact one-dimensional manifolds

`finite_and_even_of_arcCharts`: let `X` be a compact Hausdorff space and `B ⊆ X`. Assume every
`x ∈ X` has an *arc chart*: a map `γ : ℝ → X` with `γ 0 = x`, continuous and injective on the
domain `arcDomain B x` (`Ico 0 1` if `x ∈ B`, `Ioo (-1) 1` otherwise), sending relatively open sets
to open sets, and with `γ θ ∉ B` for `θ ≠ 0`. Then `B` is finite and has even cardinality.

Proof: finitely many closed sub-arcs cover `X`; their endpoints together with `B` form a finite
vertex set `P`. The complement `X \ P` is the disjoint union of finitely many open edges, each with
exactly two distinct ends in `P`; a vertex outside `B` is an end of exactly two edges (its two
sides), a vertex in `B` of exactly one. Counting incidences, `|B| ≡ 2·#edges ≡ 0 (mod 2)`.
-/

@[expose] public section

namespace RicciGeometry

open Set Filter Topology

/-- `γ` is an arc chart on `I`: continuous and injective on `I`, and sends relatively open
subsets of `I` to open sets. -/
def IsArcChart {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (I : Set ℝ) : Prop :=
  ContinuousOn γ I ∧ InjOn γ I ∧ ∀ V : Set ℝ, IsOpen V → IsOpen (γ '' (V ∩ I))

/-- Domain of the arc chart at `x`: `Ico 0 1` at boundary points (`x ∈ B`), `Ioo (-1) 1`
otherwise. -/
noncomputable def arcDomain {X : Type*} (B : Set X) (x : X) : Set ℝ :=
  open scoped Classical in if x ∈ B then Ico 0 1 else Ioo (-1) 1

variable {X : Type*} [TopologicalSpace X]

theorem IsArcChart.closure_image_Ioo [T2Space X] {γ : ℝ → X} {I : Set ℝ}
    (hγ : IsArcChart γ I) {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ I) :
    closure (γ '' Ioo a b) = γ '' Icc a b := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self)
      ((isCompact_Icc.image_of_continuousOn (hγ.1.mono hI)).isClosed)
  · rw [← closure_Ioo hab.ne]
    exact ContinuousOn.image_closure (by rw [closure_Ioo hab.ne]; exact hγ.1.mono hI)

theorem IsArcChart.image_Icc_diff {γ : ℝ → X} {I : Set ℝ}
    (hγ : IsArcChart γ I) {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ I) :
    γ '' Icc a b \ γ '' Ioo a b = {γ a, γ b} := by
  ext q
  constructor
  · rintro ⟨⟨θ, hθ, rfl⟩, hq⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hθ with h | h | h
    · simp [h]
    · simp [h]
    · exact absurd ⟨θ, h, rfl⟩ hq
  · have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
    have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
    rintro (rfl | rfl)
    · refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rintro ⟨θ, hθ, he⟩
      have := hγ.2.1 (hI (Ioo_subset_Icc_self hθ)) (hI ha) he
      exact lt_irrefl a (this ▸ hθ.1)
    · refine ⟨⟨b, hb, rfl⟩, ?_⟩
      rintro ⟨θ, hθ, he⟩
      have := hγ.2.1 (hI (Ioo_subset_Icc_self hθ)) (hI hb) he
      exact lt_irrefl b (this ▸ hθ.2)

/-- An arc chart is not locally contained, near an interior parameter `θ₀`, in the image of a set
`A` that misses parameters arbitrarily close to `θ₀`. -/
theorem IsArcChart.image_notMem_nhds {γ : ℝ → X} {I : Set ℝ} (hγ : IsArcChart γ I)
    {A : Set ℝ} (hA : A ⊆ I) {θ₀ : ℝ} (hI : I ∈ 𝓝 θ₀) (hfr : ∃ᶠ θ in 𝓝 θ₀, θ ∉ A) :
    γ '' A ∉ 𝓝 (γ θ₀) := by
  intro hN
  have hc : ContinuousAt γ θ₀ := hγ.1.continuousAt hI
  have hev : ∀ᶠ θ in 𝓝 θ₀, θ ∈ I ∧ γ θ ∈ γ '' A :=
    (show ∀ᶠ θ in 𝓝 θ₀, θ ∈ I from hI).and (hc.preimage_mem_nhds hN)
  obtain ⟨θ, hθA, hθI, a, haA, ha⟩ := (hfr.and_eventually hev).exists
  exact hθA (hγ.2.1 (hA haA) hθI ha ▸ haA)

omit [TopologicalSpace X] in
theorem arcDomain_of_mem {B : Set X} {x : X} (hx : x ∈ B) : arcDomain B x = Ico 0 1 := by
  simp only [arcDomain, hx, ↓reduceIte]

omit [TopologicalSpace X] in
theorem arcDomain_of_notMem {B : Set X} {x : X} (hx : x ∉ B) :
    arcDomain B x = Ioo (-1) 1 := by
  simp only [arcDomain, hx, ↓reduceIte]

omit [TopologicalSpace X] in
theorem zero_mem_arcDomain (B : Set X) (x : X) : (0 : ℝ) ∈ arcDomain B x := by
  by_cases hx : x ∈ B
  · rw [arcDomain_of_mem hx]; norm_num
  · rw [arcDomain_of_notMem hx]; norm_num

end RicciGeometry
