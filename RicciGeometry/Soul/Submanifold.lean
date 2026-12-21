module

public import RicciGeometry.Soul.Defs

/-!
# Embedded submanifolds as subsets (soul theorem, Lecture 13, pp. 74-78)

* `IsLocalParam`, `IsEmbeddedSubmanifold` -- smooth embedded `k`-submanifold without boundary of `M`,
  given as a subset with local parametrizations;
* `submanifoldTangent` -- `T_p N` as a subset of `T_p M = 𝔼 n`;
* `setDim`, `relInt`, `relBd` -- `dim C`, `ri C`, `bd C` of a subset;
* `le_of_isEmbeddedSubmanifold`, `setDim_le`, `exists_of_setDim`, `le_setDim`, `setDim_mono`,
  `isEmbeddedSubmanifold_singleton`.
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

/-- Local parametrization of `N` near a point. -/
def IsLocalParam (k : ℕ) (N U : Set M) (W : Set (𝔼 k)) (φ : (𝔼 k) → M) : Prop :=
  IsOpen U ∧ IsOpen W ∧ ContMDiffOn 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ W ∧
    (∀ w ∈ W, Injective (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w)) ∧
    φ '' W = N ∩ U ∧ IsEmbedding (W.domRestrict φ)

/-- Smooth embedded `k`-submanifold without boundary. -/
def IsEmbeddedSubmanifold (k : ℕ) (N : Set M) : Prop :=
  ∀ p ∈ N, ∃ (U : Set M) (W : Set (𝔼 k)) (φ : (𝔼 k) → M),
    IsLocalParam (n := n) k N U W φ ∧ p ∈ U

/-- `T_pN`. -/
def submanifoldTangent (k : ℕ) (N : Set M) (p : M) : Set (𝔼 n) :=
  {v | ∃ (U : Set M) (W : Set (𝔼 k)) (φ : (𝔼 k) → M), IsLocalParam (n := n) k N U W φ ∧
    ∃ w ∈ W, φ w = p ∧ ∃ ξ : 𝔼 k, mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w ξ = v}

/-- `dim C`. -/
def setDim (C : Set M) : ℕ :=
  sSup {k | ∃ Q ⊆ C, Q.Nonempty ∧ IsEmbeddedSubmanifold (n := n) k Q}

/-- `ri C = N`. -/
def relInt (C : Set M) : Set M :=
  ⋃₀ {Q | Q ⊆ C ∧ IsEmbeddedSubmanifold (n := n) (setDim (n := n) C) Q}

/-- `bd C = C \ N`. -/
def relBd (C : Set M) : Set M := C \ relInt (n := n) C

theorem relInt_subset (C : Set M) : relInt (n := n) C ⊆ C :=
  fun _ hx ↦ by obtain ⟨Q, ⟨hQ, -⟩, hxQ⟩ := hx; exact hQ hxQ

theorem relBd_subset (C : Set M) : relBd (n := n) C ⊆ C := sdiff_subset

/-- `dim ≤ n` (supporting). -/
theorem le_of_isEmbeddedSubmanifold [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] {k : ℕ} {Q : Set M}
    (hQ : Q.Nonempty) (h : IsEmbeddedSubmanifold (n := n) k Q) : k ≤ n := by
  obtain ⟨p, hp⟩ := hQ
  obtain ⟨U, W, φ, ⟨-, -, -, hinj, himg, -⟩, hpU⟩ := h p hp
  have hmem : p ∈ φ '' W := himg ▸ ⟨hp, hpU⟩
  obtain ⟨w, hwW, -⟩ := hmem
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (f := (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w : (𝔼 k) →L[ℝ] (𝔼 n)).toLinearMap) (hinj w hwW)
  have h2 : Module.finrank ℝ (𝔼 k) ≤ Module.finrank ℝ (𝔼 n) := h1
  simpa using h2

/-- A singleton is a `0`-dimensional embedded submanifold. -/
theorem isEmbeddedSubmanifold_singleton (p : M) :
    IsEmbeddedSubmanifold (n := n) 0 ({p} : Set M) := by
  intro q hq
  refine ⟨univ, univ, fun _ ↦ p, ⟨isOpen_univ, isOpen_univ, contMDiffOn_const, ?_, ?_, ?_⟩, mem_univ _⟩
  · intro w _ ξ η _
    exact Subsingleton.elim (α := 𝔼 0) ξ η
  · ext x
    simp
  · exact IsEmbedding.of_subsingleton _

/-- The family of dimensions of nonempty embedded submanifolds inside a set is bounded by `n`. -/
theorem bddAbove_setDim_family [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] (C : Set M) :
    BddAbove {k | ∃ Q ⊆ C, Q.Nonempty ∧ IsEmbeddedSubmanifold (n := n) k Q} :=
  ⟨n, fun _ ⟨_, _, hQ, h⟩ ↦ le_of_isEmbeddedSubmanifold hQ h⟩

/-- `dim C ≤ n`. -/
theorem setDim_le [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] (C : Set M) : setDim (n := n) C ≤ n :=
  csSup_le' fun _ ⟨_, _, hQ, h⟩ ↦ le_of_isEmbeddedSubmanifold hQ h

/-- A nonempty set contains a nonempty embedded submanifold of dimension `setDim C`. -/
theorem exists_of_setDim [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] {C : Set M} (hC : C.Nonempty) :
    ∃ Q ⊆ C, Q.Nonempty ∧ IsEmbeddedSubmanifold (n := n) (setDim (n := n) C) Q := by
  obtain ⟨c, hc⟩ := hC
  have hne : {k | ∃ Q ⊆ C, Q.Nonempty ∧ IsEmbeddedSubmanifold (n := n) k Q}.Nonempty :=
    ⟨0, {c}, singleton_subset_iff.2 hc, singleton_nonempty c, isEmbeddedSubmanifold_singleton c⟩
  exact Nat.sSup_mem hne (bddAbove_setDim_family C)

/-- A nonempty embedded `k`-submanifold inside `C` has `k ≤ dim C`. -/
theorem le_setDim [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] {C Q : Set M} {k : ℕ} (hQC : Q ⊆ C)
    (hQ : Q.Nonempty) (h : IsEmbeddedSubmanifold (n := n) k Q) : k ≤ setDim (n := n) C :=
  le_csSup (bddAbove_setDim_family C) ⟨Q, hQC, hQ, h⟩

/-- `dim` is monotone on nonempty sets. -/
theorem setDim_mono [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] {C D : Set M} (hC : C.Nonempty)
    (hCD : C ⊆ D) : setDim (n := n) C ≤ setDim (n := n) D := by
  obtain ⟨Q, hQC, hQ, h⟩ := exists_of_setDim (n := n) hC
  exact le_setDim (hQC.trans hCD) hQ h

/-- `ri C` is a union of embedded `dim C`-submanifolds contained in `C`. -/
theorem subset_relInt_of_isEmbeddedSubmanifold {C Q : Set M} (hQC : Q ⊆ C)
    (h : IsEmbeddedSubmanifold (n := n) (setDim (n := n) C) Q) : Q ⊆ relInt (n := n) C :=
  fun _ hx ↦ ⟨Q, ⟨hQC, h⟩, hx⟩

/-- In the chart at `φ w`, a `C^∞` map `φ : 𝔼 k → M` is `C^∞` at `w` and its Fréchet derivative is
`mfderiv φ w` (the chart at the base point has identity differential). -/
theorem hasFDerivAt_extChartAt_comp {k : ℕ} {φ : (𝔼 k) → M} {w : 𝔼 k}
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w) :
    ContDiffAt ℝ ∞ (⇑(extChartAt 𝓘(ℝ, 𝔼 n) (φ w)) ∘ φ) w ∧
      HasFDerivAt (⇑(extChartAt 𝓘(ℝ, 𝔼 n) (φ w)) ∘ φ)
        (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w : (𝔼 k) →L[ℝ] (𝔼 n)) w := by
  refine ⟨((contMDiffAt_extChartAt' (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) (x := φ w)
    (mem_chart_source _ _)).comp w hφ).contDiffAt, ?_⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w := hφ.mdifferentiableAt (by simp)
  have h1 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) (x := φ w)
    (mem_chart_source _ _)).hasMFDerivAt.comp w hmd.hasMFDerivAt
  rw [mfderiv_extChartAt_self] at h1
  exact h1.hasFDerivAt

end RicciGeometry
