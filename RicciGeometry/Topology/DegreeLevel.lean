module

public import RicciGeometry.Topology.DegreeChart
public import RicciGeometry.Topology.ParityArcs
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The level set along a segment is a compact arc-manifold

For `u : M → ℝⁿ` smooth on an open `U` and `a v z : ℝⁿ`, `levelSet u U a v z` is the set of
`(t, x)` with `t ∈ [0, 1]`, `x ∈ U` and `u x - (a + t • v) = z`. If every point of the level set
is regular for `(t, x) ↦ u x - (a + t • v)`, and `x` is a regular point of `u` whenever `t ∈ {0, 1}`,
then every point has an arc parametrization:

* `exists_param_interior` — at `t ∈ (0, 1)`, an open arc (implicit function theorem; the kernel of
  the derivative is a line);
* `exists_param_boundary` — at `t ∈ {0, 1}`, a half-open arc which is a graph over `t`
  (inverse function theorem for `u`).
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

open Set Filter Function Module
open scoped Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]

/-- The level set `{(t, x) | t ∈ [0, 1], x ∈ U, u x - (a + t • v) = z}`. -/
def levelSet (u : M → 𝔼 n) (U : Set M) (a v z : 𝔼 n) : Set (ℝ × M) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ U ∧ u p.2 - (a + p.1 • v) = z}

/-- The parametrization conditions for an arc of the level set. -/
def IsLevelParam (L : Set (ℝ × M)) (I : Set ℝ) (γ : ℝ → ℝ × M) : Prop :=
  ContinuousOn γ I ∧ InjOn γ I ∧ MapsTo γ I L ∧
    ∀ V : Set ℝ, IsOpen V → ∃ O : Set (ℝ × M), IsOpen O ∧ γ '' (V ∩ I) = L ∩ O

/-- Lifting a parametrization to the subtype. -/
theorem exists_arcChart_of_isLevelParam {L : Set (ℝ × M)} {I : Set ℝ} {γ₀ : ℝ → ℝ × M}
    (hγ : IsLevelParam L I γ₀) (q : L) :
    ∃ γ : ℝ → L, IsArcChart γ I ∧ ∀ θ ∈ I, (γ θ : ℝ × M) = γ₀ θ := by
  classical
  let γ : ℝ → L := fun θ => if h : γ₀ θ ∈ L then ⟨γ₀ θ, h⟩ else q
  have hval : ∀ θ ∈ I, (γ θ : ℝ × M) = γ₀ θ := fun θ hθ => by
    simp [γ, hγ.2.2.1 hθ]
  refine ⟨γ, ⟨?_, ?_, ?_⟩, hval⟩
  · intro θ hθ
    rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
    exact (hγ.1 θ hθ).congr (fun θ' hθ' => hval θ' hθ') (hval θ hθ)
  · intro θ₁ h₁ θ₂ h₂ he
    exact hγ.2.1 h₁ h₂ (by rw [← hval θ₁ h₁, ← hval θ₂ h₂, he])
  · intro V hV
    obtain ⟨O, hO, hOeq⟩ := hγ.2.2.2 V hV
    convert hO.preimage continuous_subtype_val using 1
    ext q'
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have : γ₀ θ ∈ γ₀ '' (V ∩ I) := ⟨θ, hθ, rfl⟩
      rw [hOeq] at this
      simpa [hval θ hθ.2] using this.2
    · intro hq'
      have : (q' : ℝ × M) ∈ L ∩ O := ⟨q'.2, hq'⟩
      rw [← hOeq] at this
      obtain ⟨θ, hθ, he⟩ := this
      exact ⟨θ, hθ, Subtype.ext (by rw [hval θ hθ.2, he])⟩

end RicciGeometry
