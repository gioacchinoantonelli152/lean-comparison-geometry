module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth functions are dense in `C(M, ℝ)` (heat-kernel construction)

On a compact `C^∞` manifold modelled on `𝔼 n`, the smooth functions form a subalgebra of
`C(M, ℝ)` (`heatL2SmoothAlg`) separating points (smooth bump functions), hence dense
(Stone-Weierstrass).
-/

@[expose] public section

noncomputable section

open Set Manifold Filter
open scoped Manifold ContDiff Topology

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

/-- The subalgebra of smooth functions in `C(M, ℝ)`. -/
def heatL2SmoothAlg (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] : Subalgebra ℝ C(M, ℝ) where
  carrier := {f | ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f}
  mul_mem' := fun {a b} (ha : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ a) (hb : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ b) ↦
    show ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (⇑a * ⇑b) from ha.mul hb
  add_mem' := fun {a b} (ha : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ a) (hb : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ b) ↦
    show ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (⇑a + ⇑b) from ha.add hb
  algebraMap_mem' := fun _ ↦ contMDiff_const

theorem mem_heatL2SmoothAlg {f : C(M, ℝ)} :
    f ∈ heatL2SmoothAlg n M ↔ ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f := Iff.rfl

theorem heatL2SmoothAlg_separatesPoints [T2Space M] :
    (heatL2SmoothAlg n M).SeparatesPoints := by
  intro x y hxy
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, 𝔼 n)) x).mem_iff.1
    (isOpen_compl_singleton.mem_nhds (show x ∈ ({y}ᶜ : Set M) from hxy))
  have hy : b y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hb h rfl
  refine ⟨b, ⟨⟨b, b.continuous⟩, b.contMDiff, rfl⟩, ?_⟩
  rw [b.eq_one, hy]; exact one_ne_zero

/-- **Smooth functions are uniformly dense in `C(M, ℝ)`** on a closed manifold. -/
theorem heatL2SmoothAlg_dense [T2Space M] [CompactSpace M] :
    Dense ((heatL2SmoothAlg n M : Subalgebra ℝ C(M, ℝ)) : Set C(M, ℝ)) := by
  rw [dense_iff_closure_eq]
  exact congrArg (fun s : Subalgebra ℝ C(M, ℝ) ↦ (s : Set C(M, ℝ)))
    (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
      heatL2SmoothAlg_separatesPoints)

end RicciGeometry
