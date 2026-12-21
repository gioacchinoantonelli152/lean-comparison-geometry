module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# The cylinder `ℝ × M` as a smooth `(1 + n)`-manifold (CM-1a)

For a smooth `n`-manifold `M` (charted over `𝔼 n = EuclideanSpace ℝ (Fin n)`), the product `ℝ × M`
is a smooth manifold charted over `𝔼 (1 + n)`.  The charts are the product charts of `ℝ × M`
(charted over `ModelProd ℝ (𝔼 n)`) composed with the single global chart `cylLinear⁻¹`, where
`cylLinear n : 𝔼 (1 + n) ≃L[ℝ] ℝ × 𝔼 n` sends the first coordinate to the time `ℝ`.

The type synonym `Cyl M` carries the `𝔼 (1 + n)` charted structure, so that no instance diamond
arises with the product structure on `ℝ × M`.

* `cylLinear`, `cylModelChartedSpace` — the linear identification and the one-chart structure;
* `Cyl M` and its instances (`TopologicalSpace`, `ChartedSpace`, `T2Space`, `SigmaCompactSpace`,
  `Nonempty`);
* `cyl_extChartAt` — the chart formula;
* an instance `IsManifold 𝓘(ℝ, 𝔼 (1 + n)) ∞ (Cyl M)`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- `𝔼 (1 + n) ≃L ℝ × 𝔼 n` (first coordinate = time). -/
def cylLinear (n : ℕ) : (𝔼 (1 + n)) ≃L[ℝ] ℝ × 𝔼 n :=
  EuclideanSpace.finAddEquivProd.trans
    ((((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))).prodCongr
      (ContinuousLinearEquiv.refl ℝ (𝔼 n)))

/-- The model `ℝ × 𝔼 n` charted over `𝔼 (1 + n)` by the single global chart `cylLinear⁻¹`. -/
@[instance_reducible]
def cylModelChartedSpace (n : ℕ) : ChartedSpace (𝔼 (1 + n)) (ModelProd ℝ (𝔼 n)) :=
  (cylLinear n).symm.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
    (Homeomorph.toOpenPartialHomeomorph_source _)

/-- Type synonym for `ℝ × M`, carrying the `𝔼 (1 + n)` charts. -/
def Cyl (M : Type u) : Type u := ℝ × M

instance (M : Type u) [TopologicalSpace M] : TopologicalSpace (Cyl M) :=
  inferInstanceAs (TopologicalSpace (ℝ × M))

instance (M : Type u) [TopologicalSpace M] [T2Space M] : T2Space (Cyl M) :=
  inferInstanceAs (T2Space (ℝ × M))

instance (M : Type u) [TopologicalSpace M] [SigmaCompactSpace M] : SigmaCompactSpace (Cyl M) :=
  inferInstanceAs (SigmaCompactSpace (ℝ × M))

instance (M : Type u) [Nonempty M] : Nonempty (Cyl M) :=
  inferInstanceAs (Nonempty (ℝ × M))

instance {n : ℕ} (M : Type u) [TopologicalSpace M] [ChartedSpace (𝔼 n) M] :
    ChartedSpace (𝔼 (1 + n)) (Cyl M) :=
  letI := cylModelChartedSpace n
  ChartedSpace.comp (𝔼 (1 + n)) (ModelProd ℝ (𝔼 n)) (ℝ × M)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]

/-- The chart of the cylinder at `p` is `cylLinear⁻¹ ∘ (id × chart of M at p.2)`, as an
open partial homeomorph. -/
theorem cyl_chartAt (p : Cyl M) :
    chartAt (𝔼 (1 + n)) p =
      ((chartAt ℝ p.1).prod (chartAt (𝔼 n) p.2)).trans
        (cylLinear n).symm.toHomeomorph.toOpenPartialHomeomorph := rfl

/-- The chart formula: `extChartAt 𝓘(ℝ, 𝔼 (1 + n)) p = cylLinear⁻¹ ∘ (id × extChartAt 𝓘(ℝ, 𝔼 n) p.2)`
as functions. -/
theorem cyl_extChartAt (p : Cyl M) :
    ⇑(extChartAt 𝓘(ℝ, 𝔼 (1 + n)) p) =
      (cylLinear n).symm ∘ Prod.map id (extChartAt 𝓘(ℝ, 𝔼 n) p.2) := by
  rfl

/-- The charts of the cylinder are the product charts composed with the global chart. -/
theorem cyl_mem_atlas {e : OpenPartialHomeomorph (Cyl M) (𝔼 (1 + n))}
    (he : e ∈ atlas (𝔼 (1 + n)) (Cyl M)) :
    ∃ a ∈ atlas (ModelProd ℝ (𝔼 n)) (ℝ × M),
      e = a.trans (cylLinear n).symm.toHomeomorph.toOpenPartialHomeomorph := by
  obtain ⟨a, ha, c, hc, rfl⟩ := he
  have hc' : c = (cylLinear n).symm.toHomeomorph.toOpenPartialHomeomorph := hc
  exact ⟨a, ha, by rw [hc']⟩

/-- The cylinder over a smooth manifold is a smooth `(1 + n)`-manifold. -/
instance [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] : IsManifold 𝓘(ℝ, 𝔼 (1 + n)) ∞ (Cyl M) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  intro e e' he he'
  obtain ⟨a, ha, rfl⟩ := cyl_mem_atlas he
  obtain ⟨a', ha', rfl⟩ := cyl_mem_atlas he'
  have hmain : a.symm ≫ₕ a' ∈ contDiffGroupoid ∞
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) :=
    (contDiffGroupoid ∞ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n))).compatible ha ha'
  have h1 : ContDiffOn (E := ℝ × (𝔼 n)) (F := ℝ × (𝔼 n)) ℝ ∞ (⇑(a.symm ≫ₕ a') : ℝ × (𝔼 n) → ℝ × (𝔼 n))
      ((a.symm ≫ₕ a').source : Set (ℝ × (𝔼 n))) := by
    have := hmain.1
    rw [← modelWithCornersSelf_prod] at this
    simpa [contDiffPregroupoid] using this
  set L := cylLinear n
  have key : ContDiffOn (E := 𝔼 (1 + n)) (F := 𝔼 (1 + n)) ℝ ∞ (fun x => L.symm ((⇑(a.symm ≫ₕ a') : ℝ × (𝔼 n) → ℝ × (𝔼 n)) (L x)))
      (L ⁻¹' ((a.symm ≫ₕ a').source : Set (ℝ × (𝔼 n)))) :=
    L.symm.contDiff.comp_contDiffOn (h1.comp L.contDiff.contDiffOn (fun x hx => hx))
  refine key.congr_mono ?_ ?_
  · intro x _
    rfl
  · intro x hx
    exact ⟨hx.1.1.2, hx.1.2.1⟩

end RicciGeometry
