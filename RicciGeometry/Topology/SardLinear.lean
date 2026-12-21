module

public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Linear-algebra and measure helpers for the Sard theorems

Auxiliary results for `RicciGeometry.Topology.SardCodimOne`:

* `exists_equivProd_fst_eq` — a nonzero functional `φ` on a finite-dimensional space `V` is the
  first coordinate of a continuous linear isomorphism `V ≃L ℝ × W` (any `W` of dimension
  `dim V - 1`);
* `isOpen_setOf_surjective` — surjective continuous linear maps between finite-dimensional spaces
  form an open set;
* `measure_preimage_eq_zero_of_equiv` — continuous linear isomorphisms preserve additive-Haar-null
  sets (between different spaces);
* `measure_eq_zero_of_dimH_lt_finrank` — a set of Hausdorff dimension `< dim F` is null for every
  additive Haar measure on `F`;
* `measure_image_eq_zero_of_locally` — countable localization of image-nullity.
-/

@[expose] public section

namespace RicciGeometry

open Set MeasureTheory Filter Module
open scoped Topology ENNReal NNReal

section Linear

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A nonzero functional is the first coordinate of a linear isomorphism `V ≃L ℝ × W`. -/
theorem exists_equivProd_fst_eq (φ : V →L[ℝ] ℝ) (hφ : φ ≠ 0)
    (hdim : finrank ℝ V = finrank ℝ W + 1) :
    ∃ Φ : V ≃L[ℝ] ℝ × W, ∀ v, (Φ v).1 = φ v := by
  obtain ⟨q, hq⟩ := exists_isCompl (LinearMap.ker (φ : V →ₗ[ℝ] ℝ))
  have hrange : LinearMap.range (φ : V →ₗ[ℝ] ℝ) = ⊤ := by
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hφ
    rw [eq_top_iff]
    intro t _
    exact ⟨(t / φ v) • v, by simp [hv]⟩
  have hker : finrank ℝ (LinearMap.ker (φ : V →ₗ[ℝ] ℝ)) = finrank ℝ W := by
    have := LinearMap.finrank_range_add_finrank_ker (φ : V →ₗ[ℝ] ℝ)
    rw [hrange, finrank_top, Module.finrank_self] at this
    omega
  let e : LinearMap.ker (φ : V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ hker
  let g : V →ₗ[ℝ] W := e.toLinearMap ∘ₗ Submodule.projectionOnto _ q hq
  have hg : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_projectionOnto, Submodule.map_top,
      LinearEquiv.range]
  have hgk : LinearMap.ker g = q := by
    rw [LinearEquiv.ker_comp, Submodule.ker_projectionOnto]
  let L : V ≃ₗ[ℝ] ℝ × W :=
    LinearMap.equivProdOfSurjectiveOfIsCompl (φ : V →ₗ[ℝ] ℝ) g hrange hg (hgk ▸ hq)
  refine ⟨L.toContinuousLinearEquiv, fun v => ?_⟩
  simp [L, LinearMap.equivProdOfSurjectiveOfIsCompl_apply]

end Linear

section Surjective

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- Surjective continuous linear maps between finite-dimensional spaces form an open set. -/
theorem isOpen_setOf_surjective :
    IsOpen {L : E →L[ℝ] F | Function.Surjective L} := by
  rw [isOpen_iff_mem_nhds]
  intro L hL
  obtain ⟨R, hR⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective L
    (LinearMap.range_eq_top.2 hL)
  let O : (E →L[ℝ] F) → F →L[ℝ] F := fun L' => L'.comp R
  have hO : Continuous O := (ContinuousLinearMap.compL ℝ F E F).flip R |>.continuous
  have hunit : IsOpen (O ⁻¹' {x | IsUnit x}) := Units.isOpen.preimage hO
  have hmem : L ∈ O ⁻¹' {x | IsUnit x} := by
    show IsUnit (L.comp R)
    rw [hR]
    exact isUnit_one
  refine Filter.mem_of_superset (hunit.mem_nhds hmem) ?_
  rintro L' ⟨u, hu⟩ y
  refine ⟨R (((u⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) y), ?_⟩
  have h1 : (L'.comp R) (((u⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) y) = y := by
    change O L' _ = y
    rw [← hu]
    change ((u * u⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) y = y
    simp
  simpa using h1

end Surjective

section Measure

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

omit [FiniteDimensional ℝ F] in
/-- A continuous linear isomorphism pulls additive-Haar-null sets back to null sets. -/
theorem measure_preimage_eq_zero_of_equiv (μ : Measure F) [μ.IsAddHaarMeasure]
    (ν : Measure G) [ν.IsAddHaarMeasure] (e : F ≃L[ℝ] G) {A : Set G} (hA : ν A = 0) :
    μ (e ⁻¹' A) = 0 := by
  have hac : Measure.map e μ ≪ ν := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h := hac hA
  have hmap : Measure.map e μ A = μ (e ⁻¹' A) :=
    e.toHomeomorph.toMeasurableEquiv.map_apply A
  rw [hmap] at h
  exact h

/-- A set of Hausdorff dimension smaller than `dim F` is null for any additive Haar measure. -/
theorem measure_eq_zero_of_dimH_lt_finrank (μ : Measure F) [μ.IsAddHaarMeasure] {s : Set F}
    (hs : dimH s < finrank ℝ F) : μ s = 0 := by
  set d := finrank ℝ F
  let e : F ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have h1 : dimH (e '' s) < ((Fintype.card (Fin d) : ℝ≥0) : ℝ≥0∞) := by
    rw [ContinuousLinearEquiv.dimH_image]
    simpa using hs
  have hac : (volume : Measure (Fin d → ℝ)) ≪ μH[((Fintype.card (Fin d) : ℝ≥0) : ℝ)] := by
    rw [NNReal.coe_natCast, hausdorffMeasure_pi_real]
  have h2 : (volume : Measure (Fin d → ℝ)) (e '' s) = 0 := measure_zero_of_dimH_lt hac h1
  have h3 := measure_preimage_eq_zero_of_equiv μ volume e h2
  rwa [Set.preimage_image_eq _ e.injective] at h3

end Measure

/-- Countable localization: if every point of `s` has a neighbourhood `t` with
`μ (f '' (s ∩ t)) = 0`, then `μ (f '' s) = 0`. -/
theorem measure_image_eq_zero_of_locally {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y] (μ : Measure Y) (f : X → Y) (s : Set X)
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, μ (f '' (s ∩ t)) = 0) : μ (f '' s) = 0 := by
  choose! t ht hnull using h
  obtain ⟨T, hTs, hTc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => s ∩ t x) (s := s) (fun x hx => inter_mem_nhdsWithin s (ht x hx))
  refine measure_mono_null (t := ⋃ x ∈ T, f '' (s ∩ t x)) ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcover hy)
    exact mem_iUnion₂.2 ⟨x, hx, mem_image_of_mem f hyx⟩
  · exact (measure_biUnion_null_iff hTc).2 fun x hx => hnull x (hTs hx)

end RicciGeometry
