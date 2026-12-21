module

public import RicciGeometry.Manifold.OpenSubset
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# The Riemannian structure of an open subset

Let `M` be a manifold whose tangent bundle carries a Riemannian metric
(`[RiemannianBundle (fun x : M ↦ TangentSpace I x)]`), and let `U : Opens M`. The tangent space of
`U` at `x` is (definitionally) the model space `E`, as is the tangent space of `M` at `x.1`. We
endow the tangent bundle of `U` with the metric of `M` at the underlying point:

* `OpenSubset.riemannianMetric U`: the family `x ↦ g_{x.1}` of inner products on `T_x U`;
* the instance `RiemannianBundle (fun x : U ↦ TangentSpace I x)` built from it;
* `OpenSubset.inner_eq`: `⟪v, w⟫` at `x` in `U` equals `⟪v, w⟫` at `x.1` in `M` (by `rfl`);
* the instance `IsContMDiffRiemannianBundle I n E (fun x : U ↦ TangentSpace I x)` whenever the
  metric of `M` is `C^n` (in particular for `n = ∞`), because the tangent-bundle trivializations
  of `U` are those of `M` (see `RicciGeometry.Manifold.OpenSubset`).

The `RiemannianBundle` instance is genuine data (the metric of `M` read at `x.1`); there is no
default or fallback branch.
-/

@[expose] public section

open Set Filter Bundle TopologicalSpace ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace RicciGeometry

namespace OpenSubset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hM : RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The Riemannian metric of `M`, restricted to the open subset `U`: at `x : U` it is the inner
product of `M` at `x.1` (on `TangentSpace I x = E = TangentSpace I x.1`). -/
noncomputable def riemannianMetric (U : Opens M) :
    RiemannianMetric (fun x : U ↦ TangentSpace I x) where
  inner x := hM.g.inner (x : M)
  symm x := hM.g.symm (x : M)
  pos x := hM.g.pos (x : M)
  continuousAt x := hM.g.continuousAt (x : M)
  isVonNBounded x := hM.g.isVonNBounded (x : M)

/-- The tangent bundle of an open subset of a Riemannian manifold carries the restricted metric. -/
noncomputable instance instRiemannianBundle (U : Opens M) :
    RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
  ⟨riemannianMetric I U⟩

theorem riemannianMetric_inner (U : Opens M) (x : U) :
    (riemannianMetric I U).inner x = hM.g.inner (x : M) := rfl

/-- **Characterizing lemma.** The inner product on `T_x U` is the inner product on `T_{x.1} M`. -/
theorem inner_eq {U : Opens M} (x : U) (v w : TangentSpace I x) :
    inner ℝ v w = inner ℝ (v : TangentSpace I (x : M)) (w : TangentSpace I (x : M)) := rfl

/-- The norm on `T_x U` is the norm on `T_{x.1} M`. -/
theorem norm_eq {U : Opens M} (x : U) (v : TangentSpace I x) :
    ‖v‖ = ‖(v : TangentSpace I (x : M))‖ := by
  rw [norm_eq_sqrt_real_inner]

section Smooth

variable [IsManifold I 1 M]

omit hM in
/-- Bilinear forms on the tangent spaces of `U`, written in the tangent-bundle trivializations of
`U`, coincide with the same forms written in the trivializations of `M` (on the chart domain). -/
theorem inCoordinates_bilin_eq {U : Opens M} {x₀ x : U} (hx : x ∈ (chartAt H x₀).source)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ) (fun b : U ↦ TangentSpace I b →L[ℝ] ℝ)
        x₀ x x₀ x ϕ =
      inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ) (fun b : M ↦ TangentSpace I b →L[ℝ] ℝ)
        (x₀ : M) (x : M) (x₀ : M) (x : M)
        (id ϕ : TangentSpace I (x : M) →L[ℝ] TangentSpace I (x : M) →L[ℝ] ℝ) := by
  have hx' : (x : M) ∈ (chartAt H (x₀ : M)).source := by
    rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hx
    exact hx
  have hxb : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := hx
  have hxb' : (x : M) ∈ (trivializationAt E (TangentSpace I) (x₀ : M)).baseSet := hx'
  ext v w
  rw [inCoordinates_apply_eq₂ hxb hxb (mem_univ _), inCoordinates_apply_eq₂ hxb' hxb' (mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hxb, ← Trivialization.symmL_apply (R := ℝ) _ hxb,
    ← Trivialization.symmL_apply (R := ℝ) _ hxb', ← Trivialization.symmL_apply (R := ℝ) _ hxb',
    symmL_trivializationAt_eq hx]
  rfl

/-- If the metric of `M` is `C^n`, so is the restricted metric on `U`. -/
instance instIsContMDiffRiemannianBundle {n : ℕ∞ω} (U : Opens M)
    [hs : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] :
    IsContMDiffRiemannianBundle I n E (fun x : U ↦ TangentSpace I x) := by
  obtain ⟨g, hg, hinner⟩ := hs.exists_contMDiff
  refine ⟨fun x ↦ g (x : M), fun x₀ ↦ ?_, fun x v w ↦ hinner (x : M) v w⟩
  have hM0 := hg (x₀ : M)
  rw [contMDiffAt_hom_bundle] at hM0 ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  have h2 := (contMDiffAt_subtype_iff (U := U) (x := x₀)).mpr hM0.2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with x hx
  exact inCoordinates_bilin_eq hx (g x)

end Smooth

end OpenSubset

end RicciGeometry
