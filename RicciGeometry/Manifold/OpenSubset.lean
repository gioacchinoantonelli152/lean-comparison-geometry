module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Open subsets of manifolds: charts, tangent maps and sections

For an open subset `U : TopologicalSpace.Opens M` of a manifold `M`, Mathlib provides the charted
space structure (charts are the restrictions `(chartAt H x.1).subtypeRestr _`), the `IsManifold`
instance and the transfer of smoothness of plain functions (`contMDiffAt_subtype_iff`). This file
adds the comparison of the *tangent* data of `U` and `M`:

* extended charts of `U` are the extended charts of `M` composed with `Subtype.val`
  (`extChartAt_coe`, `val_comp_extChartAt_symm_eqOn`);
* tangent coordinate changes and tangent-bundle trivializations of `U` agree with those of `M`
  on the chart domains (`tangentCoordChange_eq`, `continuousLinearMapAt_trivializationAt_eq`,
  `symmL_trivializationAt_eq`, `trivializationAt_apply_snd_eq`);
* the inclusion `Subtype.val : U → M` has derivative the identity (`mfderiv_subtypeVal`), under
  the definitional identification `TangentSpace I x = E = TangentSpace I x.1`;
* smoothness and differentiability of a vector field (a section of the tangent bundle) restricted
  to `U` agree with those of the vector field on `M` (`contMDiffAt_restrict_section_iff`,
  `mdifferentiableAt_restrict_section_iff`);
* topological facts used to restrict to a connected component (`componentOpens`).

All statements abuse the definitional equality `TangentSpace I x = E`, exactly as Mathlib's
tangent-bundle API does.
-/

@[expose] public section

open Set Filter Bundle TopologicalSpace
open scoped Manifold Topology ContDiff

namespace RicciGeometry

namespace OpenSubset

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {U : Opens M}

/-- The extended chart of `U` at `x` is the extended chart of `M` at `x.1`, read through
`Subtype.val`. -/
theorem extChartAt_coe (x y : U) : extChartAt I x y = extChartAt I (x : M) (y : M) := rfl

/-- The source of the extended chart of `U` at `x`. -/
theorem extChartAt_source (x : U) :
    (extChartAt I x).source = Subtype.val ⁻¹' (extChartAt I (x : M)).source := by
  rw [_root_.extChartAt_source, _root_.extChartAt_source, Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source]

/-- The target of the extended chart of `U` at `x` is contained in that of `M` at `x.1`. -/
theorem extChartAt_target_subset (x : U) :
    (extChartAt I x).target ⊆ (extChartAt I (x : M)).target := by
  rw [_root_.extChartAt_target, _root_.extChartAt_target]
  exact inter_subset_inter_left _ (preimage_mono
    ((chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩))

/-- On the target of the extended chart of `U` at `x`, the inverse extended chart of `U`
followed by the inclusion is the inverse extended chart of `M` at `x.1`. -/
theorem val_comp_extChartAt_symm_eqOn (x : U) :
    EqOn (Subtype.val ∘ (extChartAt I x).symm) (extChartAt I (x : M)).symm
      (extChartAt I x).target := by
  intro w hw
  rw [_root_.extChartAt_target] at hw
  exact (chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hw.1

/-- The inclusion, written in extended charts, is the identity near the base point. -/
theorem writtenInExtChartAt_subtypeVal_eqOn (x : U) :
    EqOn (writtenInExtChartAt I I x (Subtype.val : U → M)) id (extChartAt I x).target := by
  intro w hw
  simp only [writtenInExtChartAt, Function.comp_apply, id]
  rw [← Function.comp_apply (f := Subtype.val), val_comp_extChartAt_symm_eqOn x hw]
  exact (extChartAt I (x : M)).right_inv (extChartAt_target_subset x hw)

/-- Differentiability of functions transfers along the inclusion of an open subset. -/
theorem mdifferentiableAt_subtype_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'} {x : U} :
    MDifferentiableAt I I' (fun y : U ↦ f y) x ↔ MDifferentiableAt I I' f x :=
  (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val _ _).symm

/-- The inclusion of an open subset is differentiable. -/
theorem mdifferentiable_subtypeVal : MDifferentiable I I (Subtype.val : U → M) :=
  fun _ ↦ mdifferentiableAt_subtype_iff.mpr mdifferentiableAt_id

/-- The inclusion `U → M` has derivative the identity at every point, under the definitional
identification of `TangentSpace I x` and `TangentSpace I x.1` with `E`. -/
theorem hasMFDerivAt_subtypeVal (x : U) :
    HasMFDerivAt I I (Subtype.val : U → M) x (ContinuousLinearMap.id 𝕜 E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hp : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  exact (hasFDerivWithinAt_id (𝕜 := 𝕜) _ _).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hp)
      (writtenInExtChartAt_subtypeVal_eqOn x)) (writtenInExtChartAt_subtypeVal_eqOn x hp)

/-- The derivative of the inclusion `U → M` is the identity. -/
theorem mfderiv_subtypeVal (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id 𝕜 E :=
  (hasMFDerivAt_subtypeVal x).mfderiv

@[simp]
theorem mfderiv_subtypeVal_apply (x : U) (v : TangentSpace I x) :
    mfderiv I I (Subtype.val : U → M) x v = v := by
  rw [mfderiv_subtypeVal]; rfl

/-- Chain rule along the inclusion: the derivative of `f ∘ Subtype.val` at `x` is the derivative
of `f` at `x.1`. -/
theorem mfderiv_comp_subtypeVal {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'} (x : U)
    (hf : MDifferentiableAt I I' f x) :
    mfderiv I I' (fun y : U ↦ f y) x = mfderiv I I' f x := by
  have := (hf.hasMFDerivAt.comp x (hasMFDerivAt_subtypeVal (I := I) x)).mfderiv
  exact this

/-- The restriction to `U` of a vector field on `M`, as a vector field on `U` (using the
definitional equality `TangentSpace I x = TangentSpace I x.1`). -/
def restrictSection (U : Opens M) (V : (y : M) → TangentSpace I y) : (y : U) → TangentSpace I y :=
  fun y ↦ V y

@[simp]
theorem restrictSection_apply (V : (y : M) → TangentSpace I y) (y : U) :
    restrictSection U V y = V y := rfl

variable [IsManifold I 1 M]

/-- Tangent coordinate changes of `U` are those of `M` at the underlying points. -/
theorem tangentCoordChange_eq {x y z : U} (hz : z ∈ (chartAt H x).source) :
    tangentCoordChange I x y z = tangentCoordChange I (x : M) (y : M) (z : M) := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  have hp : extChartAt I x z ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source (by rwa [_root_.extChartAt_source])
  have heq : EqOn (extChartAt I y ∘ (extChartAt I x).symm)
      (extChartAt I (y : M) ∘ (extChartAt I (x : M)).symm) (extChartAt I x).target := by
    intro w hw
    simp only [Function.comp_apply]
    rw [extChartAt_coe, ← Function.comp_apply (f := Subtype.val),
      val_comp_extChartAt_symm_eqOn x hw]
  exact (Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hp) heq).fderivWithin_eq
    (heq hp)

/-- The tangent-bundle trivialization of `U` at `x`, as a linear map at `z`, is that of `M`. -/
theorem continuousLinearMapAt_trivializationAt_eq {x z : U} (hz : z ∈ (chartAt H x).source) :
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 z =
      (trivializationAt E (TangentSpace I) (x : M)).continuousLinearMapAt 𝕜 (z : M) := by
  have hz' : (z : M) ∈ (chartAt H (x : M)).source := by
    rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hz
    exact hz
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hz,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hz']
  exact tangentCoordChange_eq (mem_chart_source H z)

/-- The inverse tangent-bundle trivialization of `U` at `x`, at `z`, is that of `M`. -/
theorem symmL_trivializationAt_eq {x z : U} (hz : z ∈ (chartAt H x).source) :
    (trivializationAt E (TangentSpace I) x).symmL 𝕜 z =
      (trivializationAt E (TangentSpace I) (x : M)).symmL 𝕜 (z : M) := by
  have hz' : (z : M) ∈ (chartAt H (x : M)).source := by
    rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hz
    exact hz
  rw [TangentBundle.symmL_trivializationAt_eq_core hz,
    TangentBundle.symmL_trivializationAt_eq_core hz']
  exact tangentCoordChange_eq hz

/-- The tangent-bundle trivialization of `U` at `x` agrees with that of `M` at `x.1`. -/
theorem trivializationAt_apply_snd_eq (x z : U) (v : TangentSpace I z) :
    (trivializationAt E (TangentSpace I) x ⟨z, v⟩).2 =
      (trivializationAt E (TangentSpace I) (x : M) ⟨(z : M), (v : TangentSpace I (z : M))⟩).2 := by
  rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
  exact congrArg (fun L : E →L[𝕜] E ↦ L v) (tangentCoordChange_eq (mem_chart_source H z))

/-- A vector field on `M`, restricted to `U`, is `C^n` at `x` (as a section of the tangent bundle
of `U`) iff it is `C^n` at `x.1` as a section of the tangent bundle of `M`. -/
theorem contMDiffAt_restrict_section_iff {n : ℕ∞ω} (V : (y : M) → TangentSpace I y) (x : U) :
    ContMDiffAt I I.tangent n
        (fun y : U ↦ (⟨y, restrictSection U V y⟩ : TangentBundle I U)) x ↔
      ContMDiffAt I I.tangent n (fun y : M ↦ (⟨y, V y⟩ : TangentBundle I M)) x := by
  rw [contMDiffAt_section_iff, contMDiffAt_section_iff, ← contMDiffAt_subtype_iff]
  have h (z : U) : (trivializationAt E (TangentSpace I) x ⟨z, restrictSection U V z⟩).2 =
      (trivializationAt E (TangentSpace I) (x : M) ⟨(z : M), V z⟩).2 :=
    trivializationAt_apply_snd_eq x z _
  exact Filter.EventuallyEq.contMDiffAt_iff (Filter.Eventually.of_forall (f := 𝓝 x) h)

/-- A vector field on `M`, restricted to `U`, is differentiable at `x` iff it is differentiable
at `x.1`. -/
theorem mdifferentiableAt_restrict_section_iff (V : (y : M) → TangentSpace I y) (x : U) :
    MDifferentiableAt I I.tangent
        (fun y : U ↦ (⟨y, restrictSection U V y⟩ : TangentBundle I U)) x ↔
      MDifferentiableAt I I.tangent (fun y : M ↦ (⟨y, V y⟩ : TangentBundle I M)) x := by
  rw [mdifferentiableAt_section, mdifferentiableAt_section, ← mdifferentiableAt_subtype_iff]
  have h (z : U) : (trivializationAt E (TangentSpace I) x ⟨z, restrictSection U V z⟩).2 =
      (trivializationAt E (TangentSpace I) (x : M) ⟨(z : M), V z⟩).2 :=
    trivializationAt_apply_snd_eq x z _
  exact Filter.EventuallyEq.mdifferentiableAt_iff (Filter.Eventually.of_forall (f := 𝓝 x) h)

end General

section Topology

variable (H : Type*) [TopologicalSpace H] [LocallyConnectedSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The connected component of a point of a manifold modelled on a locally connected space
(e.g. `EuclideanSpace ℝ (Fin n)`), as an open set: manifolds are locally connected
(`ChartedSpace.locallyConnectedSpace`), so connected components are open. -/
def componentOpens (x : M) : Opens M :=
  ⟨connectedComponent x,
    haveI := ChartedSpace.locallyConnectedSpace H M; isOpen_connectedComponent⟩

@[simp]
theorem coe_componentOpens (x : M) : (componentOpens H x : Set M) = connectedComponent x := rfl

theorem mem_componentOpens (x : M) : x ∈ componentOpens H x :=
  mem_connectedComponent

/-- The component is closed (as every connected component). -/
theorem isClosed_componentOpens (x : M) : IsClosed (componentOpens H x : Set M) :=
  isClosed_connectedComponent

/-- The component is a connected space. -/
instance (x : M) : ConnectedSpace (componentOpens H x) :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

/-- A connected component of a complete manifold (with a compatible pseudo-emetric) is complete,
being closed. -/
instance {X : Type*} [PseudoEMetricSpace X] [ChartedSpace H X] [CompleteSpace X] (x : X) :
    CompleteSpace (componentOpens H x) :=
  (isClosed_componentOpens H x).completeSpace_coe

end Topology

end OpenSubset

end RicciGeometry
