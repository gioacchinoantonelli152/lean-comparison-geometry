module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Gluing local continuous representatives (heat-kernel construction)

On a compact space with an open-positive measure, a function which is locally a.e. equal to a
function continuous near the point is a.e. equal to a continuous function.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace RicciGeometry

/-- **Gluing.** If every point has an open neighbourhood `W` and a function `F`, continuous on `W`,
with `F = u` a.e. on `W`, then `u` agrees a.e. with a continuous function. -/
theorem heatEig_glue {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] (u : X → ℝ)
    (hloc : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ F : X → ℝ, ContinuousOn F W ∧
      ∀ᵐ z ∂μ, z ∈ W → F z = u z) :
    ∃ h : C(X, ℝ), ⇑h =ᵐ[μ] u := by
  choose W hWo hxW F hFc hFae using hloc
  have cons : ∀ x y, EqOn (F x) (F y) (W x ∩ W y) := by
    intro x y
    have hUo := (hWo x).inter (hWo y)
    have hae : F x =ᵐ[μ.restrict (W x ∩ W y)] F y := by
      rw [EventuallyEq, ae_restrict_iff' hUo.measurableSet]
      filter_upwards [hFae x, hFae y] with z h1 h2 hz
      rw [h1 hz.1, h2 hz.2]
    exact Measure.eqOn_open_of_ae_eq hae hUo ((hFc x).mono inter_subset_left)
      ((hFc y).mono inter_subset_right)
  have hcont : Continuous (fun z ↦ F z z) := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    have hev : (fun z ↦ F z z) =ᶠ[𝓝 x] F x := by
      filter_upwards [(hWo x).mem_nhds (hxW x)] with z hz
      exact cons z x ⟨hxW z, hz⟩
    exact ((hFc x).continuousAt ((hWo x).mem_nhds (hxW x))).congr hev.symm
  refine ⟨⟨fun z ↦ F z z, hcont⟩, ?_⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover W (fun x _ ↦ (hWo x).mem_nhds (hxW x))
  have hT : ∀ᵐ z ∂μ, ∀ x ∈ t, z ∈ W x → F x z = u z :=
    (Filter.eventually_all_finset t).2 fun x _ ↦ hFae x
  filter_upwards [hT] with z hz
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ z))
  show F z z = u z
  rw [cons z x ⟨hxW z, hzx⟩]
  exact hz x hxt hzx

end RicciGeometry
