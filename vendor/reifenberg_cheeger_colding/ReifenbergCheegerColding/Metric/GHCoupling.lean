module

public import Mathlib.Topology.MetricSpace.Gluing
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

open Set Metric
open scoped ENNReal

universe u v w

namespace ReifenbergCheegerColding

/-- A common pseudometric on a disjoint union, preserving both given metrics.
Its separated quotient is a genuine common metric ambient space. -/
structure GHCoupling (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] where
  metric : PseudoMetricSpace (X ⊕ Y)
  isometry_inl : let _ := metric; Isometry (Sum.inl : X → X ⊕ Y)
  isometry_inr : let _ := metric; Isometry (Sum.inr : Y → X ⊕ Y)

namespace GHCoupling

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- Hausdorff distance of the two copies in a coupling. -/
noncomputable def hausdorffEDist (c : GHCoupling X Y) : ℝ≥0∞ :=
  let _ := c.metric
  Metric.hausdorffEDist (range (Sum.inl : X → X ⊕ Y))
    (range (Sum.inr : Y → X ⊕ Y))

/-- Pull a genuine common ambient metric back to the disjoint union. -/
noncomputable def ofIsometries {Z : Type w} [MetricSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g) :
    GHCoupling X Y where
  metric := PseudoMetricSpace.induced (Sum.elim f g) inferInstance
  isometry_inl := by
    let _ := PseudoMetricSpace.induced (Sum.elim f g) inferInstance
    exact Isometry.of_dist_eq fun x y => hf.dist_eq x y
  isometry_inr := by
    let _ := PseudoMetricSpace.induced (Sum.elim f g) inferInstance
    exact Isometry.of_dist_eq fun x y => hg.dist_eq x y

/-- Pullback preserves the actual Hausdorff value, without an error factor. -/
theorem hausdorffEDist_ofIsometries {Z : Type w} [MetricSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g) :
    (ofIsometries hf hg).hausdorffEDist =
      Metric.hausdorffEDist (range f) (range g) := by
  let : PseudoMetricSpace (X ⊕ Y) := (ofIsometries hf hg).metric
  have h : Isometry (Sum.elim f g) := PseudoMetricSpace.isometry_induced _
  simpa only [hausdorffEDist, ← range_comp, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr] using
    (Metric.hausdorffEDist_image h
      (s := range (Sum.inl : X → X ⊕ Y))
      (t := range (Sum.inr : Y → X ⊕ Y))).symm

/-- Every coupling is realized by genuine isometric embeddings in a metric
space in the same universe as the disjoint union. -/
theorem exists_metric_realization (c : GHCoupling X Y) :
    ∃ (Z : Type (max u v)) (m : MetricSpace Z),
      let _ := m
      ∃ (f : X → Z) (g : Y → Z), Isometry f ∧ Isometry g ∧
        Metric.hausdorffEDist (range f) (range g) = c.hausdorffEDist := by
  let _ := c.metric
  let Z := @SeparationQuotient (X ⊕ Y) c.metric.toUniformSpace.toTopologicalSpace
  let : MetricSpace Z := @SeparationQuotient.instMetricSpace _ c.metric
  let q : X ⊕ Y → Z := @SeparationQuotient.mk _ c.metric.toUniformSpace.toTopologicalSpace
  have hq : Isometry q :=
    Isometry.of_dist_eq fun p r => @SeparationQuotient.dist_mk _ c.metric p r
  refine ⟨Z, inferInstance, q ∘ Sum.inl, q ∘ Sum.inr,
    hq.comp c.isometry_inl, hq.comp c.isometry_inr, ?_⟩
  simpa only [hausdorffEDist, range_comp] using
    Metric.hausdorffEDist_image hq
      (s := range (Sum.inl : X → X ⊕ Y))
      (t := range (Sum.inr : Y → X ⊕ Y))

end GHCoupling

end ReifenbergCheegerColding
