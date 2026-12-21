module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Universal cover (auxiliary): pulling back a charted space along a local homeomorphism

Let `f : X → M` be a local homeomorphism and `M` a charted space over `H`.  The *pull-back* charts of
`X` are `pullChart z = (localInverseAt z).symm ≫ chartAt (f z)`, i.e. `p ↦ chartAt (f z) (f p)` on the
sheet of `z`.  This gives `ChartedSpace H X` (`IsLocalHomeomorph.pullChartedSpace`); if `M` has a
structure groupoid `G` closed under restriction then so does `X` (`pullHasGroupoid`), the
transition maps being those of `M` restricted to an open set.  For a model with corners `I`:

* `f` is a `C^n` local diffeomorphism (`pull_isLocalDiffeomorph`), for the pulled-back structure;
* `f` has derivative the identity, in the pulled-back charts (`pull_mfderiv`).
-/

@[expose] public section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace IsLocalHomeomorph

section Charts

variable {X M H : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace H]
  [ChartedSpace H M] {f : X → M} (hf : IsLocalHomeomorph f)

variable (H) in
/-- The pulled-back chart at `z`: `p ↦ chartAt H (f z) (f p)` on the sheet of `z`. -/
noncomputable def pullChart (z : X) : OpenPartialHomeomorph X H :=
  (hf.localInverseAt z).symm.trans (chartAt H (f z))

theorem symm_localInverseAt_apply (z p : X) : (hf.localInverseAt z).symm p = f p :=
  congrFun (hf.localInverseAt_symm z) p

theorem mem_pullChart_source {z p : X} :
    p ∈ (hf.pullChart H z).source ↔
      p ∈ (hf.localInverseAt z).target ∧ f p ∈ (chartAt H (f z)).source :=
  and_congr Iff.rfl (by
    show (hf.localInverseAt z).symm p ∈ (chartAt H (f z)).source ↔ _
    rw [hf.symm_localInverseAt_apply])

theorem pullChart_apply (z p : X) : hf.pullChart H z p = chartAt H (f z) (f p) := by
  show chartAt H (f z) ((hf.localInverseAt z).symm p) = _
  rw [hf.symm_localInverseAt_apply]

theorem mem_pullChart_target {z : X} {v : H} :
    v ∈ (hf.pullChart H z).target ↔
      v ∈ (chartAt H (f z)).target ∧ (chartAt H (f z)).symm v ∈ (hf.localInverseAt z).source :=
  Iff.rfl

theorem pullChart_symm_apply (z : X) (v : H) :
    (hf.pullChart H z).symm v = hf.localInverseAt z ((chartAt H (f z)).symm v) := rfl

theorem f_pullChart_symm {z : X} {v : H} (hv : v ∈ (hf.pullChart H z).target) :
    f ((hf.pullChart H z).symm v) = (chartAt H (f z)).symm v := by
  rw [pullChart_symm_apply]
  exact hf.apply_localInverseAt_of_mem hv.2

theorem mem_pullChart_source_self (z : X) : z ∈ (hf.pullChart H z).source :=
  (hf.mem_pullChart_source).2 ⟨hf.self_mem_localInverseAt_target, mem_chart_source H (f z)⟩

/-- The charted space structure of `X` pulled back along a local homeomorphism. -/
@[instance_reducible]
noncomputable def pullChartedSpace : ChartedSpace H X where
  atlas := range (hf.pullChart H)
  chartAt := hf.pullChart H
  mem_chart_source := hf.mem_pullChart_source_self
  chart_mem_atlas z := ⟨z, rfl⟩

/-- The structure groupoid of `M` pulls back to `X`: the transition maps are those of `M`,
restricted to an open set. -/
theorem pullHasGroupoid (G : StructureGroupoid H) [HasGroupoid M G] [ClosedUnderRestriction G] :
    let := hf.pullChartedSpace (H := H)
    HasGroupoid X G := by
  intro _
  refine ⟨fun {e e'} he he' => ?_⟩
  obtain ⟨z, rfl⟩ := he
  obtain ⟨w, rfl⟩ := he'
  set T := (hf.pullChart H z).symm ≫ₕ hf.pullChart H w with hT
  have hCC : (chartAt H (f z)).symm ≫ₕ chartAt H (f w) ∈ G :=
    G.compatible (chart_mem_atlas H (f z)) (chart_mem_atlas H (f w))
  have hres := _root_.closedUnderRestriction' hCC T.open_source
  refine G.mem_of_eqOnSource hres ?_
  have hsub : T.source ⊆ ((chartAt H (f z)).symm ≫ₕ chartAt H (f w)).source := by
    intro v hv
    have h1 : v ∈ (hf.pullChart H z).target := hv.1
    have h2 : (hf.pullChart H z).symm v ∈ (hf.pullChart H w).source := hv.2
    refine ⟨h1.1, ?_⟩
    have := ((hf.mem_pullChart_source).1 h2).2
    rwa [hf.f_pullChart_symm h1] at this
  refine ⟨?_, fun v hv => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ T.open_source]
    exact (inter_eq_right.2 hsub).symm
  · have h1 : v ∈ (hf.pullChart H z).target := hv.1
    show hf.pullChart H w ((hf.pullChart H z).symm v) =
      chartAt H (f w) ((chartAt H (f z)).symm v)
    rw [pullChart_apply, hf.f_pullChart_symm h1]

end Charts

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
  {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace H M] {f : X → M}
  (hf : IsLocalHomeomorph f)

/-- In the extended charts of the pulled-back structure, `f` is the identity. -/
theorem writtenInExtChartAt_pull_eqOn (z : X) :
    let := hf.pullChartedSpace (H := H)
    EqOn (writtenInExtChartAt I I z f) id (extChartAt I z).target := by
  intro _ w hw
  rw [extChartAt_target] at hw
  have hw1 : I.symm w ∈ (hf.pullChart H z).target := hw.1
  have h1 : (extChartAt I z).symm w = (hf.pullChart H z).symm (I.symm w) := rfl
  have h2 : ∀ q, extChartAt I (f z) q = I (chartAt H (f z) q) := fun _ => rfl
  show extChartAt I (f z) (f ((extChartAt I z).symm w)) = w
  rw [h1, hf.f_pullChart_symm hw1, h2, (chartAt H (f z)).right_inv hw1.1, I.right_inv hw.2]

/-- The derivative of `f`, in the pulled-back charts, is the identity. -/
theorem pull_hasMFDerivAt (z : X) :
    let := hf.pullChartedSpace (H := H)
    HasMFDerivAt I I f z (ContinuousLinearMap.id 𝕜 F) := by
  intro _
  refine ⟨hf.continuous.continuousAt, ?_⟩
  have hp : extChartAt I z z ∈ (extChartAt I z).target := mem_extChartAt_target z
  exact (hasFDerivWithinAt_id (𝕜 := 𝕜) _ _).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hp)
      (hf.writtenInExtChartAt_pull_eqOn z)) (hf.writtenInExtChartAt_pull_eqOn z hp)

variable {n : ℕ∞ω} [IsManifold I n M]

/-- `X` with the pulled-back charts is a `C^n` manifold if `M` is. -/
theorem pull_isManifold :
    let := hf.pullChartedSpace (H := H)
    IsManifold I n X := by
  intro _
  have := hf.pullHasGroupoid (M := M) (contDiffGroupoid n I)
  exact ⟨⟩

/-- `f` is a `C^n` local diffeomorphism for the pulled-back structure. -/
theorem pull_isLocalDiffeomorph :
    let := hf.pullChartedSpace (H := H)
    have := hf.pull_isManifold (I := I) (n := n)
    IsLocalDiffeomorph I I n f := by
  intro _ _ z
  set e := hf.pullChart H z with he
  set C := chartAt H (f z) with hC
  have hmaxE : e ∈ IsManifold.maximalAtlas I n X := IsManifold.chart_mem_maximalAtlas z
  have hmaxC : C ∈ IsManifold.maximalAtlas I n M := IsManifold.chart_mem_maximalAtlas (f z)
  have hsrc : ∀ p ∈ e.source, f p ∈ C.source := fun p hp => ((hf.mem_pullChart_source).1 hp).2
  have hEs : ContMDiffOn I I n e e.source := contMDiffOn_of_mem_maximalAtlas hmaxE
  have hEt : ContMDiffOn I I n e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas hmaxE
  have hCs : ContMDiffOn I I n C C.source := contMDiffOn_of_mem_maximalAtlas hmaxC
  have hCt : ContMDiffOn I I n C.symm C.target := contMDiffOn_symm_of_mem_maximalAtlas hmaxC
  let Φ : OpenPartialHomeomorph X M := e.trans C.symm
  have hfΦ : ∀ p ∈ Φ.source, f p = Φ p := fun p hp => by
    show f p = C.symm (e p)
    rw [hf.pullChart_apply, C.left_inv (hsrc p hp.1)]
  have hs : ∀ p ∈ Φ.source, f p ∈ Φ.target := fun p hp => by
    rw [hfΦ p hp]; exact Φ.map_source hp
  have hf1 : ContMDiffOn I I n f Φ.source :=
    (hCt.comp (hEs.mono fun p (hp : p ∈ Φ.source) => hp.1) fun p (hp : p ∈ Φ.source) => hp.2).congr
      hfΦ
  let Ψ : PartialDiffeomorph I I X M n :=
    { toFun := f
      invFun := Φ.symm
      source := Φ.source
      target := Φ.target
      map_source' := hs
      map_target' := fun y hy => Φ.map_target hy
      left_inv' := fun p hp => by rw [hfΦ p hp]; exact Φ.left_inv hp
      right_inv' := fun y hy => by
        have := Φ.map_target hy
        rw [hfΦ _ this]; exact Φ.right_inv hy
      open_source := Φ.open_source
      open_target := Φ.open_target
      contMDiffOn_toFun := hf1
      contMDiffOn_invFun := hEt.comp (hCs.mono fun y hy => hy.1) fun y hy => hy.2 }
  have hz : z ∈ Ψ.source := ⟨hf.mem_pullChart_source_self z, by
    show e z ∈ C.target
    rw [hf.pullChart_apply]
    exact C.map_source (mem_chart_source H (f z))⟩
  exact PartialDiffeomorph.isLocalDiffeomorphAt (I := I) (J := I) (n := n) (φ := Ψ) (hx := hz)

end Smooth

end IsLocalHomeomorph
