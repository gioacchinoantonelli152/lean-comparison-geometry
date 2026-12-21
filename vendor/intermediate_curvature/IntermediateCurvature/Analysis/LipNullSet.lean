module

public import IntermediateCurvature.Analysis.LipMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Gradients vanish a.e. on level sets

* `countable_setOf_zero_hasDerivAt_ne`: zeros of `g : ℝ → ℝ` with nonzero derivative are isolated,
  hence countable;
* `ae_fderiv_eq_zero_of_eq_zero` (Euclidean): for `F` continuous on an open `U`, a.e. point of `U`
  with `F = 0` has `DF = 0` (along every line the bad points are isolated zeros; Haar
  disintegration `ae_mem_of_ae_add_linearMap_mem`);
* **`ae_rgrad_eq_zero_of_eq_zero`**: for continuous `f : M → ℝ`, `∇f = 0` a.e. on `{f = 0}`;
* **`ae_rgrad_posPart`**: for continuous `f`, `∇ max(f, 0) = 1_{f > 0} ∇f` a.e.

(Continuity suffices, since `∇` is `0` wherever the function is not differentiable.)
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Zeros of a real function at which it has a nonzero derivative form a countable set. -/
lemma countable_setOf_zero_hasDerivAt_ne (g : ℝ → ℝ) :
    {t : ℝ | g t = 0 ∧ ∃ a ≠ 0, HasDerivAt g a t}.Countable := by
  set S := {t : ℝ | g t = 0 ∧ ∃ a ≠ 0, HasDerivAt g a t} with hS
  have hd : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]
    rintro t ⟨-, a, ha, hg⟩
    rw [inf_principal_eq_bot]
    exact (hg.eventually_ne ha (c := 0)).mono fun z hz hzS ↦ hz hzS.1
  exact (HereditarilyLindelofSpace.isLindelof S).countable hd

/-- **Level sets, Euclidean case**: for `F` continuous on an open `U`, `DF = 0` at a.e. point of
`U ∩ {F = 0}`. -/
theorem ae_fderiv_eq_zero_of_eq_zero {n : ℕ} {U : Set (𝔼 n)} (hU : IsOpen U) {F : (𝔼 n) → ℝ}
    (hF : ContinuousOn F U) : ∀ᵐ u, u ∈ U → F u = 0 → fderiv ℝ F u = 0 := by
  have key : ∀ v : 𝔼 n, ∀ᵐ u, u ∈ U → F u = 0 → fderiv ℝ F u v = 0 := by
    intro v
    set s := {u : 𝔼 n | u ∈ U → F u = 0 → fderiv ℝ F u v = 0} with hs
    have hsm : MeasurableSet s := by
      have h1 : s = (Uᶜ ∪ (U ∩ F ⁻¹' {0}ᶜ)) ∪ {u | fderiv ℝ F u v = 0} := by
        ext u
        simp only [hs, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage,
          mem_singleton_iff]
        tauto
      rw [h1]
      exact (hU.measurableSet.compl.union
        (hF.isOpen_inter_preimage hU isOpen_compl_singleton).measurableSet).union
        (measurableSet_eq_fun (measurable_fderiv_apply_const ℝ F v) measurable_const)
    refine ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ (𝔼 n) v)
      (volume : Measure ℝ) volume hsm fun y ↦ ?_
    refine ae_iff.mpr (((countable_setOf_zero_hasDerivAt_ne
      (fun t : ℝ ↦ F (y + t • v))).mono ?_).measure_zero _)
    intro t ht
    simp only [hs, mem_ofPred_eq, Classical.not_imp, LinearMap.toSpanSingleton_apply] at ht
    obtain ⟨-, h0, hd⟩ := ht
    refine ⟨h0, fderiv ℝ F (y + t • v) v, hd, ?_⟩
    have hdiff : DifferentiableAt ℝ F (y + t • v) := by
      by_contra h
      exact hd (by rw [fderiv_zero_of_not_differentiableAt h]; rfl)
    have hl : HasDerivAt (fun t : ℝ ↦ y + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hl
  have hall : ∀ᵐ u, ∀ i : Fin n, u ∈ U → F u = 0 →
      fderiv ℝ F u ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i) = 0 :=
    ae_all_iff.mpr fun i ↦ key _
  filter_upwards [hall] with u hu huU hFu
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext ?_)
  intro i
  simpa using hu i huU hFu

section Manifold

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] {μ : Measure M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- Locality of the gradient. -/
lemma rgrad_congr_of_eventuallyEq {f g : M → ℝ} {y : M} (h : f =ᶠ[𝓝 y] g) :
    rgrad (E := 𝔼 n) f y = rgrad (E := 𝔼 n) g y := by
  rw [rgrad, rgrad]
  congr 1
  ext v
  exact mvfderiv_congr_of_eventuallyEq h v

/-- **The gradient vanishes a.e. on a level set**: for continuous `f`, `∇f = 0` a.e. on
`{f = 0}`. -/
theorem ae_rgrad_eq_zero_of_eq_zero (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : Continuous f) : ∀ᵐ y ∂μ, f y = 0 → rgrad (E := 𝔼 n) f y = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have h := PDE.ae_of_forall_nhds (μ := μ) (U := univ)
    (P := fun y ↦ f y = 0 → rgrad (E := 𝔼 n) f y = 0) ?_
  · filter_upwards [h] with y hy using hy trivial
  intro z _
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) z with hφ
  refine ⟨φ.source, extChartAt_source_mem_nhds z, ?_⟩
  have hF : ContinuousOn (f ∘ φ.symm) φ.target :=
    hf.comp_continuousOn (continuousOn_extChartAt_symm z)
  have h1 := ae_fderiv_eq_zero_of_eq_zero (isOpen_extChartAt_target z) hF
  have h2 := PDE.ae_source_of_ae_chart hμ z
    (P := fun x ↦ f x = 0 → rgrad (E := 𝔼 n) f x = 0) ?_
  · filter_upwards [h2] with x hx hxs _ using hx hxs
  filter_upwards [h1] with u hu hut hfu
  have hx : φ.symm u ∈ (chartAt (𝔼 n) z).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact φ.map_target hut
  have hD := hu hut hfu
  have h0 : mvfderiv 𝓘(ℝ, 𝔼 n) f (φ.symm u) = 0 := by
    ext w
    rw [mvfderiv_eq_fderiv_extChartAt hx, φ.right_inv hut, hD]
    rfl
  rw [rgrad, h0, map_zero]

/-- **Gradient of the positive part**: for continuous `f`, `∇ max(f, 0) = 1_{f > 0} ∇f` a.e. -/
theorem ae_rgrad_posPart (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : Continuous f) :
    ∀ᵐ y ∂μ, rgrad (E := 𝔼 n) (fun z ↦ max (f z) 0) y =
      if 0 < f y then rgrad (E := 𝔼 n) f y else 0 := by
  have hc : Continuous (fun z ↦ max (f z) 0) := hf.max continuous_const
  filter_upwards [ae_rgrad_eq_zero_of_eq_zero hμ hc] with y hy
  rcases lt_trichotomy (f y) 0 with h | h | h
  · simp only [show ¬ (0 < f y) from not_lt.mpr h.le, ↓reduceIte]
    have hev : (fun z ↦ max (f z) 0) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with z hz
      exact max_eq_right hz.le
    rw [rgrad_congr_of_eventuallyEq hev]
    exact rgrad_eq_zero_of_notMem_tsupport (by simp)
  · simp only [show ¬ (0 < f y) from by rw [h]; exact lt_irrefl 0, ↓reduceIte]
    exact hy (by simp [h])
  · simp only [h, ↓reduceIte]
    have hev : (fun z ↦ max (f z) 0) =ᶠ[𝓝 y] f := by
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with z hz
      exact max_eq_left hz.le
    exact rgrad_congr_of_eventuallyEq hev

end Manifold

end IntermediateCurvature
