module

public import IntermediateCurvature.Analysis.DivergenceChart
public import IntermediateCurvature.Geometry.ODEFlowSmooth
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-!
# Local flows of smooth vector fields, read in a chart

Let `M` be a manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional, no boundary) and `V` a
smooth vector field on `M`. Write `φ = extChartAt 𝓘(ℝ, E) x₀` and `V̂ = coordVF x₀ V` for the
coordinate expression of `V` in this chart.

* `hasMFDerivAt_extChartAt_symm_comp`: if `f : ℝ → E` solves `f' = V̂ ∘ f` at `t` (inside the
  chart target), then `φ⁻¹ ∘ f` is tangent to `V` at `t`.
* `exists_chartFlow`: around every `x₀` there are `ε > 0`, an open neighbourhood `W` of `x₀` and
  a map `ψ : ℝ → M → M`, **smooth jointly in `(t, x)` on `(-ε, ε) × W`**, such that for every
  `x ∈ W` the curve `t ↦ ψ t x` is an integral curve of `V` on `(-ε, ε)` starting at `x`.
  This is the Euclidean smooth local flow (`exists_contDiffOn_flow`, ODEFlowSmooth) of `V̂`,
  transported by the chart.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

set_option backward.isDefEq.respectTransparency false in
/-- **Chart solutions are integral curves.** If `f` solves `f' = V̂ ∘ f` at `t`, with `f t` in
the chart target and `V̂ = coordVF x₀ V`, then `φ⁻¹ ∘ f` has velocity `V` at `t`. -/
theorem hasMFDerivAt_extChartAt_symm_comp {x₀ : M} {V : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    {f : ℝ → E} {t : ℝ} (hft : f t ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hf : HasDerivAt f (coordVF x₀ V (f t)) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm ∘ f) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V ((extChartAt 𝓘(ℝ, E) x₀).symm (f t)))) := by
  set xₜ : M := (extChartAt 𝓘(ℝ, E) x₀).symm (f t) with hxₜ
  have hft1 : xₜ ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hft
  have hft2 : xₜ ∈ (extChartAt 𝓘(ℝ, E) xₜ).source := mem_extChartAt_source xₜ
  have hsrc : xₜ ∈ (chartAt E x₀).source := by rwa [← extChartAt_source (I := 𝓘(ℝ, E))]
  have hfeq : f t = extChartAt 𝓘(ℝ, E) x₀ xₜ := ((extChartAt 𝓘(ℝ, E) x₀).right_inv hft).symm
  have hcv : coordVF x₀ V (f t) = tangentCoordChange 𝓘(ℝ, E) xₜ x₀ xₜ (V xₜ) := by
    rw [hfeq]; exact coordVF_eq_tangentCoordChange V hsrc
  rw [hcv] at hf
  refine ⟨(continuousAt_extChartAt_symm'' hft).comp hf.continuousAt, ?_⟩
  refine HasDerivWithinAt.hasFDerivWithinAt ?_
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt 𝓘(ℝ, E) xₜ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) ∘ f) (V xₜ) t
  rw [← tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := xₜ) (z := xₜ) (v := V xₜ) hft2,
    ← tangentCoordChange_comp (x := x₀) ⟨⟨hft2, hft1⟩, hft2⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ hf
  apply HasFDerivWithinAt.hasFDerivAt (s := range 𝓘(ℝ, E)) _ (by simp)
  rw [hfeq]
  exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The coordinate expression of a smooth vector field is smooth on the chart target. -/
theorem contDiffOn_coordVF_infty {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} (hV : CMDiff ∞ (T% V))
    (x₀ : M) : ContDiffOn ℝ ∞ (coordVF x₀ V) (extChartAt 𝓘(ℝ, E) x₀).target :=
  contDiffOn_infty.2 fun k ↦ contDiffOn_coordVF fun z _ ↦ (hV z).of_le (by exact_mod_cast le_top)

/-- **Smooth local flow in a chart, Euclidean form.** -/
theorem exists_chartFlow_euclid {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} (hV : CMDiff ∞ (T% V))
    (x₀ : M) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ φ : E → ℝ → E,
      ContDiffOn ℝ ∞ (uncurry φ) (ball (extChartAt 𝓘(ℝ, E) x₀ x₀) r ×ˢ Ioo (-ε) ε) ∧
      ∀ y ∈ ball (extChartAt 𝓘(ℝ, E) x₀ x₀) r, φ y 0 = y ∧
        ∀ t ∈ Ioo (-ε) ε, φ y t ∈ (extChartAt 𝓘(ℝ, E) x₀).target ∧
          HasDerivAt (φ y) (coordVF x₀ V (φ y t)) t := by
  have := FiniteDimensional.complete ℝ E
  have hF := contDiffOn_coordVF_infty hV x₀
  obtain ⟨ε, hε, r, hr, φ, hφc, hφ⟩ := exists_contDiffOn_flow (n := (⊤ : ℕ∞))
    (isOpen_extChartAt_target x₀) (hF.of_le (by simp)) (mem_extChartAt_target x₀) 0
  refine ⟨ε, hε, r, hr, φ, by simpa using hφc, fun y hy ↦ ?_⟩
  obtain ⟨h0, ht⟩ := hφ y hy
  exact ⟨h0, fun t htt ↦ ht t (by simpa using htt)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Smooth local flow on the manifold.** Around every `x₀` there are `ε > 0`, an open
neighbourhood `W` of `x₀` and `ψ : ℝ → M → M`, smooth jointly in `(t, x)` on `(-ε, ε) × W`, such
that every `t ↦ ψ t x` (`x ∈ W`) is an integral curve of `V` on `(-ε, ε)` with `ψ 0 x = x`. -/
theorem exists_chartFlow {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} (hV : CMDiff ∞ (T% V)) (x₀ : M) :
    ∃ ε > (0 : ℝ), ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ ψ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ ψ p.1 p.2)
        (Ioo (-ε) ε ×ˢ W) ∧
      ∀ x ∈ W, ψ 0 x = x ∧ IsMIntegralCurveOn (fun t ↦ ψ t x) V (Ioo (-ε) ε) := by
  obtain ⟨ε, hε, r, hr, φ, hφc, hφ⟩ := exists_chartFlow_euclid hV x₀
  set e := extChartAt 𝓘(ℝ, E) x₀ with he
  set W : Set M := e.source ∩ e ⁻¹' ball (e x₀) r with hW
  have hWo : IsOpen W :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E)) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) isOpen_ball
  have hWs : ∀ x ∈ W, x ∈ e.source := fun x hx ↦ hx.1
  refine ⟨ε, hε, W, hWo, ⟨mem_extChartAt_source x₀, by simp [hr]⟩,
    fun t x ↦ e.symm (φ (e x) t), ?_, fun x hx ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · -- smoothness
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × ℝ) ∞ (fun p : ℝ × M ↦ (e p.2, p.1))
        (Ioo (-ε) ε ×ˢ W) := by
      refine ContMDiffOn.prodMk_space ?_ contMDiffOn_fst
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp contMDiffOn_snd
        (fun p hp ↦ by rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact hp.2.1)
    have h2 : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (uncurry φ) (ball (e x₀) r ×ˢ Ioo (-ε) ε) :=
      contMDiffOn_iff_contDiffOn.2 hφc
    have h3 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).comp
      (h2.comp h1 fun p hp ↦ ⟨hp.2.2, hp.1⟩)
      (fun p hp ↦ ((hφ _ hp.2.2).2 p.1 hp.1).1)
    exact h3
  · show e.symm (φ (e x) 0) = x
    rw [(hφ _ hx.2).1]; exact e.left_inv (hWs x hx)
  · have hd := hasMFDerivAt_extChartAt_symm_comp ((hφ _ hx.2).2 t ht).1 ((hφ _ hx.2).2 t ht).2
    exact hd.hasMFDerivWithinAt

end IntermediateCurvature
