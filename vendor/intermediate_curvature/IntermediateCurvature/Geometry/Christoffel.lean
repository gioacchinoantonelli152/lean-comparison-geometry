module

public import IntermediateCurvature.Geometry.ChartMetric
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Christoffel symbols in a preferred chart

In the preferred chart at `x₀` with chart metric `G = chartMetric x₀`, the Christoffel symbols of
the Levi-Civita connection are determined by the classical Koszul formula
`G(Γ(u,w), z) = ½ (∂_u G(w,z) + ∂_w G(u,z) - ∂_z G(u,w))`.
Only the quadratic form `v ↦ Γ(v,v)` enters the geodesic equation; we define it directly:

`G(y)(christoffel x₀ y v, z) = ∂_v G(y)(v, z) - ½ ∂_z G(y)(v, v)`        (`chartMetric_christoffel`)

where `∂_a G(y) = fderiv ℝ (chartMetric x₀) y a`. It is defined with the (total) inverse
`ContinuousLinearMap.inverse` of `G(y) : E →L (E →L ℝ)`, which is invertible on the chart target.

Main results:
* `contDiffAt_christoffel`: `(y, v) ↦ christoffel x₀ y v` is `C^∞` near `(y, v)` for `y` in the
  chart target;
* `christoffel_transition`: the **transformation law** under a change of chart
  `τ = φ₁ ∘ φ₀⁻¹`: `Dτ(y) Γ₀(y)(v,v) = Γ₁(τ y)(Dτ(y) v, Dτ(y) v) + D²τ(y)(v,v)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- Instance shortcuts for nested continuous-linear-map spaces (default instance search times
-- out on them in this Mathlib pin); these are the standard instances, stated directly.
local instance instNACGBilin : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilin : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGTrilin : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSTrilin : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The derivative of the chart metric: `chartMetricDeriv x₀ y a u w = ∂_a G(y)(u, w)`. -/
abbrev chartMetricDeriv (x₀ : M) (y : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (chartMetric x₀) y

/-- The Koszul form `z ↦ ∂_v G(y)(v, z) - ½ ∂_z G(y)(v, v)`. It is written with derivatives of
`E →L ℝ`- and `ℝ`-valued functions only (nested continuous-linear-map spaces of depth three are
avoided: instance synthesis for their norms fails in the pinned Mathlib). -/
def koszulForm (x₀ : M) (y v : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun y' ↦ chartMetric x₀ y' v) y v -
    (1 / 2 : ℝ) • fderiv ℝ (fun y' ↦ chartMetric x₀ y' v v) y

lemma koszulForm_apply {x₀ : M} {y : E} (hy : DifferentiableAt ℝ (chartMetric x₀) y)
    (v z : E) :
    koszulForm x₀ y v z = chartMetricDeriv x₀ y v v z - 1 / 2 * chartMetricDeriv x₀ y z v v := by
  have h := hy.hasFDerivAt
  have h1 := h.clm_apply (hasFDerivAt_const v y)
  have h2 := h1.clm_apply (hasFDerivAt_const v y)
  simp [koszulForm, h1.fderiv, h2.fderiv]

/-- The Christoffel quadratic form `Γ(y)(v, v)` of the preferred chart at `x₀`. -/
def christoffel (x₀ : M) (y v : E) : E :=
  (chartMetric x₀ y).inverse (koszulForm x₀ y v)

/-- **Koszul characterization** of the Christoffel quadratic form. -/
theorem chartMetric_christoffel {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (v z : E) :
    chartMetric x₀ y (christoffel x₀ y v) z =
      chartMetricDeriv x₀ y v v z - 1 / 2 * chartMetricDeriv x₀ y z v v := by
  obtain ⟨e, he⟩ := chartMetric_isInvertible hy
  rw [christoffel, ← he, ContinuousLinearMap.inverse_equiv]
  show e (e.symm (koszulForm x₀ y v)) z = _
  rw [e.apply_symm_apply,
    koszulForm_apply ((contDiffAt_chartMetric hy).differentiableAt (by simp))]

/-- The Christoffel form is characterized by the Koszul identity. -/
lemma eq_christoffel_iff {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (v q : E) :
    q = christoffel x₀ y v ↔ ∀ z, chartMetric x₀ y q z =
      chartMetricDeriv x₀ y v v z - 1 / 2 * chartMetricDeriv x₀ y z v v := by
  refine ⟨fun h z ↦ h ▸ chartMetric_christoffel hy v z, fun h ↦ ?_⟩
  apply chartMetric_injective hy
  ext z
  rw [h z, chartMetric_christoffel hy]

section Smooth

/-- The Christoffel form is `C^∞` in `(y, v)` on (chart target) × `E`. -/
theorem contDiffAt_christoffel {x₀ : M} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (v : E) : ContDiffAt ℝ ∞ (fun p : E × E ↦ christoffel x₀ p.1 p.2) (y, v) := by
  have hG : ContDiffAt ℝ ∞ (chartMetric x₀) y := contDiffAt_chartMetric hy
  have hinv : ContDiffAt ℝ ∞ (fun y' ↦ (chartMetric x₀ y').inverse) y := by
    obtain ⟨e, he⟩ := chartMetric_isInvertible hy
    have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
    rw [he] at h
    exact h.comp y hG
  have hfst : ContDiffAt ℝ ∞ (fun p : E × E ↦ p.1) (y, v) := contDiffAt_fst
  have hsnd : ContDiffAt ℝ ∞ (fun p : E × E ↦ p.2) (y, v) := contDiffAt_snd
  have hinv' : ContDiffAt ℝ ∞ (fun p : E × E ↦ (chartMetric x₀ p.1).inverse) (y, v) := by
    have h := hinv.comp (y, v) hfst
    exact h
  -- joint smoothness of `((y, v), y') ↦ G(y') v` and `↦ G(y') v v`
  have hG' : ContDiffAt ℝ ∞ (fun q : (E × E) × E ↦ chartMetric x₀ q.2) ((y, v), y) := by
    have h := hG.comp ((y, v), y) (contDiffAt_snd (𝕜 := ℝ) (p := ((y, v), y)))
    exact h
  have hv' : ContDiffAt ℝ ∞ (fun q : (E × E) × E ↦ q.1.2) ((y, v), y) := by
    have h := (contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := (y, v))).comp ((y, v), y)
      (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := ((y, v), y)))
    exact h
  have h1 : ContDiffAt ℝ ∞
      (fun p : E × E ↦ fderiv ℝ (fun y' ↦ chartMetric x₀ y' p.2) p.1) (y, v) :=
    ContDiffAt.fderiv (f := fun (p : E × E) (y' : E) ↦ chartMetric x₀ y' p.2)
      (hG'.clm_apply hv') hfst (by simp)
  have h2 : ContDiffAt ℝ ∞
      (fun p : E × E ↦ fderiv ℝ (fun y' ↦ chartMetric x₀ y' p.2 p.2) p.1) (y, v) :=
    ContDiffAt.fderiv (f := fun (p : E × E) (y' : E) ↦ chartMetric x₀ y' p.2 p.2)
      ((hG'.clm_apply hv').clm_apply hv') hfst (by simp)
  have hk : ContDiffAt ℝ ∞ (fun p : E × E ↦ koszulForm x₀ p.1 p.2) (y, v) :=
    (h1.clm_apply hsnd).sub (h2.const_smul (1 / 2 : ℝ))
  exact hinv'.clm_apply hk

end Smooth

/-! ### Transformation law -/

section Transition

/-- Derivative of the change-of-chart identity for the metric:
`∂_a G₀(u,w) = ∂_{Aa} G₁(Au,Aw) + G₁(B(a,u),Aw) + G₁(Au,B(a,w))`, with `A = Dτ(y)`,
`B = D²τ(y)`. -/
theorem chartMetricDeriv_transition {x₀ x₁ : M} {y : E}
    (hy : y ∈ chartTransSource (E := E) x₀ x₁) (a u w : E) :
    chartMetricDeriv x₀ y a u w =
      chartMetricDeriv x₁ (chartTrans x₀ x₁ y) (fderiv ℝ (chartTrans x₀ x₁) y a)
          (fderiv ℝ (chartTrans x₀ x₁) y u) (fderiv ℝ (chartTrans x₀ x₁) y w) +
        chartMetric x₁ (chartTrans x₀ x₁ y) (fderiv ℝ (fderiv ℝ (chartTrans x₀ x₁)) y a u)
          (fderiv ℝ (chartTrans x₀ x₁) y w) +
        chartMetric x₁ (chartTrans x₀ x₁ y) (fderiv ℝ (chartTrans x₀ x₁) y u)
          (fderiv ℝ (fderiv ℝ (chartTrans x₀ x₁)) y a w) := by
  set τ := chartTrans (E := E) x₀ x₁ with hτdef
  have hy₀ := (mem_chartTransSource_iff.mp hy).1
  have hτ : ContDiffAt ℝ ∞ τ y := contDiffAt_chartTrans hy
  have hτd : HasFDerivAt τ (fderiv ℝ τ y) y :=
    (hτ.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hG₁ : HasFDerivAt (chartMetric x₁) (chartMetricDeriv x₁ (τ y)) (τ y) :=
    ((contDiffAt_chartMetric (chartTrans_mem_target hy)).differentiableAt (by simp)).hasFDerivAt
  have hG₀ : HasFDerivAt (chartMetric x₀) (chartMetricDeriv x₀ y) y :=
    ((contDiffAt_chartMetric hy₀).differentiableAt (by simp)).hasFDerivAt
  -- the scalar function `y' ↦ G₁(τ y')(Dτ(y') u, Dτ(y') w)`
  have hu := hAd.clm_apply (hasFDerivAt_const u y)
  have hw := hAd.clm_apply (hasFDerivAt_const w y)
  have hR := ((hG₁.comp y hτd).clm_apply hu).clm_apply hw
  have hL := (hG₀.clm_apply (hasFDerivAt_const u y)).clm_apply (hasFDerivAt_const w y)
  have heq : (fun y' ↦ chartMetric x₀ y' u w) =ᶠ[𝓝 y]
      (fun y' ↦ ((chartMetric x₁ ∘ τ) y') (fderiv ℝ τ y' u) (fderiv ℝ τ y' w)) := by
    filter_upwards [(isOpen_chartTransSource (E := E) x₀ x₁).mem_nhds hy] with y' hy'
    exact chartMetric_transition hy' u w
  have h := congrArg (fun L : E →L[ℝ] ℝ ↦ L a) (hL.unique (hR.congr_of_eventuallyEq heq))
  simp at h
  linarith

/-- **Transformation law of the Christoffel form** under a change of chart `τ = φ₁ ∘ φ₀⁻¹`:
`Dτ(y) Γ₀(y)(v,v) = Γ₁(τ y)(Dτ(y) v, Dτ(y) v) + D²τ(y)(v,v)`. -/
theorem christoffel_transition {x₀ x₁ : M} {y : E}
    (hy : y ∈ chartTransSource (E := E) x₀ x₁) (v : E) :
    fderiv ℝ (chartTrans x₀ x₁) y (christoffel x₀ y v) =
      christoffel x₁ (chartTrans x₀ x₁ y) (fderiv ℝ (chartTrans x₀ x₁) y v) +
        fderiv ℝ (fderiv ℝ (chartTrans x₀ x₁)) y v v := by
  set τ := chartTrans (E := E) x₀ x₁ with hτdef
  set A := fderiv ℝ τ y with hA
  set B := fderiv ℝ (fderiv ℝ τ) y with hB
  have hy₀ := (mem_chartTransSource_iff.mp hy).1
  have hy₁ : τ y ∈ (extChartAt 𝓘(ℝ, E) x₁).target := chartTrans_mem_target hy
  have hτ : ContDiffAt ℝ ∞ τ y := contDiffAt_chartTrans hy
  have hBsymm : ∀ a b, B a b = B b a := fun a b ↦
    (hτ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) a b
  set G₁ := chartMetric x₁ (τ y) with hG₁
  set P := A (christoffel x₀ y v) - christoffel x₁ (τ y) (A v) - B v v with hP
  -- `G₁ P (A z) = 0` for all `z`
  have hPz : ∀ z, G₁ P (A z) = 0 := by
    intro z
    have e0 : G₁ (A (christoffel x₀ y v)) (A z) =
        chartMetricDeriv x₀ y v v z - 1 / 2 * chartMetricDeriv x₀ y z v v := by
      rw [hG₁, ← chartMetric_transition hy, chartMetric_christoffel hy₀]
    have e1 := chartMetricDeriv_transition hy v v z
    have e2 := chartMetricDeriv_transition hy z v v
    have e3 := chartMetric_christoffel hy₁ (A v) (A z)
    rw [hBsymm z v] at e2
    have s1 : chartMetric x₁ (τ y) (B v z) (A v) = chartMetric x₁ (τ y) (A v) (B v z) :=
      chartMetric_symm _ _ _ _
    simp only [hP, map_sub, sub_apply]
    rw [e0, e3]
    rw [s1] at e2
    rw [e1, e2]
    ring
  have hP0 : G₁ P = 0 := by
    ext b
    obtain ⟨z, rfl⟩ := fderiv_chartTrans_surjective hy b
    exact hPz z
  have : P = 0 := chartMetric_injective hy₁ (hP0.trans (map_zero _).symm)
  rw [hP, sub_sub, sub_eq_zero] at this
  exact this

end Transition

end IntermediateCurvature
