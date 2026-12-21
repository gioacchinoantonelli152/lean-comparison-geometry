module

public import RicciGeometry.HeatConstruct.GreenOp
public import RicciGeometry.Hodge.DeRhamH0
public import RicciGeometry.Forms.HodgeLapBasicAux
public import RicciGeometry.Forms.AdjointSmooth
public import RicciGeometry.Forms.ExtDeriv
public import IntermediateCurvature.Splitting.Hessian

/-!
# Injectivity of the Green operator on `L²₀(M)` (heat-kernel construction)

* `heatSpec_contMDiff_rlap`: the Laplacian of a smooth function is smooth (`Δ f = -δ d f`, and
  `δ`, `d` preserve smooth forms);
* `heatSpec_range`: every smooth mean-zero function `u` is `G (-Δ u)`, so its class lies in the
  range of `heatGreenOp`;
* `heatGreenOp_injective`: `G x = 0 → x = 0`, by symmetry and density.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The value function of a smooth `0`-form is smooth. -/
theorem heatSpec_contMDiff_zeroForm (om : Form E M 0) (hs : IsSmoothForm om) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z ↦ om z Fin.elim0) := fun x ↦ by
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  set g : E → ℝ := fun y ↦ (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm
    (chartRep om x y) with hg
  have hgy : ∀ y, g y = om (φ.symm y) Fin.elim0 := fun y ↦ by
    rw [hg]
    simp only
    rw [chartRep_zero_degree]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm_apply_apply _
  have hgd : ContDiffOn ℝ ∞ g φ.target :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.contDiff.comp_contDiffOn (hs x)
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source := by
    rw [hφ, extChartAt_source]
    exact contMDiffOn_extChartAt
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g ∘ φ) φ.source :=
    (hgd.contMDiffOn).comp hc (fun z hz ↦ φ.map_source hz)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g ∘ φ) x :=
    h1.contMDiffAt (extChartAt_source_mem_nhds x)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x] with z hz
  show om z Fin.elim0 = g (φ z)
  rw [hgy, φ.left_inv hz]

/-- The Laplacian of a smooth function is smooth. -/
theorem heatSpec_contMDiff_rlap {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (rlap E f) := by
  have hs : IsSmoothForm (constForm (E := E) f) := isSmoothForm_zero_of_fun hf (fun _ ↦ rfl)
  have h := heatSpec_contMDiff_zeroForm _ (isSmoothForm_codiff (isSmoothForm_formD hs))
  have e : rlap E f = fun x ↦ -((codiff (formD (constForm (E := E) f)) x : FormAt E 0 x) Fin.elim0) :=
    funext fun x ↦ by
      rw [codiff_formD_zero_apply hf (om := constForm (E := E) f) (fun _ ↦ rfl) x, neg_neg]
  rw [e]
  exact h.neg

end Smooth

section Inj

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- `-Δ u` of a smooth mean-zero function, as a smooth mean-zero function. -/
def heatSpecNegLap (hμ : IsRiemannianVolume n M μ) (u : heatGreenSub hμ) : heatGreenSub hμ :=
  ⟨⟨fun x ↦ -rlap (𝔼 n) ((u : C(M, ℝ)) : M → ℝ) x,
      (heatSpec_contMDiff_rlap (heatGreenSub_smooth hμ u)).neg.continuous⟩,
    (heatSpec_contMDiff_rlap (heatGreenSub_smooth hμ u)).neg, by
      show ∫ x, -rlap (𝔼 n) ((u : C(M, ℝ)) : M → ℝ) x ∂μ = 0
      rw [integral_neg, integral_rlap_eq_zero hμ ((heatGreenSub_smooth hμ u).of_le (by simp))
        (HasCompactSupport.of_compactSpace _), neg_zero]⟩

/-- Every smooth mean-zero `u` is `G (-Δ u)`. -/
theorem heatSpec_green_range (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (u : heatGreenSub hμ) :
    heatGreenOp hn hμ (heatGreenEmb hμ (heatSpecNegLap hμ u)) = heatGreenEmb hμ u := by
  rw [heatGreenOp_embed]
  have h : heatGreenCM hn hμ (heatSpecNegLap hμ u) = (u : C(M, ℝ)) := by
    ext x
    rw [heatGreenCM_apply]
    exact congrFun (heatGreenFn_eq_of hn hμ (heatGreenSub_smooth hμ (heatSpecNegLap hμ u))
      (heatGreenSub_mean hμ (heatSpecNegLap hμ u)) (heatGreenSub_smooth hμ u)
      (fun y ↦ by show _ = -(-rlap (𝔼 n) ((u : C(M, ℝ)) : M → ℝ) y); ring)
      (heatGreenSub_mean hμ u)) x
  apply Subtype.ext
  rw [heatGreenZ_coe, heatGreenEmb_coe, h]

/-- The Green operator on `L²₀` has trivial kernel. -/
theorem heatGreenOp_ker (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {x : heatL2Zero hμ}
    (hx : heatGreenOp hn hμ x = 0) : x = 0 := by
  have h : ∀ y : heatL2Zero hμ, ⟪x, y⟫ = 0 := by
    intro y
    refine DenseRange.induction_on (p := fun y : heatL2Zero hμ ↦ ⟪x, y⟫ = 0)
      (heatGreenEmb_denseRange hμ) y (isClosed_eq (continuous_const.inner continuous_id)
        continuous_const) fun u ↦ ?_
    rw [← heatSpec_green_range hn hμ u, ← heatGreenOp_symm, hx, inner_zero_left]
  exact inner_self_eq_zero.1 (h x)

theorem heatGreenOp_injective (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    Function.Injective (heatGreenOp hn hμ) :=
  (injective_iff_map_eq_zero (heatGreenOp hn hμ)).2 fun _ hx ↦ heatGreenOp_ker hn hμ hx

end Inj

end RicciGeometry
