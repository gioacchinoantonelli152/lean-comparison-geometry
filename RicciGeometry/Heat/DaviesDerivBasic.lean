module

public import RicciGeometry.Heat.DaviesParam
public import RicciGeometry.Heat.SpaceTimeChain

/-!
# The function `v(τ, x) = ∫_A H(x, z, τ) dz`: regularity

For `H` with `IsHeatKernel n μ H` and a set `A` with compact closure (`μ` the Riemannian volume), put
`daviesV μ H A τ x = ∫_{z ∈ A} H(x, z, τ) dμ(z)` (Davies' function).

* `daviesV_contMDiffOn`: `v` is `C^∞` on `(0, ∞) × M` in the product model;
* `daviesV_nonneg`, `daviesV_le_one`: `0 ≤ v ≤ 1`;
* `hasDerivAt_daviesV`: differentiation under the integral sign,
  `∂_τ v(τ, x) = ∫_A ∂_τ H(x, z, τ) dz = ∫_A Δ_x H(x, z, τ) dz`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Basic

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ} {A : Set M}

/-- Davies' function `v(τ, x) = ∫_{z ∈ A} H(x, z, τ) dμ(z)`. -/
def daviesV (μ : Measure M) (H : M → M → ℝ → ℝ) (A : Set M) (τ : ℝ) (x : M) : ℝ :=
  ∫ z in A, H x z τ ∂μ

theorem daviesV_nonneg (hH : IsHeatKernel n μ H) (A : Set M) {τ : ℝ} (hτ : 0 < τ) (x : M) :
    0 ≤ daviesV μ H A τ x :=
  hH.setIntegral_nonneg A x hτ

theorem daviesV_le_one (hH : IsHeatKernel n μ H) (A : Set M) {τ : ℝ} (hτ : 0 < τ) (x : M) :
    daviesV μ H A τ x ≤ 1 :=
  hH.setIntegral_le_one A x hτ

/-- The heat kernel, read in the chart of the first variable at `x₀`, is a smooth family on
`(0, ∞) × (extChartAt x₀).target` (parameters `(t, a)`, integration variable `z`). -/
theorem smoothFamily_heatKernel (hH : IsHeatKernel n μ H) (x₀ : M) :
    SmoothFamily n (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
      (fun (p : ℝ × 𝔼 n) (z : M) ↦ H ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm p.2) z p.1) := by
  intro z₀
  have h := contDiffOn_chart_triple hH.smooth x₀ z₀
  have hσ : ContDiff ℝ ∞ (fun q : (ℝ × 𝔼 n) × 𝔼 n ↦ ((q.1.2, q.2), q.1.1)) :=
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).prodMk (contDiff_fst.comp contDiff_fst)
  refine h.comp hσ.contDiffOn ?_
  rintro ⟨⟨t, a⟩, b⟩ ⟨⟨ht, ha⟩, hb⟩
  exact ⟨⟨ha, hb⟩, ht⟩

theorem measure_ne_top_of_isCompact_closure (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) : μ A ≠ ⊤ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact ((measure_mono subset_closure).trans_lt hA.measure_lt_top).ne

/-- **`v` is `C^∞` on `(0, ∞) × M`** (form (A)). -/
theorem daviesV_contMDiffOn (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry fun t x ↦ daviesV μ H A t x)
      (Ioi 0 ×ˢ univ) := by
  refine contMDiffOn_spaceTime_of_chart fun x₀ ↦ ?_
  exact (smoothFamily_heatKernel hH x₀).contDiffOn_integral
    (isOpen_Ioi.prod (isOpen_extChartAt_target x₀)) hA subset_closure
    (measure_ne_top_of_isCompact_closure hμ hA)

/-- **Differentiation under the integral sign in time**:
`∂_τ v(τ, x) = ∫_A ∂_τ H(x, z, τ) dz`. -/
theorem hasDerivAt_daviesV (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) {t : ℝ} (ht : 0 < t) (x : M) :
    HasDerivAt (fun s ↦ daviesV μ H A s x) (∫ z in A, deriv (fun s ↦ H x z s) t ∂μ) t := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set e := extChartAt 𝓘(ℝ, 𝔼 n) x with he
  set U : Set (ℝ × 𝔼 n) := Ioi (0 : ℝ) ×ˢ e.target with hUdef
  have hU : IsOpen U := isOpen_Ioi.prod (isOpen_extChartAt_target x)
  have hF := smoothFamily_heatKernel hH x
  have hp₀ : (t, e x) ∈ U := ⟨ht, mem_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x⟩
  have hex : e.symm (e x) = x := e.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) x)
  have hFD := SmoothFamily.hasFDerivAt_integral hU hF hA subset_closure
    (measure_ne_top_of_isCompact_closure hμ hA) hp₀
  have h2 : HasDerivAt (fun s : ℝ ↦ ((s, e x) : ℝ × 𝔼 n)) ((1, 0) : ℝ × 𝔼 n) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (e x))
  have h3 := hFD.comp_hasDerivAt t h2
  have hcont : ContinuousOn (fun z : M ↦ fderiv ℝ
      (fun p : ℝ × 𝔼 n ↦ H (e.symm p.2) z p.1) (t, e x)) (closure A) := by
    have := (SmoothFamily.fderivFamily hU hF).continuousOn
    exact this.comp (continuousOn_const.prodMk continuousOn_id) (fun z _ ↦ ⟨hp₀, trivial⟩)
  have hint : Integrable (fun z : M ↦ fderiv ℝ
      (fun p : ℝ × 𝔼 n ↦ H (e.symm p.2) z p.1) (t, e x)) (μ.restrict A) :=
    (hcont.integrableOn_compact hA).mono_set subset_closure
  rw [ContinuousLinearMap.integral_apply hint] at h3
  have hfun : ((fun p : ℝ × 𝔼 n ↦ ∫ z in A, H (e.symm p.2) z p.1 ∂μ) ∘
      fun s : ℝ ↦ ((s, e x) : ℝ × 𝔼 n)) = fun s ↦ daviesV μ H A s x := by
    funext s
    simp only [comp_apply, daviesV, hex]
  rw [hfun] at h3
  refine h3.congr_deriv ?_
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hd : DifferentiableAt ℝ (fun p : ℝ × 𝔼 n ↦ H (e.symm p.2) z p.1) (t, e x) :=
    ((SmoothFamily.contDiffOn_slice hF z).differentiableOn (by simp) _ hp₀).differentiableAt
      (hU.mem_nhds hp₀)
  have h4 := hd.hasFDerivAt.comp_hasDerivAt t h2
  have hfun2 : ((fun p : ℝ × 𝔼 n ↦ H (e.symm p.2) z p.1) ∘ fun s : ℝ ↦ ((s, e x) : ℝ × 𝔼 n)) =
      fun s ↦ H x z s := by
    funext s
    simp only [comp_apply, hex]
  rw [hfun2] at h4
  exact h4.deriv.symm

/-- `∂_τ v(τ, x) = ∫_A Δ_x H(x, z, τ) dz` (heat equation for `H`). -/
theorem hasDerivAt_daviesV_rlap (hH : IsHeatKernel n μ H) (hμ : IsRiemannianVolume n M μ)
    (hA : IsCompact (closure A)) {t : ℝ} (ht : 0 < t) (x : M) :
    HasDerivAt (fun s ↦ daviesV μ H A s x)
      (∫ z in A, rlap (𝔼 n) (fun w ↦ H w z t) x ∂μ) t := by
  have h := hasDerivAt_daviesV hH hμ hA ht x
  refine h.congr_deriv (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
  exact hH.deriv_eq ht x z

end Basic

end RicciGeometry
