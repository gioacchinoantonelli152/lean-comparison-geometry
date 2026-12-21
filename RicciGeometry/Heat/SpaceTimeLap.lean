module

public import RicciGeometry.Heat.SpaceTimeGrad
public import RicciGeometry.Analysis.StrongMaxBarrierAux

/-!
# Space-time Laplacian calculus on a manifold

For a space-time smooth `f : ℝ → M → ℝ` and `ḟ t x = deriv (fun s ↦ f s x) t`:

* `hasDerivAt_rlap`: `∂ₜ Δf = Δḟ` (pointwise in `x`);
* `continuousOn_rlap`: `(t, x) ↦ Δ(f t) x` is continuous on `(0, ∞) × M`.

Route: the chart formula `rlap_comp_extChartAt` writes `Δ g = tr (Q ∘ D(∇(g ∘ φ⁻¹))) + chartLin (∇(g ∘ φ⁻¹))`
(`rlap_eq_chart`); both terms are linear in `D∇` resp. `∇`, so the exchange of `∂ₜ` with the spatial
`∇` and `D∇` (mixed partials) gives the time derivative; joint continuity follows from the joint continuity of the mixed partials.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- The trace as a continuous linear functional on operators of `𝔼 n`. -/
def trCLM (n : ℕ) : ((𝔼 n) →L[ℝ] (𝔼 n)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ (𝔼 n)).comp (ContinuousLinearMap.coeLM ℝ))

theorem trCLM_apply (n : ℕ) (A : (𝔼 n) →L[ℝ] (𝔼 n)) :
    trCLM n A = LinearMap.trace ℝ (𝔼 n) (A : (𝔼 n) →ₗ[ℝ] (𝔼 n)) := rfl

section Chart

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {f : ℝ → M → ℝ}

/-- Additivity of `chartLin` in the vector argument. -/
theorem chartLin_add {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (g g' : 𝔼 n) : chartLin x₀ y (g + g') = chartLin x₀ y g + chartLin x₀ y g' := by
  unfold chartLin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_add, christoffelBilin_add_right hy, inner_add_left]
  ring

/-- `chartLin x₀ y` as a continuous linear functional. -/
def chartLinL (x₀ : M) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    (𝔼 n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := chartLin x₀ y
      map_add' := chartLin_add hy
      map_smul' := fun c g ↦ by simpa using chartLin_smul hy c g }

theorem chartLinL_apply (x₀ : M) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (g : 𝔼 n) : chartLinL x₀ hy g = chartLin x₀ y g := rfl

/-- The chart formula for the Laplacian of a function smooth at the point. -/
theorem rlap_eq_chart {g : M → ℝ} (x₀ : M) {x' : M}
    (hx' : x' ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source)
    (hg : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g x') :
    rlap (𝔼 n) g x' =
      trCLM n ((chartQ x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x')).comp
        (fderiv ℝ (gradient (g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm))
          (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x'))) +
      chartLin x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x')
        (gradient (g ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x')) := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  set W : (𝔼 n) → ℝ := g ∘ φ.symm with hWdef
  set y := φ x' with hy
  have hyt : y ∈ φ.target := φ.map_source hx'
  have hx'' : x' ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, 𝔼 n)]; exact hx'
  have hsymm : φ.symm y = x' := φ.left_inv hx'
  have hφs : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ φ.symm y :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hyt)
  have hWm : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ W y :=
    ContMDiffAt.comp_of_eq hg hφs hsymm
  have hW : ContDiffAt ℝ ∞ W y := contMDiffAt_iff_contDiffAt.1 hWm
  have hG : ∀ᶠ ξ in 𝓝 y, HasGradientAt W (gradient W ξ) ξ := by
    filter_upwards [(hW.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with ξ hξ
    exact (hξ.differentiableAt (by norm_num)).hasGradientAt
  have hGd : DifferentiableAt ℝ (gradient W) y := by
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ W) y := hW.fderiv_right (m := ∞) (by simp)
    exact (InnerProductSpace.toDual ℝ (𝔼 n)).symm.toContinuousLinearEquiv.differentiableAt.comp y
      (h1.differentiableAt (by simp))
  have key := rlap_comp_extChartAt x₀ hx'' (W := W) (G := gradient W) (hW.of_le (by norm_num)) hG hGd
  have hev : g =ᶠ[𝓝 x'] W ∘ φ := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) x₀).mem_nhds hx'] with z hz
    simp only [hWdef, comp_apply, φ.left_inv hz]
  have hcd : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (W ∘ φ) x' :=
    ((hg.congr_of_eventuallyEq hev.symm).of_le (by norm_num))
  rw [rlap_congr (E := 𝔼 n) hcd hev, key]
  rfl

/-- Chart form of `∂ₜ Δf = Δḟ`, at the point `φ.symm y`. -/
theorem hasDerivAt_rlap_chart
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ))
    (x₀ : M) {t : ℝ} (ht : 0 < t) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    HasDerivAt (fun s ↦ rlap (𝔼 n) (f s) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (rlap (𝔼 n) (fun x ↦ deriv (fun s ↦ f s x) t) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) t := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  have hD := contMDiffOn_spaceTime_iff_chart.1 hf x₀
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ φ.target) :=
    isOpen_Ioi.prod (isOpen_extChartAt_target x₀)
  have hmem : (t, y) ∈ Ioi (0 : ℝ) ×ˢ φ.target := ⟨ht, hy⟩
  have hA := hasDerivAt_fderiv_gradient_slice hopen hD hmem
  have hG := hasDerivAt_gradient_slice hopen hD hmem
  have h1 := (trCLM n).hasFDerivAt.comp_hasDerivAt t
    (((ContinuousLinearMap.compL ℝ (𝔼 n) (𝔼 n) (𝔼 n) (chartQ x₀ y)).hasFDerivAt).comp_hasDerivAt
      t hA)
  have h2 := (chartLinL x₀ hy).hasFDerivAt.comp_hasDerivAt t hG
  have h3 := HasDerivAt.add h1 h2
  have hys : φ.symm y ∈ φ.source := φ.map_target hy
  have hφy : φ (φ.symm y) = y := φ.right_inv hy
  have hev : (fun s ↦ rlap (𝔼 n) (f s) (φ.symm y)) =ᶠ[𝓝 t] fun s ↦
      (trCLM n ∘ (ContinuousLinearMap.compL ℝ (𝔼 n) (𝔼 n) (𝔼 n) (chartQ x₀ y)) ∘
        fun s ↦ fderiv ℝ (gradient (fun z ↦ f (s, z).1 (φ.symm (s, z).2))) y) s +
      (chartLinL x₀ hy ∘ fun s ↦ gradient (fun z ↦ f (s, z).1 (φ.symm (s, z).2)) y) s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have := rlap_eq_chart (g := f s) x₀ hys (contMDiff_spaceSlice hf hs _)
    rw [hφy] at this
    simp only [comp_apply, ContinuousLinearMap.compL_apply, chartLinL_apply]
    exact this
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq hev
  -- the value
  have hψ : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun x ↦ deriv (fun s ↦ f s x) t) (φ.symm y) :=
    contMDiff_spaceSlice (contMDiffOn_timeDeriv hf) ht _
  have e := rlap_eq_chart (g := fun x ↦ deriv (fun s ↦ f s x) t) x₀ hys hψ
  rw [hφy] at e
  rw [e]
  have hev2 : (fun x ↦ deriv (fun s ↦ f s x) t) ∘ φ.symm =ᶠ[𝓝 y] fun z ↦ fderiv ℝ
      (fun q : ℝ × (𝔼 n) ↦ f q.1 (φ.symm q.2)) (t, z) (1, 0) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀).mem_nhds hy] with z hz
    exact (hasDerivAt_slice_chart hf x₀ ht hz).deriv
  rw [hev2.gradient.fderiv_eq, hev2.gradient_eq]
  simp only [ContinuousLinearMap.compL_apply, chartLinL_apply]
  rfl

/-- `∂ₜ Δf = Δḟ` for a space-time smooth `f`, pointwise in `x`. -/
theorem hasDerivAt_rlap
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : M) :
    HasDerivAt (fun s ↦ rlap (𝔼 n) (f s) x)
      (rlap (𝔼 n) (fun y ↦ deriv (fun s ↦ f s y) t) x) t := by
  have h := hasDerivAt_rlap_chart hf x ht (mem_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x)
  rwa [(extChartAt 𝓘(ℝ, 𝔼 n) x).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) x)] at h

/-- Joint continuity of `(t, x) ↦ Δ(f t) x` on `(0, ∞) × M`. -/
theorem continuousOn_rlap
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ rlap (𝔼 n) (f q.1) q.2) (Ioi 0 ×ˢ univ) := by
  refine continuousOn_spaceTime_of_chart
    (H := fun x₀ q ↦ trCLM n ((chartQ x₀ q.2).comp
        (fderiv ℝ (gradient (fun z ↦ f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z))) q.2)) +
      chartLin x₀ q.2 (gradient (fun z ↦ f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z)) q.2))
    (fun x₀ ↦ ?_) (fun x₀ s x' hs hx' ↦ ?_)
  · have hD := contMDiffOn_spaceTime_iff_chart.1 hf x₀
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
      isOpen_Ioi.prod (isOpen_extChartAt_target x₀)
    have hG := continuousOn_gradient_slice hopen hD
    have hA := continuousOn_fderiv_gradient_slice hopen hD
    have hQ : ContinuousOn (fun q : ℝ × (𝔼 n) ↦ chartQ x₀ q.2)
        (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
      (contDiffOn_chartQ x₀).continuousOn.comp continuousOn_snd (fun q hq ↦ hq.2)
    have hT : ContinuousOn (fun q : ℝ × (𝔼 n) ↦ trCLM n ((chartQ x₀ q.2).comp
        (fderiv ℝ (gradient (fun z ↦ f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z))) q.2)))
        (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
      (trCLM n).continuous.comp_continuousOn (hQ.clm_comp hA)
    have hL := continuousOn_chartLin x₀ (K := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) subset_rfl
    have hLc : ContinuousOn (fun q : ℝ × (𝔼 n) ↦ chartLin x₀ q.2
        (gradient (fun z ↦ f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z)) q.2))
        (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
      ContinuousOn.comp (g := fun p : (𝔼 n) × (𝔼 n) ↦ chartLin x₀ p.1 p.2)
        (f := fun q : ℝ × (𝔼 n) ↦ (q.2, gradient (fun z ↦
          f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z)) q.2))
        hL (continuousOn_snd.prodMk hG) (fun q hq ↦ ⟨hq.2, mem_univ _⟩)
    exact hT.add hLc
  · have := rlap_eq_chart (g := f s) x₀ hx' (contMDiff_spaceSlice hf hs _)
    exact this

end Chart

end RicciGeometry
