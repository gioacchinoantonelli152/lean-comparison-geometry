module

public import RicciGeometry.Heat.SpaceTime
public import RicciGeometry.Heat.MixedPartial
public import IntermediateCurvature.PDE.ChartTransfer
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Space-time gradient calculus on a manifold

For a space-time smooth `f : ℝ → M → ℝ` and `ḟ t x = deriv (fun s ↦ f s x) t`:

* `hasDerivAt_inner_rgrad_self`: `∂ₜ ⟪∇f, ∇f⟫ = 2 ⟪∇f, ∇ḟ⟫` (pointwise in `x`), also in the form
  `hasDerivAt_norm_sq_rgrad` for `‖∇f‖ ^ 2`;
* `continuousOn_norm_sq_rgrad`: `(t, x) ↦ ‖∇(f t) x‖ ^ 2` is continuous on `(0, ∞) × M`;
* `continuousOn_timeDeriv`: `(t, x) ↦ ḟ t x` is continuous on `(0, ∞) × M`.

Only scalar functions are differentiated in `t`; the Riemannian inner product is read in the chart
through `inner_rgrad_eq_chart`.  The generic transfer `continuousOn_spaceTime_of_chart` and the chart
slice facts are reused by `SpaceTimeLap`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Generic

/-- Time derivative of a slice `s ↦ U (s, z)` in terms of the full derivative. -/
theorem hasDerivAt_slice_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ × E → ℝ} {t : ℝ} {z : E} (h : DifferentiableAt ℝ U (t, z)) :
    HasDerivAt (fun s ↦ U (s, z)) (fderiv ℝ U (t, z) (1, 0)) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ ((s, z) : ℝ × E)) ((1, 0) : ℝ × E) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  exact h.hasFDerivAt.comp_hasDerivAt t h2

end Generic

section Chart

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {f : ℝ → M → ℝ}

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Continuity on `(0, ∞) × M` can be checked in the charts `extChartAt x₀`. -/
theorem continuousOn_spaceTime_of_chart {F : ℝ × M → ℝ} {H : M → ℝ × (𝔼 n) → ℝ}
    (hH : ∀ x₀ : M, ContinuousOn (H x₀) (Ioi 0 ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target))
    (hF : ∀ (x₀ : M) (s : ℝ) (x' : M), 0 < s → x' ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source →
      F (s, x') = H x₀ (s, extChartAt 𝓘(ℝ, 𝔼 n) x₀ x')) :
    ContinuousOn F (Ioi 0 ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x with hφ
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have hΦ : ContinuousWithinAt (fun q : ℝ × M ↦ (q.1, φ q.2)) (Ioi 0 ×ˢ φ.source) (t, x) :=
    continuousWithinAt_fst.prodMk
      ((continuousAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) x).comp_continuousWithinAt
        (f := Prod.snd) continuousWithinAt_snd)
  have hmaps : MapsTo (fun q : ℝ × M ↦ (q.1, φ q.2)) (Ioi 0 ×ˢ φ.source)
      (Ioi 0 ×ˢ φ.target) := fun q hq ↦ ⟨hq.1, φ.map_source hq.2⟩
  have h1 : ContinuousWithinAt (fun q : ℝ × M ↦ H x (q.1, φ q.2)) (Ioi 0 ×ˢ φ.source) (t, x) :=
    (hH x _ ⟨ht, φ.map_source hxs⟩).comp_of_eq hΦ hmaps rfl
  have h2 : ContinuousWithinAt F (Ioi 0 ×ˢ φ.source) (t, x) :=
    h1.congr (fun q hq ↦ hF x q.1 q.2 hq.1 hq.2) (hF x t x ht hxs)
  refine h2.mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨univ ×ˢ φ.source, isOpen_univ.prod (isOpen_extChartAt_source x),
    ⟨trivial, hxs⟩, ?_⟩
  rintro q ⟨⟨_, hq2⟩, hq1, _⟩
  exact ⟨hq1, hq2⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- In the chart, `ḟ` is the time derivative of the chart function. -/
theorem hasDerivAt_slice_chart
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ))
    (x₀ : M) {t : ℝ} (ht : 0 < t) {z : 𝔼 n} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    HasDerivAt (fun s ↦ f s ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z))
      (fderiv ℝ (fun q : ℝ × (𝔼 n) ↦ f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.2)) (t, z) (1, 0))
      t := by
  have hD := contMDiffOn_spaceTime_iff_chart.1 hf x₀
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
    isOpen_Ioi.prod (isOpen_extChartAt_target x₀)
  exact hasDerivAt_slice_time ((hD.contDiffAt (hopen.mem_nhds ⟨show t ∈ Ioi (0 : ℝ) from ht, hz⟩)).differentiableAt (by simp))

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The chart gradient of `ḟ t` is the gradient of the time derivative of the chart function. -/
theorem gradient_timeDeriv_chart
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ))
    (x₀ : M) {t : ℝ} (ht : 0 < t) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    gradient ((fun x ↦ deriv (fun s ↦ f s x) t) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y =
      gradient (fun z ↦ fderiv ℝ
        (fun q : ℝ × (𝔼 n) ↦ f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.2)) (t, z) (1, 0)) y := by
  refine Filter.EventuallyEq.gradient_eq ?_
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀).mem_nhds hy] with z hz
  exact (hasDerivAt_slice_chart hf x₀ ht hz).deriv

/-- The Riemannian gradient pairing in the chart (for a smooth slice). -/
theorem inner_rgrad_slice_chart
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ))
    (x₀ : M) {s : ℝ} (hs : 0 < s) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {ψ : M → ℝ}
    (hψ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) _
        (rgrad (E := 𝔼 n) (f s) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
        (rgrad (E := 𝔼 n) ψ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) =
      inner ℝ (chartQ x₀ y (gradient (fun z ↦ f s ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z)) y))
        (gradient (ψ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y) :=
  inner_rgrad_eq_chart hy
    ((contMDiff_spaceSlice hf hs _).mdifferentiableAt (by simp)) hψ

/-- Chart form of `∂ₜ ⟪∇f, ∇f⟫ = 2 ⟪∇f, ∇ḟ⟫`, at the point `φ.symm y`. -/
theorem hasDerivAt_inner_rgrad_self_chart
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ))
    (x₀ : M) {t : ℝ} (ht : 0 < t) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    HasDerivAt (fun s ↦
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) _
          (rgrad (E := 𝔼 n) (f s) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
          (rgrad (E := 𝔼 n) (f s) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)))
      (2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) _
          (rgrad (E := 𝔼 n) (f t) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
          (rgrad (E := 𝔼 n) (fun x ↦ deriv (fun s ↦ f s x) t)
            ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))) t := by
  have hD := contMDiffOn_spaceTime_iff_chart.1 hf x₀
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
    isOpen_Ioi.prod (isOpen_extChartAt_target x₀)
  have hG := hasDerivAt_gradient_slice hopen hD
    (show (t, y) ∈ Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target from ⟨ht, hy⟩)
  have hQ := (chartQ x₀ y).hasFDerivAt.comp_hasDerivAt t hG
  have hI := HasDerivAt.inner ℝ hQ hG
  have hev : (fun s ↦
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) _
          (rgrad (E := 𝔼 n) (f s) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
          (rgrad (E := 𝔼 n) (f s) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))) =ᶠ[𝓝 t]
      fun s ↦ inner ℝ (chartQ x₀ y (gradient (fun z ↦
          f s ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z)) y))
        (gradient (fun z ↦ f s ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z)) y) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact inner_rgrad_slice_chart hf x₀ hs hy
      ((contMDiff_spaceSlice hf hs _).mdifferentiableAt (by simp))
  have hψ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (fun x ↦ deriv (fun s ↦ f s x) t)
      ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) :=
    (contMDiff_spaceSlice (contMDiffOn_timeDeriv hf) ht _).mdifferentiableAt (by simp)
  have e := inner_rgrad_slice_chart hf x₀ ht hy hψ
  rw [gradient_timeDeriv_chart hf x₀ ht hy] at e
  rw [e]
  refine (hI.congr_deriv ?_).congr_of_eventuallyEq hev
  have hc : inner ℝ (chartQ x₀ y (gradient (fun z ↦ fderiv ℝ
        (fun q : ℝ × (𝔼 n) ↦ f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.2)) (t, z) (1, 0)) y))
      (gradient (fun z ↦ f t ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z)) y) =
      inner ℝ (chartQ x₀ y (gradient (fun z ↦ f t ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z)) y))
      (gradient (fun z ↦ fderiv ℝ
        (fun q : ℝ × (𝔼 n) ↦ f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.2)) (t, z) (1, 0)) y) := by
    rw [inner_chartQ_comm hy, real_inner_comm]
  rw [hc]
  simp only [Function.comp_apply]
  ring

/-- `∂ₜ ⟪∇f, ∇f⟫ = 2 ⟪∇f, ∇ḟ⟫` for a space-time smooth `f`, pointwise in `x`. -/
theorem hasDerivAt_inner_rgrad_self
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : M) :
    HasDerivAt (fun s ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _
        (rgrad (E := 𝔼 n) (f s) x) (rgrad (E := 𝔼 n) (f s) x))
      (2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) (f t) x)
        (rgrad (E := 𝔼 n) (fun y ↦ deriv (fun s ↦ f s y) t) x)) t := by
  have h := hasDerivAt_inner_rgrad_self_chart hf x ht (mem_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x)
  rwa [(extChartAt 𝓘(ℝ, 𝔼 n) x).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) x)] at h

/-- `∂ₜ ‖∇f‖² = 2 ⟪∇f, ∇ḟ⟫` for a space-time smooth `f`, pointwise in `x`. -/
theorem hasDerivAt_norm_sq_rgrad
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : M) :
    HasDerivAt (fun s ↦ ‖rgrad (E := 𝔼 n) (f s) x‖ ^ 2)
      (2 * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) (f t) x)
        (rgrad (E := 𝔼 n) (fun y ↦ deriv (fun s ↦ f s y) t) x)) t := by
  simpa only [real_inner_self_eq_norm_sq] using hasDerivAt_inner_rgrad_self hf ht x

/-- Joint continuity of `(t, x) ↦ ‖∇(f t) x‖²` on `(0, ∞) × M`. -/
theorem continuousOn_norm_sq_rgrad
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ ‖rgrad (E := 𝔼 n) (f q.1) q.2‖ ^ 2) (Ioi 0 ×ˢ univ) := by
  refine continuousOn_spaceTime_of_chart
    (H := fun x₀ q ↦ inner ℝ (chartQ x₀ q.2 (gradient (fun z ↦
        f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z)) q.2))
      (gradient (fun z ↦ f q.1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm z)) q.2)) (fun x₀ ↦ ?_)
    (fun x₀ s x' hs hx' ↦ ?_)
  · have hD := contMDiffOn_spaceTime_iff_chart.1 hf x₀
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
      isOpen_Ioi.prod (isOpen_extChartAt_target x₀)
    have hG := continuousOn_gradient_slice hopen hD
    have hQ : ContinuousOn (fun q : ℝ × (𝔼 n) ↦ chartQ x₀ q.2)
        (Ioi (0 : ℝ) ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :=
      (contDiffOn_chartQ x₀).continuousOn.comp continuousOn_snd (fun q hq ↦ hq.2)
    exact (hQ.clm_apply hG).inner hG
  · have hy : extChartAt 𝓘(ℝ, 𝔼 n) x₀ x' ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hx'
    have e := inner_rgrad_slice_chart hf x₀ hs hy (ψ := f s)
      ((contMDiff_spaceSlice hf hs _).mdifferentiableAt (by simp))
    rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hx', real_inner_self_eq_norm_sq] at e
    exact e

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Joint continuity of `(t, x) ↦ ḟ t x` on `(0, ∞) × M`. -/
theorem continuousOn_timeDeriv
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 n)) 𝓘(ℝ) ∞ (uncurry f) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ deriv (fun s ↦ f s q.2) q.1) (Ioi 0 ×ˢ univ) :=
  (contMDiffOn_timeDeriv hf).continuousOn

end Chart

end RicciGeometry
