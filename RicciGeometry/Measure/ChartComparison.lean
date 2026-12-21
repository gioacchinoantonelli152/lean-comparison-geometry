module

public import IntermediateCurvature.Analysis.Cutoff
public import IntermediateCurvature.Analysis.Jacobi
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Sharp local comparison of the Riemannian distance with chart distances

Let `M` be a Riemannian manifold modelled on `𝔼 n` whose extended metric is the Riemannian
distance (`IsRiemannianManifold`), `φ = extChartAt x₀` a preferred chart and `c` a point of the chart
target. Write `|v|_{g(c)} := √(g_c(v, v))` for the norm of the metric at `c` read in the chart
(`chartMetric x₀ c`, the inner product of `T_{φ⁻¹ c} M` pulled back by `Dφ⁻¹(c)`).

* `exists_ball_sharp_chart_comparison`: for every `η > 0` there is a chart ball `B_ρ(c)` with
  `(1 - η) |a - b|_{g(c)} ≤ d(φ⁻¹ a, φ⁻¹ b) ≤ (1 + η) |a - b|_{g(c)}` for `a, b ∈ B_ρ(c)`;
* `exists_nhds_sharp_chart_comparison`: the same on a neighbourhood `W` of a point `x` of the chart
  domain, `(1 - η) |φ y - φ z|_{g(x)} ≤ d(y, z) ≤ (1 + η) |φ y - φ z|_{g(x)}` for `y, z ∈ W`;
* `exists_nhds_sharp_tangent_comparison`: the case `x₀ = x`, with the norm of `T_xM`.

Supporting results: `exists_chartLinearIsometry` (a linear `A` with `‖A u‖² = g_c(u, u)` and
`|det A| = √det g_ij(c)`), the upper bound by chart segments
(`edist_extChartAt_symm_le_of_chartMetric_le`, the argument of `IC.edist_extChartAt_symm_le` with a
sharp constant), and the lower bound (`ofReal_norm_le_edist_of_chartMetric`): a short curve cannot
leave a slightly larger chart ball, and inside it its chart image is shorter by the metric
comparison (`enorm_sub_le_pathELength_of_chartMetric`).

No completeness or connectedness is assumed.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local instance instNACGBilinSharp : NormedAddCommGroup ((𝔼 n) →L[ℝ] (𝔼 n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-! ### A linear isometry from the chart metric at a point to the Euclidean metric -/

/-- At a point `c` of the chart target there is a linear isomorphism `A` of `𝔼 n` with
`‖A u‖² = g_c(u, u)` (the chart metric at `c`) and `|det A| = √det (g_ij(c))`. -/
theorem exists_chartLinearIsometry (x₀ : M) {c : 𝔼 n}
    (hc : c ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ A : (𝔼 n) ≃L[ℝ] (𝔼 n), (∀ u, ‖A u‖ ^ 2 = chartMetric x₀ c u u) ∧
      |(A : (𝔼 n) →L[ℝ] (𝔼 n)).det| = √(chartGram x₀ c).det := by
  classical
  set z := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm c with hz
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) = n := finrank_euclideanSpace_fin
  let e : TangentSpace 𝓘(ℝ, 𝔼 n) z ≃ₗᵢ[ℝ] 𝔼 n :=
    ((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z)).reindex (finCongr hdim)).repr
  let f : (𝔼 n) →ₗ[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) z :=
    (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm c :
      (𝔼 n) →L[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) z).toLinearMap
  let g : (𝔼 n) →ₗ[ℝ] (𝔼 n) := e.toLinearMap ∘ₗ f
  have hfu : ∀ u, (f u : 𝔼 n) = chartFrame (E := 𝔼 n) x₀ z u := fun u ↦
    DFunLike.congr_fun (mfderiv_extChartAt_symm_eq_chartFrame' hc) u
  have hf : ∀ u v, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (f u) (f v) = chartMetric x₀ c u v := by
    intro u v
    rw [chartMetric_apply, hfu, hfu]
  have hnorm : ∀ u, ‖g u‖ ^ 2 = chartMetric x₀ c u u := by
    intro u
    have h1 : ‖g u‖ = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (f u) := e.norm_map (f u)
    rw [h1, ← hf u u, real_inner_self_eq_norm_sq]
  have hinj : Injective g := by
    intro u v huv
    by_contra hne
    have hpos := chartMetric_self_pos hc (sub_ne_zero.mpr hne)
    have h0 : ‖g (u - v)‖ ^ 2 = 0 := by rw [map_sub, huv, sub_self, norm_zero]; norm_num
    rw [hnorm] at h0
    linarith
  let A : (𝔼 n) ≃L[ℝ] (𝔼 n) := (LinearEquiv.ofInjectiveEndo g hinj).toContinuousLinearEquiv
  refine ⟨A, fun u ↦ hnorm u, ?_⟩
  have hAg : ((A : (𝔼 n) →L[ℝ] (𝔼 n)) : (𝔼 n) →ₗ[ℝ] (𝔼 n)) = g := rfl
  rw [ContinuousLinearMap.det, hAg, ← LinearMap.normDet_eq_abs_det]
  have hsq := g.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  have hgram : Matrix.gram ℝ (fun i ↦ g (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      chartGram x₀ c := by
    ext i j
    simp only [Matrix.gram, Matrix.of_apply, EuclideanSpace.basisFun_apply, chartGram]
    exact e.inner_map_map _ _
  rw [hgram] at hsq
  have hsq' : g.normDet ^ 2 = (chartGram x₀ c).det := by exact_mod_cast hsq
  rw [← hsq', Real.sqrt_sq (LinearMap.normDet_nonneg g)]

/-- Near `c`, the chart metric is uniformly close to the metric at `c`. -/
theorem exists_ball_chartMetric_sub_le (x₀ : M) {c : 𝔼 n}
    (hc : c ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (A : (𝔼 n) →L[ℝ] (𝔼 n)) {K : ℝ}
    (hK : ∀ u, ‖u‖ ≤ K * ‖A u‖) (hA : ∀ u, ‖A u‖ ^ 2 = chartMetric x₀ c u u) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ > 0, ball c ρ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∧
      ∀ a ∈ ball c ρ, ∀ u, |chartMetric x₀ a u u - ‖A u‖ ^ 2| ≤ ε * ‖A u‖ ^ 2 := by
  have hG : ContinuousAt (chartMetric (E := 𝔼 n) x₀) c := (contDiffAt_chartMetric hc).continuousAt
  have h1 : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∈ 𝓝 c :=
    (isOpen_extChartAt_target x₀).mem_nhds hc
  have hδ : 0 < ε / (K ^ 2 + 1) := by positivity
  have h3 : chartMetric (E := 𝔼 n) x₀ ⁻¹' ball (chartMetric x₀ c) (ε / (K ^ 2 + 1)) ∈ 𝓝 c :=
    hG.preimage_mem_nhds (ball_mem_nhds _ hδ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 h3)
  refine ⟨ρ, hρ, fun a ha ↦ (hball ha).1, fun a ha u ↦ ?_⟩
  have hd : ‖chartMetric x₀ a - chartMetric x₀ c‖ < ε / (K ^ 2 + 1) := by
    have := (hball ha).2
    rwa [mem_preimage, mem_ball, dist_eq_norm] at this
  have hdiff : |chartMetric x₀ a u u - chartMetric x₀ c u u| ≤
      ‖chartMetric x₀ a - chartMetric x₀ c‖ * ‖u‖ * ‖u‖ := by
    have := (chartMetric x₀ a - chartMetric x₀ c).le_opNorm₂ u u
    rwa [Real.norm_eq_abs, sub_apply, sub_apply] at this
  rw [← hA u] at hdiff
  have hu2 : ‖u‖ ^ 2 ≤ K ^ 2 * ‖A u‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg u) (hK u) 2
    rw [mul_pow] at this
    exact this
  calc |chartMetric x₀ a u u - ‖A u‖ ^ 2|
      ≤ ‖chartMetric x₀ a - chartMetric x₀ c‖ * ‖u‖ * ‖u‖ := hdiff
    _ = ‖chartMetric x₀ a - chartMetric x₀ c‖ * ‖u‖ ^ 2 := by ring
    _ ≤ ε / (K ^ 2 + 1) * (K ^ 2 * ‖A u‖ ^ 2) :=
        mul_le_mul hd.le hu2 (sq_nonneg _) hδ.le
    _ ≤ ε * ‖A u‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hε.le (sq_nonneg ‖A u‖)]

/-! ### The upper bound: chart segments -/

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- On a chart ball where `g_a(v, v) ≤ ‖B v‖²`, the distance between two points is at most
`‖B (b - a)‖` (length of the chart segment). -/
theorem edist_extChartAt_symm_le_of_chartMetric_le (x₀ : M) {c : 𝔼 n} {ρ : ℝ}
    (hsub : ball c ρ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (B : (𝔼 n) →L[ℝ] (𝔼 n))
    (hmet : ∀ a ∈ ball c ρ, ∀ v, chartMetric x₀ a v v ≤ ‖B v‖ ^ 2)
    {a b : 𝔼 n} (ha : a ∈ ball c ρ) (hb : b ∈ ball c ρ) :
    edist ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm a) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm b) ≤
      ENNReal.ofReal ‖B (b - a)‖ := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  set ℓ : ℝ → 𝔼 n := fun t ↦ a + t • (b - a) with hℓdef
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t ∈ ball c ρ := fun t ht ↦ by
    have := (convex_ball c ρ) ha hb (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
    convert this using 1
    simp only [hℓdef, smul_sub, sub_smul, one_smul]
    abel
  set γ : ℝ → M := fun t ↦ φ.symm (ℓ t) with hγdef
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφs : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ φ.symm (ℓ t) :=
    fun t ht ↦ (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (hsub (hseg t ht)))
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, 𝔼 n) ∞ γ t := fun t ht ↦
    (hφs t ht).comp t hℓ.contMDiff.contMDiffAt
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n))]
  have h0 : γ 0 = φ.symm a := by simp [hγdef, hℓdef]
  have h1 : γ 1 = φ.symm b := by simp [hγdef, hℓdef]
  refine (riemannianEDist_le_pathELength
    (fun t ht ↦ ((hγ t ht).of_le (by simp)).contMDiffWithinAt) h0 h1 zero_le_one).trans ?_
  have hL : 0 ≤ ‖B (b - a)‖ := norm_nonneg _
  refine (pathELength_le_of_norm_le hL fun t ht ↦ ?_).trans (by rw [sub_zero, mul_one])
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hdℓ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, 𝔼 n) ℓ t ((1 : ℝ →L[ℝ] ℝ).smulRight (b - a)) := by
    have := (((hasDerivAt_id t).smul_const (b - a)).const_add a)
    simp only [one_smul] at this
    exact this.hasFDerivAt.hasMFDerivAt
  have hγd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, 𝔼 n) γ t
      ((mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ.symm (ℓ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (b - a))) :=
    ((hφs t ht').mdifferentiableAt (by simp)).hasMFDerivAt.comp t hdℓ
  have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ, 𝔼 n) γ t 1 =
      mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ.symm (ℓ t) (b - a) := by
    rw [hγd.mfderiv]
    change mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ.symm (ℓ t) ((1 : ℝ) • (b - a)) = _
    rw [one_smul]
  rw [hcomp, mfderiv_extChartAt_symm_eq_chartFrame' (hsub (hseg t ht'))]
  set X := chartFrame (E := 𝔼 n) x₀ (φ.symm (ℓ t)) (b - a)
  have hX : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (φ.symm (ℓ t))) _ X ^ 2 =
      chartMetric x₀ (ℓ t) (b - a) (b - a) :=
    (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) (φ.symm (ℓ t))) _ _ X).symm.trans
      (chartMetric_apply x₀ (ℓ t) (b - a) (b - a)).symm
  have hle := hmet _ (hseg t ht') (b - a)
  rw [← hX] at hle
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hL two_ne_zero).mp hle

/-! ### The lower bound: curves read in the chart -/

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- Inside a chart ball where `‖B u‖² ≤ g_a(u, u)`, the chart image of a `C¹` curve under `B` is
not longer than the curve. -/
theorem enorm_sub_le_pathELength_of_chartMetric (x₀ : M) {c : 𝔼 n} {ρ : ℝ}
    (B : (𝔼 n) →L[ℝ] (𝔼 n)) (hmet : ∀ a ∈ ball c ρ, ∀ u, ‖B u‖ ^ 2 ≤ chartMetric x₀ a u u)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) 1 γ) {t : ℝ} (ht : 0 ≤ t)
    (hin : ∀ s ∈ Icc 0 t, γ s ∈ (chartAt (𝔼 n) x₀).source ∧
      extChartAt 𝓘(ℝ, 𝔼 n) x₀ (γ s) ∈ ball c ρ) :
    ‖B (extChartAt 𝓘(ℝ, 𝔼 n) x₀ (γ t)) - B (extChartAt 𝓘(ℝ, 𝔼 n) x₀ (γ 0))‖ₑ ≤
      pathELength 𝓘(ℝ, 𝔼 n) γ 0 t := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  have hφγ : ContDiffOn ℝ 1 (φ ∘ γ) (Icc 0 t) := by
    have h := (contMDiffOn_extChartAt (I := 𝓘(ℝ, 𝔼 n)) (n := 1) (x := x₀)).comp
      hγ.contMDiffOn (fun s hs ↦ (hin s hs).1)
    exact contMDiffOn_iff_contDiffOn.mp h
  have hF : ContDiffOn ℝ 1 (fun s ↦ B (φ (γ s))) (Icc 0 t) :=
    B.contDiff.comp_contDiffOn hφγ
  refine (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hF ht).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
  set X : TangentSpace 𝓘(ℝ, 𝔼 n) (γ s) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) γ s 1 with hX
  have hmd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight X) := by
    have h := ((hγ.mdifferentiable one_ne_zero) s).hasMFDerivAt
    have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) γ s = (1 : ℝ →L[ℝ] ℝ).smulRight X :=
      ContinuousLinearMap.ext_ring (one_smul ℝ X).symm
    exact he ▸ h
  have hd := hasDerivAt_chartCurve_of_hasMFDerivAt' hmd (hin s hs).1
  set u : 𝔼 n := tangentCoordChange 𝓘(ℝ, 𝔼 n) (γ s) x₀ (γ s) X with hu
  have hFd : HasDerivAt (fun s ↦ B (φ (γ s))) (B u) s := B.hasFDerivAt.comp_hasDerivAt s hd
  rw [hFd.deriv]
  have hXu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (γ s)) _ X ^ 2 = chartMetric x₀ (φ (γ s)) u u :=
    (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) (γ s)) _ _ X).symm.trans
      (inner_eq_chartMetric (hin s hs).1 X X)
  have hle : ‖B u‖ ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (γ s)) _ X := by
    have := hmet _ (hin s hs).2 u
    rw [← hXu] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Lower bound.** On a chart ball where `‖B u‖² ≤ g_a(u, u)` and `‖u‖ ≤ K ‖B u‖`, points of the
smaller ball `B_{ρ₀}(c)`, `ρ₀ = ρ / (2 (1 + 2 K ‖B‖))`, satisfy `‖B (b - a)‖ ≤ d(φ⁻¹ a, φ⁻¹ b)`. -/
theorem ofReal_norm_le_edist_of_chartMetric (x₀ : M) {c : 𝔼 n} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ball c ρ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (B : (𝔼 n) →L[ℝ] (𝔼 n)) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ u, ‖u‖ ≤ K * ‖B u‖)
    (hmet : ∀ a ∈ ball c ρ, ∀ u, ‖B u‖ ^ 2 ≤ chartMetric x₀ a u u)
    {a b : 𝔼 n} (ha : a ∈ ball c (ρ / (2 * (1 + 2 * K * ‖B‖))))
    (hb : b ∈ ball c (ρ / (2 * (1 + 2 * K * ‖B‖)))) :
    ENNReal.ofReal ‖B (b - a)‖ ≤
      edist ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm a) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm b) := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  set ρ₀ := ρ / (2 * (1 + 2 * K * ‖B‖)) with hρ₀
  have hD : 1 ≤ 1 + 2 * K * ‖B‖ := by nlinarith [norm_nonneg B]
  have hρ₀2 : ρ₀ * (1 + 2 * K * ‖B‖) = ρ / 2 := by
    rw [hρ₀]; field_simp
  have hρ₀pos : 0 < ρ₀ := div_pos hρ (by linarith)
  have hρ₀le : ρ₀ ≤ ρ / 2 := by nlinarith
  have hcl : closedBall c (ρ / 2) ⊆ ball c ρ := closedBall_subset_ball (by linarith)
  have hat : a ∈ φ.target := hsub (ball_subset_ball (by linarith) ha)
  have hbt : b ∈ φ.target := hsub (ball_subset_ball (by linarith) hb)
  by_contra hlt'
  have hlt := not_le.mp hlt'
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n))] at hlt
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
  set K' : Set M := φ.symm '' closedBall c (ρ / 2) with hK'
  have hK'c : IsClosed K' :=
    ((isCompact_closedBall c (ρ / 2)).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono (hcl.trans hsub))).isClosed
  have hK'mem : ∀ q ∈ K', q ∈ (chartAt (𝔼 n) x₀).source ∧ φ q ∈ ball c ρ := by
    rintro _ ⟨y, hy, rfl⟩
    have hyt : y ∈ φ.target := hsub (hcl hy)
    refine ⟨?_, ?_⟩
    · rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact φ.map_target hyt
    · rw [φ.right_inv hyt]; exact hcl hy
  have hφγ0 : φ (γ 0) = a := by rw [hγ0, φ.right_inv hat]
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc 0 t, γ s ∈ K') →
      ‖B (φ (γ t)) - B a‖ < ‖B (b - a)‖ := by
    intro t ht hsub'
    have h1 := enorm_sub_le_pathELength_of_chartMetric x₀ B hmet hγ ht.1
      (fun s hs ↦ hK'mem _ (hsub' s hs))
    rw [hφγ0] at h1
    have h2 : pathELength 𝓘(ℝ, 𝔼 n) γ 0 t ≤ pathELength 𝓘(ℝ, 𝔼 n) γ 0 1 :=
      pathELength_mono le_rfl ht.2
    have h3 := (h1.trans h2).trans_lt hlen
    rw [← ofReal_norm] at h3
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h3).1
  have hO : IsOpen ((chartAt (𝔼 n) x₀).source ∩ φ ⁻¹' ball c (ρ / 2)) := by
    have := (continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼 n)) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) (isOpen_ball (x := c) (ε := ρ / 2))
    rwa [extChartAt_source] at this
  have hOK : (chartAt (𝔼 n) x₀).source ∩ φ ⁻¹' ball c (ρ / 2) ⊆ K' := by
    rintro q ⟨hq1, hq2⟩
    have hq : q ∈ φ.source := by rw [extChartAt_source]; exact hq1
    exact ⟨φ q, ball_subset_closedBall hq2, φ.left_inv hq⟩
  have hall : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' K' := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      ((hK'c.preimage hγ.continuous).inter isClosed_Icc) ?_ fun t ht hsub' ↦ ?_
    · exact ⟨a, ball_subset_closedBall (ball_subset_ball hρ₀le ha), hγ0.symm⟩
    · have h := hstep t (Ico_subset_Icc_self ht) (fun s hs ↦ hsub' hs)
      have e1 : ‖φ (γ t) - a‖ ≤ K * ‖B (φ (γ t)) - B a‖ := by
        rw [← map_sub]; exact hK _
      have e2 : ‖B (b - a)‖ ≤ ‖B‖ * ‖b - a‖ := B.le_opNorm _
      have e3 : ‖b - a‖ < 2 * ρ₀ := by
        calc ‖b - a‖ = dist b a := (dist_eq_norm _ _).symm
          _ ≤ dist b c + dist a c := dist_triangle_right b a c
          _ < ρ₀ + ρ₀ := add_lt_add hb ha
          _ = 2 * ρ₀ := by ring
      have e4 : ‖a - c‖ < ρ₀ := by rw [← dist_eq_norm]; exact ha
      have e5 : K * ‖B (φ (γ t)) - B a‖ ≤ K * (‖B‖ * (2 * ρ₀)) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [norm_nonneg B, norm_nonneg (b - a)]) hK0
      have hdist : φ (γ t) ∈ ball c (ρ / 2) := by
        rw [mem_ball, dist_eq_norm]
        calc ‖φ (γ t) - c‖ ≤ ‖φ (γ t) - a‖ + ‖a - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < K * (‖B‖ * (2 * ρ₀)) + ρ₀ := by linarith
          _ = ρ / 2 := by rw [← hρ₀2]; ring
      have hγt : γ t ∈ (chartAt (𝔼 n) x₀).source ∩ φ ⁻¹' ball c (ρ / 2) :=
        ⟨(hK'mem _ (hsub' ⟨ht.1, le_rfl⟩)).1, hdist⟩
      exact nhdsWithin_le_nhds (mem_of_superset
        ((hO.preimage hγ.continuous).mem_nhds hγt) (preimage_mono hOK))
  have h := hstep 1 ⟨zero_le_one, le_rfl⟩ (fun s hs ↦ hall ⟨hs.1, hs.2⟩)
  rw [hγ1, φ.right_inv hbt, ← map_sub] at h
  exact lt_irrefl _ h

/-! ### The sharp comparison -/

/-- **Sharp local comparison of the Riemannian distance with chart distances (L-SHARP), chart
form.** For a point `c` of the target of the chart `φ = extChartAt x₀` and `η > 0` there is
`ρ > 0` with `B_ρ(c) ⊆ φ(dom φ)` and, for `a, b ∈ B_ρ(c)`,
`(1 - η) |a - b|_{g(c)} ≤ d(φ⁻¹ a, φ⁻¹ b) ≤ (1 + η) |a - b|_{g(c)}`, where
`|v|_{g(c)} = √(g_c(v, v))` is the norm of the metric at `c` in the chart. -/
theorem exists_ball_sharp_chart_comparison (x₀ : M) {c : 𝔼 n}
    (hc : c ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ball c ρ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∧
      ∀ a ∈ ball c ρ, ∀ b ∈ ball c ρ,
        ENNReal.ofReal ((1 - η) * √(chartMetric x₀ c (a - b) (a - b))) ≤
          edist ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm a) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm b) ∧
        edist ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm a) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm b) ≤
          ENNReal.ofReal ((1 + η) * √(chartMetric x₀ c (a - b) (a - b))) := by
  obtain ⟨A, hA, -⟩ := exists_chartLinearIsometry x₀ hc
  set η' := min η (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 / 2 := min_le_right _ _
  have hη'η : η' ≤ η := min_le_left _ _
  have h1η : 0 < 1 - η' := by linarith
  set A' : (𝔼 n) →L[ℝ] (𝔼 n) := (A : (𝔼 n) →L[ℝ] (𝔼 n)) with hA'
  set K := ‖(A.symm : (𝔼 n) →L[ℝ] (𝔼 n))‖ with hKdef
  have hK : ∀ u, ‖u‖ ≤ K * ‖A' u‖ := fun u ↦ by
    have := (A.symm : (𝔼 n) →L[ℝ] (𝔼 n)).le_opNorm (A u)
    simpa [hA'] using this
  have hA'n : ∀ u, ‖A' u‖ ^ 2 = chartMetric x₀ c u u := fun u ↦ hA u
  obtain ⟨ρ₁, hρ₁, hsub, hnear⟩ := exists_ball_chartMetric_sub_le x₀ hc A' hK hA'n hη'0
  set B : (𝔼 n) →L[ℝ] (𝔼 n) := (1 - η') • A' with hB
  set B' : (𝔼 n) →L[ℝ] (𝔼 n) := (1 + η') • A' with hB'
  have hBn : ∀ u, ‖B u‖ = (1 - η') * ‖A' u‖ := fun u ↦ by
    rw [hB, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos h1η]
  have hB'n : ∀ u, ‖B' u‖ = (1 + η') * ‖A' u‖ := fun u ↦ by
    rw [hB', smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hK0 : 0 ≤ K / (1 - η') := div_nonneg (norm_nonneg _) h1η.le
  have hKB : ∀ u, ‖u‖ ≤ K / (1 - η') * ‖B u‖ := fun u ↦ by
    have : K / (1 - η') * ‖B u‖ = K * ‖A' u‖ := by rw [hBn]; field_simp
    rw [this]; exact hK u
  have hmetB : ∀ a ∈ ball c ρ₁, ∀ u, ‖B u‖ ^ 2 ≤ chartMetric x₀ a u u := by
    intro a ha u
    have h := (abs_le.1 (hnear a ha u)).1
    rw [hBn, mul_pow]
    have hA2 := sq_nonneg ‖A' u‖
    have : (1 - η') ^ 2 ≤ 1 - η' := by nlinarith
    nlinarith
  have hmetB' : ∀ a ∈ ball c ρ₁, ∀ u, chartMetric x₀ a u u ≤ ‖B' u‖ ^ 2 := by
    intro a ha u
    have h := (abs_le.1 (hnear a ha u)).2
    rw [hB'n, mul_pow]
    have hA2 := sq_nonneg ‖A' u‖
    have : 1 + η' ≤ (1 + η') ^ 2 := by nlinarith
    nlinarith
  have hD : 1 ≤ 1 + 2 * (K / (1 - η')) * ‖B‖ := by nlinarith [norm_nonneg B]
  set ρ := ρ₁ / (2 * (1 + 2 * (K / (1 - η')) * ‖B‖)) with hρ
  have hρpos : 0 < ρ := div_pos hρ₁ (by linarith)
  have hρle : ρ ≤ ρ₁ := div_le_self hρ₁.le (by linarith)
  have hsq : ∀ a b : 𝔼 n, √(chartMetric x₀ c (a - b) (a - b)) = ‖A' (b - a)‖ := by
    intro a b
    rw [← hA'n, Real.sqrt_sq (norm_nonneg _), ← neg_sub b a, map_neg, norm_neg]
  refine ⟨ρ, hρpos, (ball_subset_ball hρle).trans hsub, fun a ha b hb ↦ ⟨?_, ?_⟩⟩
  · rw [hsq]
    calc ENNReal.ofReal ((1 - η) * ‖A' (b - a)‖) ≤ ENNReal.ofReal ‖B (b - a)‖ := by
          rw [hBn]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ ≤ _ := ofReal_norm_le_edist_of_chartMetric x₀ hρ₁ hsub B hK0 hKB hmetB ha hb
  · rw [hsq]
    calc _ ≤ ENNReal.ofReal ‖B' (b - a)‖ :=
          edist_extChartAt_symm_le_of_chartMetric_le x₀ hsub B' hmetB'
            (ball_subset_ball hρle ha) (ball_subset_ball hρle hb)
      _ ≤ ENNReal.ofReal ((1 + η) * ‖A' (b - a)‖) := by
          rw [hB'n]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **Sharp local comparison (L-SHARP), manifold form.** For `x` in the domain of the chart
`φ = extChartAt x₀` and `η > 0` there is a neighbourhood `W ⊆ dom φ` of `x` with
`(1 - η) |φ y - φ z|_{g(x)} ≤ d(y, z) ≤ (1 + η) |φ y - φ z|_{g(x)}` for `y, z ∈ W`, where
`|v|_{g(x)} = √(g_{φ x}(v, v))` is the norm of the metric at `x` read in the chart. -/
theorem exists_nhds_sharp_chart_comparison (x₀ : M) {x : M}
    (hx : x ∈ (chartAt (𝔼 n) x₀).source) {η : ℝ} (hη : 0 < η) :
    ∃ W ∈ 𝓝 x, W ⊆ (chartAt (𝔼 n) x₀).source ∧ ∀ y ∈ W, ∀ z ∈ W,
      ENNReal.ofReal ((1 - η) * √(chartMetric x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x)
          (extChartAt 𝓘(ℝ, 𝔼 n) x₀ y - extChartAt 𝓘(ℝ, 𝔼 n) x₀ z)
          (extChartAt 𝓘(ℝ, 𝔼 n) x₀ y - extChartAt 𝓘(ℝ, 𝔼 n) x₀ z))) ≤ edist y z ∧
      edist y z ≤ ENNReal.ofReal ((1 + η) * √(chartMetric x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x)
          (extChartAt 𝓘(ℝ, 𝔼 n) x₀ y - extChartAt 𝓘(ℝ, 𝔼 n) x₀ z)
          (extChartAt 𝓘(ℝ, 𝔼 n) x₀ y - extChartAt 𝓘(ℝ, 𝔼 n) x₀ z))) := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  have hx' : x ∈ φ.source := by rwa [extChartAt_source]
  obtain ⟨ρ, hρ, -, h⟩ := exists_ball_sharp_chart_comparison x₀ (φ.map_source hx') hη
  refine ⟨(chartAt (𝔼 n) x₀).source ∩ φ ⁻¹' ball (φ x) ρ, ?_, inter_subset_left,
    fun y hy z hz ↦ ?_⟩
  · exact inter_mem ((chartAt (𝔼 n) x₀).open_source.mem_nhds hx)
      ((continuousAt_extChartAt' hx').preimage_mem_nhds (ball_mem_nhds _ hρ))
  · have hy' : y ∈ φ.source := by rw [extChartAt_source]; exact hy.1
    have hz' : z ∈ φ.source := by rw [extChartAt_source]; exact hz.1
    have := h (φ y) hy.2 (φ z) hz.2
    rwa [φ.left_inv hy', φ.left_inv hz'] at this

/-- **L-SHARP at the centre of the chart.** For `x : M` and `η > 0` there is a neighbourhood
`W` of `x` in the domain of `φ_x = extChartAt x` with
`(1 - η) ‖φ_x y - φ_x z‖_{T_xM} ≤ d(y, z) ≤ (1 + η) ‖φ_x y - φ_x z‖_{T_xM}` for `y, z ∈ W`
(the norm of the metric `g(x)` at `x`, in the chart at `x`). -/
theorem exists_nhds_sharp_tangent_comparison (x : M) {η : ℝ} (hη : 0 < η) :
    ∃ W ∈ 𝓝 x, W ⊆ (chartAt (𝔼 n) x).source ∧ ∀ y ∈ W, ∀ z ∈ W,
      ENNReal.ofReal ((1 - η) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _
          (extChartAt 𝓘(ℝ, 𝔼 n) x y - extChartAt 𝓘(ℝ, 𝔼 n) x z)) ≤ edist y z ∧
      edist y z ≤ ENNReal.ofReal ((1 + η) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _
          (extChartAt 𝓘(ℝ, 𝔼 n) x y - extChartAt 𝓘(ℝ, 𝔼 n) x z)) := by
  obtain ⟨W, hW, hWs, h⟩ := exists_nhds_sharp_chart_comparison x (mem_chart_source (𝔼 n) x) hη
  refine ⟨W, hW, hWs, fun y hy z hz ↦ ?_⟩
  have hn : ∀ v : 𝔼 n, √(chartMetric x (extChartAt 𝓘(ℝ, 𝔼 n) x x) v v) =
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v := fun v ↦ by
    rw [← cutNorm_sq_eq, Real.sqrt_sq (cutNorm_nonneg _ _)]
    rfl
  have := h y hy z hz
  rwa [hn] at this

end RicciGeometry
