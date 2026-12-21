module

public import IntermediateCurvature.Analysis.LipMeasurable

/-!
# Smoothing of Lipschitz functions, Euclidean and chart steps

Euclidean step (`lipMollify`): for a Lipschitz `H : ℝⁿ → ℝ` the mollifications
`H_k = ρ_k ⋆ H` (normed bumps of radii `1/(k+2) < 2/(k+2)`) are smooth, converge uniformly
(`abs_lipMollify_sub_le`), preserve signs and supports up to `2/(k+2)`, and their differentials are
the mollifications of the a.e. differential of `H` (`fderiv_lipMollify`, via Mathlib's integration
by parts for Lipschitz functions `LipschitzWith.integral_lineDeriv_mul_eq`). Hence
`D H_k → D H` almost everywhere (Lebesgue differentiation,
`ae_tendsto_fderiv_lipMollify`) with `‖D H_k‖ ≤ Lip H` (`norm_fderiv_lipMollify_le`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace Convolution

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Euclid

variable {n : ℕ}

/-- The `k`-th mollifying bump: radii `1/(k+2) < 2/(k+2)`. -/
def lipBump (n k : ℕ) : ContDiffBump (0 : 𝔼 n) where
  rIn := 1 / ((k : ℝ) + 2)
  rOut := 2 / ((k : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

/-- The `k`-th mollification `ρ_k ⋆ H`. -/
def lipMollify (k : ℕ) (H : (𝔼 n) → ℝ) : (𝔼 n) → ℝ :=
  (lipBump n k).normed volume ⋆[lsmul ℝ ℝ, volume] H

lemma lipBump_rOut (k : ℕ) : (lipBump n k).rOut = 2 / ((k : ℝ) + 2) := rfl

theorem contDiff_lipMollify (k : ℕ) {H : (𝔼 n) → ℝ} (hH : Continuous H) :
    ContDiff ℝ ∞ (lipMollify k H) :=
  (lipBump n k).hasCompactSupport_normed.contDiff_convolution_left _
    (lipBump n k).contDiff_normed hH.locallyIntegrable

theorem abs_lipMollify_sub_le (k : ℕ) {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H)
    (a : 𝔼 n) : |lipMollify k H a - H a| ≤ L * (2 / ((k : ℝ) + 2)) := by
  have h := dist_convolution_le (μ := volume) (x₀ := a) (z₀ := H a)
    (ε := L * (2 / ((k : ℝ) + 2))) (by positivity) (lipBump n k).support_normed_eq.subset
    (lipBump n k).nonneg_normed (lipBump n k).integral_normed
    hH.continuous.aestronglyMeasurable fun x hx ↦ by
      rw [mem_ball] at hx
      calc dist (H x) (H a) ≤ L * dist x a := hH.dist_le_mul x a
        _ ≤ L * (2 / ((k : ℝ) + 2)) := by
          gcongr; exact hx.le
  rwa [Real.dist_eq] at h

theorem lipMollify_nonneg (k : ℕ) {H : (𝔼 n) → ℝ} (hH : ∀ a, 0 ≤ H a) (a : 𝔼 n) :
    0 ≤ lipMollify k H a := by
  rw [lipMollify, convolution_lsmul]
  exact integral_nonneg fun t ↦ smul_nonneg ((lipBump n k).nonneg_normed t) (hH _)

theorem lipMollify_eq_zero (k : ℕ) {H : (𝔼 n) → ℝ} (hHc : Continuous H) {c : 𝔼 n} {r : ℝ}
    (hH : ∀ a, r < dist a c → H a = 0) {a : 𝔼 n} (ha : r + 2 / ((k : ℝ) + 2) < dist a c) :
    lipMollify k H a = 0 := by
  have h := dist_convolution_le (μ := volume) (x₀ := a) (z₀ := (0 : ℝ)) (ε := 0) le_rfl
    (lipBump n k).support_normed_eq.subset (lipBump n k).nonneg_normed
    (lipBump n k).integral_normed hHc.aestronglyMeasurable fun x hx ↦ by
      rw [mem_ball, lipBump_rOut] at hx
      have := dist_triangle a x c
      rw [hH x (by rw [dist_comm] at hx; linarith), dist_self]
  rwa [dist_zero_right, norm_le_zero_iff] at h

/-- The differential of the mollification is the mollification of the a.e. differential. -/
theorem fderiv_lipMollify (k : ℕ) {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H)
    (a : 𝔼 n) :
    fderiv ℝ (lipMollify k H) a = ((lipBump n k).normed volume ⋆[lsmul ℝ ℝ, volume]
      fderiv ℝ H) a := by
  set ρ := (lipBump n k).normed volume with hρ
  have hρc : HasCompactSupport ρ := (lipBump n k).hasCompactSupport_normed
  have hρs : ContDiff ℝ ∞ ρ := (lipBump n k).contDiff_normed
  have hHl : LocallyIntegrable H volume := hH.continuous.locallyIntegrable
  have hcomm : lipMollify k H = H ⋆[lsmul ℝ ℝ, volume] ρ := by
    funext x
    rw [lipMollify, convolution_lsmul_swap, convolution_lsmul]
    congr 1; funext t; rw [smul_eq_mul, smul_eq_mul, mul_comm]
  have hd := hρc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hHl (hρs.of_le (by simp)) a
  have hDm : AEStronglyMeasurable (fderiv ℝ H) volume :=
    (measurable_fderiv ℝ H).aestronglyMeasurable
  have hDl : LocallyIntegrable (fderiv ℝ H) volume :=
    (memLp_top_of_bound hDm L (Eventually.of_forall fun x ↦
      norm_fderiv_le_of_lipschitz ℝ hH)).locallyIntegrable le_top
  have hex := hρc.convolutionExists_left (lsmul ℝ ℝ) hρs.continuous hDl a
  rw [hcomm, hd.fderiv]
  ext v
  rw [convolution_precompR_apply (lsmul ℝ ℝ) hHl (hρc.fderiv ℝ) (hρs.continuous_fderiv (by simp)) a v,
    convolution_lsmul, convolution_lsmul, ContinuousLinearMap.integral_apply
      (show Integrable (fun t ↦ ρ t • fderiv ℝ H (a - t)) volume from hex)]
  -- integration by parts against `g = ρ (a - ·)`
  set g : (𝔼 n) → ℝ := fun t ↦ ρ (a - t) with hg
  have hgs : ContDiff ℝ ∞ g := hρs.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport g := by
    have := hρc.comp_homeomorph (Homeomorph.subLeft a)
    exact this
  obtain ⟨D, hD⟩ := hgs.lipschitzWith_of_hasCompactSupport hgc (by simp)
  have hibp := hH.integral_lineDeriv_mul_eq (μ := volume) hD hgc v
  have hg' : ∀ t, lineDeriv ℝ g t (-v) = fderiv ℝ ρ (a - t) v := by
    intro t
    have h1 : HasFDerivAt g ((fderiv ℝ ρ (a - t)).comp (-ContinuousLinearMap.id ℝ (𝔼 n))) t := by
      have h2 : HasFDerivAt (fun t : 𝔼 n ↦ a - t) (-ContinuousLinearMap.id ℝ (𝔼 n)) t :=
        (hasFDerivAt_id t).const_sub a
      exact ((hρs.differentiable (by simp)) (a - t)).hasFDerivAt.comp t h2
    rw [h1.differentiableAt.lineDeriv_eq_fderiv, h1.fderiv]
    simp
  have hHd : ∀ᵐ t, lineDeriv ℝ H t v = fderiv ℝ H t v := by
    filter_upwards [hH.ae_differentiableAt (μ := volume)] with t ht
    exact ht.lineDeriv_eq_fderiv
  calc ∫ t, H t • fderiv ℝ ρ (a - t) v = ∫ t, lineDeriv ℝ g t (-v) * H t := by
        congr 1; funext t; rw [hg', smul_eq_mul, mul_comm]
    _ = ∫ t, lineDeriv ℝ H t v * g t := hibp.symm
    _ = ∫ t, fderiv ℝ H t v * ρ (a - t) := by
        refine integral_congr_ae ?_
        filter_upwards [hHd] with t ht
        rw [ht]
    _ = ∫ t, fderiv ℝ H (a - t) v * ρ (a - (a - t)) :=
        (integral_sub_left_eq_self (fun t ↦ fderiv ℝ H t v * ρ (a - t)) volume a).symm
    _ = ∫ t, (ρ t • fderiv ℝ H (a - t)) v := by
        congr 1; funext t; rw [sub_sub_cancel, _root_.smul_apply, smul_eq_mul,
          mul_comm]

theorem norm_fderiv_lipMollify_le (k : ℕ) {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H)
    (a : 𝔼 n) : ‖fderiv ℝ (lipMollify k H) a‖ ≤ L := by
  have h := dist_convolution_le (μ := volume) (x₀ := a) (z₀ := (0 : (𝔼 n) →L[ℝ] ℝ)) (ε := L)
    L.coe_nonneg (lipBump n k).support_normed_eq.subset (lipBump n k).nonneg_normed
    (lipBump n k).integral_normed (measurable_fderiv ℝ H).aestronglyMeasurable fun x _ ↦ by
      rw [dist_zero_right]; exact norm_fderiv_le_of_lipschitz ℝ hH
  rwa [dist_zero_right, ← fderiv_lipMollify k hH] at h

/-- **A.e. convergence of the mollified differentials.** -/
theorem ae_tendsto_fderiv_lipMollify {H : (𝔼 n) → ℝ} {L : ℝ≥0} (hH : LipschitzWith L H) :
    ∀ᵐ a, Tendsto (fun k ↦ fderiv ℝ (lipMollify k H) a) atTop (𝓝 (fderiv ℝ H a)) := by
  have hDm : AEStronglyMeasurable (fderiv ℝ H) volume :=
    (measurable_fderiv ℝ H).aestronglyMeasurable
  have hDl : LocallyIntegrable (fderiv ℝ H) volume :=
    (memLp_top_of_bound hDm L (Eventually.of_forall fun x ↦
      norm_fderiv_le_of_lipschitz ℝ hH)).locallyIntegrable le_top
  have hR : Tendsto (fun k : ℕ ↦ (lipBump n k).rOut) atTop (𝓝 0) := by
    simp only [lipBump_rOut]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := lipBump n) (l := atTop) (K := 2) hR (Eventually.of_forall fun k ↦ by
      show 2 / ((k : ℝ) + 2) ≤ 2 * (1 / ((k : ℝ) + 2))
      rw [mul_one_div]) hDl
  filter_upwards [h] with a ha
  simpa only [fderiv_lipMollify _ hH] using ha

end Euclid

/-! ### The chart step -/

section Chart

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

open scoped Classical in
/-- A function on the chart `φ_p`, transported to `M` (extended by `0` off the chart domain). -/
def chartLift (p : M) (G : (𝔼 n) → ℝ) (y : M) : ℝ :=
  if y ∈ (chartAt (𝔼 n) p).source then G (extChartAt 𝓘(ℝ, 𝔼 n) p y) else 0

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
theorem isCompact_chart_image (p : M) {c : 𝔼 n} {r : ℝ}
    (hsub : closedBall c r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).target) :
    IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) p).symm '' closedBall c r) :=
  (isCompact_closedBall c r).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hsub)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- A smooth `G` vanishing outside `B̄(c, r) ⊆ φ_p(target)` lifts to a smooth function on `M`
supported in `φ_p⁻¹(B̄(c, r))`. -/
theorem chartLift_spec (p : M) {G : (𝔼 n) → ℝ} (hG : ContDiff ℝ ∞ G) {c : 𝔼 n} {r : ℝ}
    (hsub : closedBall c r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).target)
    (hGz : ∀ a, r < dist a c → G a = 0) :
    CMDiff ∞ (chartLift p G) ∧
      tsupport (chartLift p G) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) p).symm '' closedBall c r := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) p with hφ
  set S := φ.symm '' closedBall c r with hS
  have hSc : IsClosed S := (isCompact_chart_image p hsub).isClosed
  have hzero : ∀ y ∉ S, chartLift p G y = 0 := by
    intro y hy
    unfold chartLift
    split_ifs with hys
    · refine hGz _ (lt_of_not_ge fun hle ↦ hy ⟨φ y, hle, ?_⟩)
      exact φ.left_inv (by rwa [hφ, extChartAt_source])
    · rfl
  refine ⟨fun y ↦ ?_, closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (hzero y h)) hSc⟩
  by_cases hy : y ∈ (chartAt (𝔼 n) p).source
  · refine (hG.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (𝔼 n) p).open_source.mem_nhds hy] with z hz
    simp [chartLift, hz]
  · have hyS : y ∉ S := fun h ↦ by
      obtain ⟨a, ha, rfl⟩ := h
      exact hy (by rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact φ.map_target (hsub ha))
    refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hSc.isOpen_compl.mem_nhds hyS] with z hz
    exact hzero z hz

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem chartLift_of_mem {p : M} (G : (𝔼 n) → ℝ) {y : M} (hy : y ∈ (chartAt (𝔼 n) p).source) :
    chartLift p G y = G (extChartAt 𝓘(ℝ, 𝔼 n) p y) := by
  simp [chartLift, hy]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Gradient differences of functions read in a good chart ball are controlled by the
differences of their chart differentials. -/
theorem norm_rgrad_sub_le_chart {p : M} {ρ : ℝ}
    (hmet : ∀ a ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ, ∀ v : 𝔼 n,
      cutNorm p v ^ 2 ≤ 2 * chartMetric p a v v)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hK : ∀ X : 𝔼 n, ‖X‖ ≤ K₀ * cutNorm p X) {y : M}
    (hy : y ∈ (chartAt (𝔼 n) p).source)
    (hyB : extChartAt 𝓘(ℝ, 𝔼 n) p y ∈ ball (extChartAt 𝓘(ℝ, 𝔼 n) p p) ρ)
    {f₁ f₂ : M → ℝ} {G₁ G₂ : (𝔼 n) → ℝ}
    (h₁ : DifferentiableAt ℝ G₁ (extChartAt 𝓘(ℝ, 𝔼 n) p y))
    (h₂ : DifferentiableAt ℝ G₂ (extChartAt 𝓘(ℝ, 𝔼 n) p y))
    (e₁ : f₁ =ᶠ[𝓝 y] G₁ ∘ extChartAt 𝓘(ℝ, 𝔼 n) p) (e₂ : f₂ =ᶠ[𝓝 y] G₂ ∘ extChartAt 𝓘(ℝ, 𝔼 n) p) :
    ‖rgrad (E := 𝔼 n) f₁ y - rgrad (E := 𝔼 n) f₂ y‖ ≤
      √2 * K₀ * ‖fderiv ℝ G₁ (extChartAt 𝓘(ℝ, 𝔼 n) p y) -
        fderiv ℝ G₂ (extChartAt 𝓘(ℝ, 𝔼 n) p y)‖ := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) p with hφ
  set D := fderiv ℝ G₁ (φ y) - fderiv ℝ G₂ (φ y) with hD
  rw [rgrad, rgrad, ← map_sub, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [_root_.sub_apply, mvfderiv_congr_of_eventuallyEq e₁ w,
    mvfderiv_congr_of_eventuallyEq e₂ w, mvfderiv_comp_extChartAt_apply hy h₁,
    mvfderiv_comp_extChartAt_apply hy h₂]
  set X := tangentCoordChange 𝓘(ℝ, 𝔼 n) y p y w
  have hnorm : cutNorm p X ^ 2 ≤ 2 * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w ^ 2 := by
    have hm := hmet (φ y) hyB X
    have hi : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w w = chartMetric p (φ y) X X :=
      inner_eq_chartMetric hy w w
    rw [← hi, @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) y)] at hm
    exact hm
  have hnorm' : cutNorm p X ≤ √2 * ‖w‖ := by
    have hsq : (√2 * ‖w‖) ^ 2 = 2 * ‖w‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    refine (pow_le_pow_iff_left₀ (cutNorm_nonneg _ _) (by positivity) two_ne_zero).mp ?_
    rw [hsq]; exact hnorm
  have h1 : fderiv ℝ G₁ (φ y) X - fderiv ℝ G₂ (φ y) X = D X := by
    rw [hD, _root_.sub_apply]
  rw [h1, Real.norm_eq_abs, ← Real.norm_eq_abs]
  calc ‖D X‖ ≤ ‖D‖ * ‖X‖ := D.le_opNorm X
    _ ≤ ‖D‖ * (K₀ * (√2 * ‖w‖)) :=
        mul_le_mul_of_nonneg_left ((hK X).trans (mul_le_mul_of_nonneg_left hnorm' hK₀))
          (norm_nonneg _)
    _ = √2 * K₀ * ‖D‖ * ‖w‖ := by ring

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] {μ : Measure M}

theorem aestronglyMeasurable_norm_rgrad_sub_sq (f g : M → ℝ) :
    AEStronglyMeasurable (fun y ↦ ‖rgrad (E := 𝔼 n) f y - rgrad (E := 𝔼 n) g y‖ ^ 2) μ := by
  have h := (((aemeasurable_inner_rgrad (n := n) (μ := μ) f f).sub
    ((aemeasurable_inner_rgrad (n := n) (μ := μ) f g).const_mul 2)).add
      (aemeasurable_inner_rgrad (n := n) (μ := μ) g g)).aestronglyMeasurable
  refine h.congr (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

end Chart

end IntermediateCurvature
