module

public import RicciGeometry.Splitting.CGBusemann
public import RicciGeometry.Splitting.CGRay
public import RicciGeometry.Splitting.CGBusemannLaplacianAux
public import RicciGeometry.Splitting.RicciLimitLowDim
public import IntermediateCurvature.Splitting.Hessian

/-!
# Theorem 12.12: the Laplacian of a Busemann function (lecture notes, p. 66)

Printed: "Let `(Mⁿ, g)` be complete, with `Ric ≥ -(n - 1) k`, where `k ≥ 0`.  Let `γ` be a ray, and
`b_γ` its Busemann function.  Then `Δ b_γ ≤ (n - 1) √k` distributionally on `M`."

* `busemann_laplacian_le` — for every smooth `φ ≥ 0` with compact support,
  `∫ b_γ Δφ ≤ (n - 1) √k ∫ φ`.  `M` is connected (off the component of `γ`, `b_γ` is the
  junk value of a divergent limit), complete, with its Riemannian volume `μ`; `γ` is a ray in the
  printed sense (`IsGeodesicRay`).

Proof: for `t` large the far point `γ(t)` is at distance
`≥ t - R` from `tsupport φ`; the pinned far-point comparison `integral_inner_rgrad_distFn_ge_of_le`
(with `κ = (n - 1) k`, `√((n - 1) κ) = (n - 1) √k`) and Green's identity
(`integral_inner_rgrad_distFn_eq_neg`, `∫ Δφ = 0`) give
`∫ b_t Δφ ≤ ((n - 1)/(t - R) + (n - 1) √k) ∫ φ`; dominated convergence (`|b_t| ≤ d(·, γ 0)`)
passes to the limit along `t = j ∈ ℕ`.  The case `n = 0` is vacuous (a point has no ray).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section CGBL

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- `b_t = d(γ(t), ·) - t`. -/
theorem busemannApprox_eq_distFn [ConnectedSpace M] (γ : ℝ≥0 → M) (t : ℝ≥0) (y : M) :
    distFn (γ t) y = busemannApprox γ t y + t := by
  unfold busemannApprox distFn
  rw [edist_comm]
  ring

/-- **Theorem 12.12** (p. 66).  Let `(Mⁿ, g)` be complete and connected with
`Ric ≥ -(n - 1) k`, `k ≥ 0`, `γ` a ray, `b_γ` its Busemann function.  Then `Δ b_γ ≤ (n - 1) √k`
distributionally: `∫ b_γ Δφ ≤ (n - 1) √k ∫ φ` for every smooth `φ ≥ 0` with compact support. -/
theorem busemann_laplacian_le [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M]
    [BorelSpace M] {k : ℝ} (hk : 0 ≤ k) (hRic : RicciGE n M (-(((n : ℝ) - 1) * k)))
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {γ : ℝ≥0 → M}
    (hγ : IsGeodesicRay (n := n) γ) {φ : M → ℝ} (hφ : CMDiff ∞ φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, busemann γ x * rlap (𝔼 n) φ x ∂μ ≤ ((n : ℝ) - 1) * √k * ∫ x, φ x ∂μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have h1 := hγ.2 1
    rw [eq_of_finrank_zero_manifold (γ 1) (γ 0), edist_self] at h1
    simp at h1
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hκ : 0 ≤ ((n : ℝ) - 1) * k := mul_nonneg hn1 hk
  set c : ℝ := ((n : ℝ) - 1) * √k with hcdef
  have hc : √(((n : ℝ) - 1) * (((n : ℝ) - 1) * k)) = c := by
    have : ((n : ℝ) - 1) * (((n : ℝ) - 1) * k) = c ^ 2 := by
      rw [hcdef, mul_pow, Real.sq_sqrt hk]; ring
    rw [this, Real.sqrt_sq (mul_nonneg hn1 (Real.sqrt_nonneg _))]
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hγ' : IsRay (X := MetricOf M) (fun t ↦ toMetricOf (γ t)) := isGeodesicRay_iff.1 hγ
  obtain ⟨R, hR⟩ := hφc.isCompact.bddAbove_image (continuous_distFn (γ 0)).continuousOn
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contMDiff hφ hφc
  have hφ2 : CMDiff 2 φ := hφ.of_le (by simp)
  have hΔc : Continuous (rlap (𝔼 n) φ) := continuous_rlap hφ2
  have hΔcs : HasCompactSupport (rlap (𝔼 n) φ) :=
    HasCompactSupport.intro hφc.isCompact fun y hy ↦ PDE.rlap_eq_zero_of_notMem_tsupport hy
  have hΔ0 : ∫ y, rlap (𝔼 n) φ y ∂μ = 0 := integral_rlap_eq_zero hμ hφ2 hφc
  have hbc : ∀ t : ℝ≥0, Continuous (busemannApprox γ t) := fun t ↦ by
    have : busemannApprox γ t = fun y ↦ distFn (γ t) y - t := funext fun y ↦ by
      rw [busemannApprox_eq_distFn γ t y]; ring
    rw [this]
    exact (continuous_distFn (γ t)).sub continuous_const
  have hint : ∀ f : M → ℝ, Continuous f → Integrable (fun y ↦ f y * rlap (𝔼 n) φ y) μ :=
    fun f hf ↦ (hf.mul hΔc).integrable_of_hasCompactSupport (hΔcs.mul_left (f := f))
  -- the inequality for large `t`
  have key : ∀ t : ℝ≥0, R + 1 ≤ (t : ℝ) →
      ∫ x, busemannApprox γ t x * rlap (𝔼 n) φ x ∂μ ≤
        (((n : ℝ) - 1) / ((t : ℝ) - R) + c) * ∫ x, φ x ∂μ := by
    intro t ht
    have hρ : 0 < (t : ℝ) - R := by linarith
    have hsupp : ∀ y ∈ tsupport φ, (t : ℝ) - R ≤ distFn (γ t) y := by
      intro y hy
      have h1 := dist_triangle (toMetricOf (γ t)) (toMetricOf y) (toMetricOf (γ 0))
      have h2 := hγ'.dist_zero t
      have h3 : dist (toMetricOf y) (toMetricOf (γ 0)) ≤ R := by
        have := hR ⟨y, hy, rfl⟩
        simp only [distFn] at this
        rw [dist_toMetricOf, edist_comm]
        exact this
      have h4 : dist (toMetricOf (γ t)) (toMetricOf y) = distFn (γ t) y := rfl
      linarith
    have H := integral_inner_rgrad_distFn_ge_of_le (n := n) hn hμ hκ hRic (γ t) hK hφc hφ0 hρ
      hsupp
    rw [hc, integral_inner_rgrad_distFn_eq_neg hμ (γ t) hφ hφc, neg_le_neg_iff] at H
    have hΔi : Integrable (rlap (𝔼 n) φ) μ := hΔc.integrable_of_hasCompactSupport hΔcs
    have hb : ∫ x, busemannApprox γ t x * rlap (𝔼 n) φ x ∂μ =
        ∫ x, distFn (γ t) x * rlap (𝔼 n) φ x ∂μ := by
      have h1 : ∫ x, distFn (γ t) x * rlap (𝔼 n) φ x ∂μ =
          ∫ x, (busemannApprox γ t x * rlap (𝔼 n) φ x + (t : ℝ) * rlap (𝔼 n) φ x) ∂μ := by
        congr 1; funext x; rw [busemannApprox_eq_distFn γ t x]; ring
      rw [h1, integral_add (hint _ (hbc t)) (hΔi.const_mul (t : ℝ)), integral_const_mul, hΔ0,
        mul_zero, add_zero]
    rw [hb]
    exact H
  have hlim : Tendsto (fun j : ℕ ↦ ∫ x, busemannApprox γ (j : ℝ≥0) x * rlap (𝔼 n) φ x ∂μ) atTop
      (𝓝 (∫ x, busemann γ x * rlap (𝔼 n) φ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ distFn (γ 0) y * ‖rlap (𝔼 n) φ y‖) (fun j ↦ (hint _ (hbc _)).aestronglyMeasurable)
      ?_ ?_ ?_
    · exact ((continuous_distFn _).mul hΔc.norm).integrable_of_hasCompactSupport
        (hΔcs.norm.mul_left (f := fun y ↦ distFn (γ 0) y))
    · intro j
      refine Eventually.of_forall fun y ↦ ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h := abs_busemannApprox_le hγ' (j : ℝ≥0) (toMetricOf y)
      have e : dist (toMetricOf y) (toMetricOf (γ 0)) = distFn (γ 0) y := by
        rw [dist_toMetricOf, distFn, edist_comm]
      rw [Real.norm_eq_abs]
      calc |busemannApprox γ (j : ℝ≥0) y|
          = |busemannApprox (fun t ↦ toMetricOf (γ t)) (j : ℝ≥0) (toMetricOf y)| := rfl
        _ ≤ _ := h
        _ = _ := e
    · refine Eventually.of_forall fun y ↦ ?_
      exact ((tendsto_busemann hγ' (toMetricOf y)).comp tendsto_natCast_atTop_atTop).mul_const _
  have hdiv : Tendsto (fun j : ℕ ↦ (j : ℝ) - R) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-R) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim2 : Tendsto (fun j : ℕ ↦ (((n : ℝ) - 1) / ((j : ℝ) - R) + c) * ∫ x, φ x ∂μ) atTop
      (𝓝 (c * ∫ x, φ x ∂μ)) := by
    have h := (((tendsto_const_nhds (x := (n : ℝ) - 1)).div_atTop hdiv).add_const c).mul_const
      (∫ x, φ x ∂μ)
    rwa [zero_add] at h
  refine le_of_tendsto_of_tendsto hlim hlim2 ?_
  filter_upwards [eventually_ge_atTop ⌈R + 1⌉₊] with j hj
  have hj' : R + 1 ≤ (((j : ℝ≥0)) : ℝ) := by
    rw [NNReal.coe_natCast]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have h := key (j : ℝ≥0) hj'
  rwa [NNReal.coe_natCast] at h

end CGBL

end RicciGeometry
