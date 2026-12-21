module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import IntermediateCurvature.PDE.Dirichlet2
public import IntermediateCurvature.Analysis.LaplacianComparisonDist2
public import IntermediateCurvature.Analysis.LipSmoothing2
public import IntermediateCurvature.Analysis.LipNullSet
public import IntermediateCurvature.Foundations.RiemannianVolumeCover

/-!
# Gaussian barrier, chart balls and small lemmas

* `smpBarrier α R c ξ = exp(-α |ξ - c|²) - exp(-α R²)` on Euclidean space, with its gradient
  `smpBarrierGrad`, the derivative `smpBarrierHess` of the gradient, the trace formula
  `trace_comp_smpBarrierHess` and the lower bound `smp_expr_lower` for
  `tr (Q ∘ Hess) + ℓ` (a pure inequality, `Q` positive on `ξ`);
* `chartBall x₀ ξ₀ r`: the ball of radius `r` in the preferred chart at `x₀`; open, relatively
  compact, with frontier on the coordinate sphere (`frontier_chartBall`), and `closure ≠ univ` when
  `1 ≤ n` (`closure_chartBall_ne_univ`);
* `locallyLipschitzOn_of_contMDiff`, `isDistSubsolOn_congr`, `contMDiff_mul_comp_extChartAt`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Euclid

variable {n : ℕ}

/-- The Gaussian barrier `exp(-α |ξ - c|²) - exp(-α R²)` on Euclidean space. -/
def smpBarrier (α R : ℝ) (c : (𝔼 n)) (ξ : (𝔼 n)) : ℝ :=
  Real.exp (-α * ‖ξ - c‖ ^ 2) - Real.exp (-α * R ^ 2)

/-- Its gradient `-2α exp(-α |ξ - c|²) (ξ - c)`. -/
def smpBarrierGrad (α : ℝ) (c : (𝔼 n)) (ξ : (𝔼 n)) : (𝔼 n) :=
  (-2 * α * Real.exp (-α * ‖ξ - c‖ ^ 2)) • (ξ - c)

theorem contDiff_smpBarrier (α R : ℝ) (c : (𝔼 n)) : ContDiff ℝ ∞ (smpBarrier α R c) := by
  have h : ContDiff ℝ ∞ (fun ξ : (𝔼 n) ↦ ‖ξ - c‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  unfold smpBarrier
  fun_prop

theorem hasGradientAt_smpBarrier (α R : ℝ) (c ξ : (𝔼 n)) :
    HasGradientAt (smpBarrier α R c) (smpBarrierGrad α c ξ) ξ := by
  have h1 := ((hasFDerivAt_id ξ).sub_const c).norm_sq
  have h2 := ((h1.const_mul (-α)).exp).sub_const (Real.exp (-α * R ^ 2))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine HasFDerivAt.congr_fderiv h2 ?_
  ext a
  simp [smpBarrierGrad, InnerProductSpace.toDual_apply_apply]
  ring

/-- The derivative of the gradient field: `a ↦ -2α e a + 4α² e ⟪ξ - c, a⟫ (ξ - c)`. -/
def smpBarrierHess (α : ℝ) (c ξ : (𝔼 n)) : (𝔼 n) →L[ℝ] (𝔼 n) :=
  (-2 * α * Real.exp (-α * ‖ξ - c‖ ^ 2)) • ContinuousLinearMap.id ℝ (𝔼 n) +
    ((4 * α ^ 2 * Real.exp (-α * ‖ξ - c‖ ^ 2)) • innerSL ℝ (ξ - c)).smulRight (ξ - c)

theorem hasFDerivAt_smpBarrierGrad (α : ℝ) (c ξ : (𝔼 n)) :
    HasFDerivAt (smpBarrierGrad α c) (smpBarrierHess α c ξ) ξ := by
  have h1 := ((hasFDerivAt_id ξ).sub_const c).norm_sq
  have h2 := ((h1.const_mul (-α)).exp).const_mul (-2 * α)
  have h3 := h2.smul ((hasFDerivAt_id ξ).sub_const c)
  refine HasFDerivAt.congr_fderiv h3 ?_
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp only [smpBarrierHess, id_eq, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]
  module

theorem trace_comp_smpBarrierHess (Q : (𝔼 n) →L[ℝ] (𝔼 n)) (α : ℝ) (c ξ : (𝔼 n)) :
    LinearMap.trace ℝ (𝔼 n) (Q.comp (smpBarrierHess α c ξ)).toLinearMap =
      (-2 * α * Real.exp (-α * ‖ξ - c‖ ^ 2)) * LinearMap.trace ℝ (𝔼 n) Q.toLinearMap +
        (4 * α ^ 2 * Real.exp (-α * ‖ξ - c‖ ^ 2)) * ⟪ξ - c, Q (ξ - c)⟫ := by
  have h : (Q.comp (smpBarrierHess α c ξ)).toLinearMap =
      (-2 * α * Real.exp (-α * ‖ξ - c‖ ^ 2)) • Q.toLinearMap +
        ((4 * α ^ 2 * Real.exp (-α * ‖ξ - c‖ ^ 2)) • (innerSL ℝ (ξ - c)).toLinearMap).smulRight
          (Q (ξ - c)) := by
    refine LinearMap.ext fun a ↦ ?_
    simp [smpBarrierHess]
  rw [h, map_add, map_smul, LinearMap.trace_smulRight]
  simp only [smul_eq_mul, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]

/-- `|tr T| ≤ n ‖T‖`. -/
theorem abs_trace_le (T : (𝔼 n) →L[ℝ] (𝔼 n)) :
    |LinearMap.trace ℝ (𝔼 n) T.toLinearMap| ≤ n * ‖T‖ := by
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |⟪(EuclideanSpace.basisFun (Fin n) ℝ) i, T.toLinearMap ((EuclideanSpace.basisFun (Fin n) ℝ) i)⟫|
      ≤ ∑ _i : Fin n, ‖T‖ := Finset.sum_le_sum fun i _ ↦ by
        refine (abs_real_inner_le_norm _ _).trans ?_
        simp only [OrthonormalBasis.norm_eq_one, one_mul]
        exact T.le_opNorm _ |>.trans (by simp)
    _ = n * ‖T‖ := by simp

theorem norm_smpBarrierGrad {α : ℝ} (hα : 0 < α) (c ξ : (𝔼 n)) :
    ‖smpBarrierGrad α c ξ‖ = 2 * α * Real.exp (-α * ‖ξ - c‖ ^ 2) * ‖ξ - c‖ := by
  rw [smpBarrierGrad, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
    have := Real.exp_pos (-α * ‖ξ - c‖ ^ 2); nlinarith)]
  ring

/-- Lower bound for the Laplacian of the Gaussian barrier in a chart. -/
theorem smp_expr_lower (Q : (𝔼 n) →L[ℝ] (𝔼 n)) {lam CQ Cl α : ℝ} (hα : 0 < α)
    (hlam : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪Q ξ, ξ⟫) (hCQ : ‖Q‖ ≤ CQ) (c ξ : (𝔼 n)) {ℓ : ℝ}
    (hℓ : |ℓ| ≤ Cl * ‖smpBarrierGrad α c ξ‖) :
    Real.exp (-α * ‖ξ - c‖ ^ 2) * (2 * α) *
        (2 * α * lam * ‖ξ - c‖ ^ 2 - n * CQ - Cl * ‖ξ - c‖) ≤
      LinearMap.trace ℝ (𝔼 n) (Q.comp (smpBarrierHess α c ξ)).toLinearMap + ℓ := by
  rw [trace_comp_smpBarrierHess, norm_smpBarrierGrad hα] at *
  set e := Real.exp (-α * ‖ξ - c‖ ^ 2) with he
  have he0 : 0 < e := Real.exp_pos _
  have h1 : |LinearMap.trace ℝ (𝔼 n) Q.toLinearMap| ≤ n * CQ :=
    (abs_trace_le Q).trans (mul_le_mul_of_nonneg_left hCQ (Nat.cast_nonneg n))
  have h2 : lam * ‖ξ - c‖ ^ 2 ≤ ⟪ξ - c, Q (ξ - c)⟫ := by
    rw [real_inner_comm]; exact hlam _
  have h3 := (abs_le.mp hℓ).1
  have h4 := (abs_le.mp h1).2
  have h5 : 0 < e * α := mul_pos he0 hα
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * α ^ 2 * e by positivity),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * α * e by positivity)]

end Euclid

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]

/-! ### Chart balls -/

/-- The chart ball `{x ∈ source | |φ x - ξ₀| < r}` of the preferred chart at `x₀`. -/
def chartBall (x₀ : M) (ξ₀ : (𝔼 n)) (r : ℝ) : Set M :=
  (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source ∩ extChartAt 𝓘(ℝ, 𝔼 n) x₀ ⁻¹' ball ξ₀ r

theorem isOpen_chartBall (x₀ : M) (ξ₀ : (𝔼 n)) (r : ℝ) : IsOpen (chartBall x₀ ξ₀ r) :=
  (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) isOpen_ball

theorem symm_mem_chartBall {x₀ : M} {ξ₀ ξ : (𝔼 n)} {r : ℝ}
    (hξ : ξ ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (h : ξ ∈ ball ξ₀ r) :
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ξ ∈ chartBall x₀ ξ₀ r :=
  ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hξ, by
    show extChartAt 𝓘(ℝ, 𝔼 n) x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm ξ) ∈ ball ξ₀ r
    rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hξ]; exact h⟩

theorem chartBall_subset_image {x₀ : M} {ξ₀ : (𝔼 n)} {r : ℝ} :
    chartBall x₀ ξ₀ r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' closedBall ξ₀ r := fun _ hx ↦
  ⟨_, ball_subset_closedBall hx.2, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hx.1⟩

theorem closure_chartBall_subset {x₀ : M} {ξ₀ : (𝔼 n)} {r : ℝ}
    (hr : closedBall ξ₀ r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    closure (chartBall x₀ ξ₀ r) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' closedBall ξ₀ r :=
  closure_minimal chartBall_subset_image
    ((isCompact_closedBall ξ₀ r).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hr)).isClosed

theorem isCompact_closure_chartBall {x₀ : M} {ξ₀ : (𝔼 n)} {r : ℝ}
    (hr : closedBall ξ₀ r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    IsCompact (closure (chartBall x₀ ξ₀ r)) :=
  ((isCompact_closedBall ξ₀ r).image_of_continuousOn
    ((continuousOn_extChartAt_symm x₀).mono hr)).of_isClosed_subset isClosed_closure
    (closure_chartBall_subset hr)

/-- A point of the frontier of a chart ball lies in the chart domain on the sphere. -/
theorem frontier_chartBall {x₀ : M} {ξ₀ : (𝔼 n)} {r : ℝ}
    (hr : closedBall ξ₀ r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) {x : M}
    (hx : x ∈ frontier (chartBall x₀ ξ₀ r)) :
    x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source ∧ ‖extChartAt 𝓘(ℝ, 𝔼 n) x₀ x - ξ₀‖ = r := by
  rw [(isOpen_chartBall x₀ ξ₀ r).frontier_eq] at hx
  obtain ⟨ξ, hξ, rfl⟩ := closure_chartBall_subset hr hx.1
  have hξt := hr hξ
  have hs := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hξt
  refine ⟨hs, ?_⟩
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hξt]
  refine le_antisymm (by simpa [dist_eq_norm] using hξ) ?_
  by_contra hlt
  exact hx.2 (symm_mem_chartBall hξt (by simpa [dist_eq_norm] using not_le.mp hlt))

variable [ConnectedSpace M] in
theorem closure_chartBall_ne_univ (hn : 1 ≤ n) {x₀ : M} {ξ₀ : (𝔼 n)} {r : ℝ}
    (hr : closedBall ξ₀ r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    closure (chartBall x₀ ξ₀ r) ≠ univ := by
  intro h
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  have hsub : ∀ x : M, ∃ ξ ∈ closedBall ξ₀ r, φ.symm ξ = x := fun x ↦
    closure_chartBall_subset hr (h ▸ mem_univ x)
  have hsrc : ∀ x : M, x ∈ φ.source := fun x ↦ by
    obtain ⟨ξ, hξ, rfl⟩ := hsub x; exact φ.map_target (hr hξ)
  have hrange : ∀ x : M, φ x ∈ closedBall ξ₀ r := fun x ↦ by
    obtain ⟨ξ, hξ, rfl⟩ := hsub x; rwa [φ.right_inv (hr hξ)]
  have hcpt : IsCompact (univ : Set M) := h ▸ isCompact_closure_chartBall hr
  have hT : IsClopen φ.target := by
    have : φ.target = φ '' univ := by
      ext ξ; constructor
      · intro hξ; exact ⟨φ.symm ξ, mem_univ _, φ.right_inv hξ⟩
      · rintro ⟨x, -, rfl⟩; exact φ.map_source (hsrc x)
    rw [this]
    exact ⟨(hcpt.image_of_continuousOn ((continuousOn_extChartAt x₀).mono
      fun x _ ↦ hsrc x)).isClosed, by rw [← this]; exact isOpen_extChartAt_target x₀⟩
  have : Nonempty M := ConnectedSpace.toNonempty
  obtain ⟨x₁⟩ := ‹Nonempty M›
  have huniv : φ.target = univ := hT.eq_univ ⟨φ x₁, φ.map_source (hsrc x₁)⟩
  have : NeZero n := ⟨by omega⟩
  have hb : Bornology.IsBounded (univ : Set (𝔼 n)) := (isBounded_closedBall (x := ξ₀) (r := r)).subset
    fun ξ _ ↦ by
      have hξt : ξ ∈ φ.target := huniv ▸ mem_univ ξ
      rw [← φ.right_inv hξt]; exact hrange _
  exact NormedSpace.unbounded_univ ℝ (𝔼 n) hb


variable [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

/-- `η · (W ∘ φ)` is smooth for `η` smooth with `tsupport η` inside the chart domain. -/
theorem contMDiff_mul_comp_extChartAt (x₀ : M) {η : M → ℝ} (hη : CMDiff ∞ η)
    (hηO : tsupport η ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) {W : (𝔼 n) → ℝ}
    (hW : ContDiff ℝ ∞ W) : CMDiff ∞ (fun x ↦ η x * W (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x)) := by
  intro x
  by_cases hx : x ∈ tsupport η
  · have hxs : x ∈ (chartAt (𝔼 n) x₀).source := by
      have := hηO hx; rwa [extChartAt_source] at this
    exact (hη x).mul (ContMDiffAt.comp (I' := 𝓘(ℝ, 𝔼 n)) x hW.contMDiff.contMDiffAt
      (contMDiffAt_extChartAt' hxs))
  · have : (fun y ↦ η y * W (extChartAt 𝓘(ℝ, 𝔼 n) x₀ y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact contMDiffAt_const.congr_of_eventuallyEq this

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- Smooth functions are locally Lipschitz. -/
theorem locallyLipschitzOn_of_contMDiff {w : M → ℝ} (hw : CMDiff ∞ w) (s : Set M) :
    LocallyLipschitzOn s w := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  intro x hx
  obtain ⟨η, hη, hηc, -, -, W, hWo, hKW, hW1⟩ :=
    PDE.exists_cutoff_manifold (E := 𝔼 n) (isCompact_singleton (x := x)) isOpen_univ
      (subset_univ _)
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_contMDiff (n := n) (f := fun y ↦ η y * w y)
    (fun y ↦ (hη y).mul (hw y)) (hηc.mul_right)
  refine ⟨L, W, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds (hKW (mem_singleton x))), ?_⟩
  intro a ha b hb
  have := hL a b
  simpa only [hW1 a ha, hW1 b hb, one_mul] using this

variable [MeasurableSpace M] {μ : Measure M} in
omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- `IsDistSubsolOn` only depends on the germ of the function at every point of `Ω`. -/
theorem isDistSubsolOn_congr {Ω : Set M} {F F' : M → ℝ} (h : ∀ y ∈ Ω, F =ᶠ[𝓝 y] F') {c : ℝ}
    (hF : IsDistSubsolOn (n := n) μ Ω F c) : IsDistSubsolOn (n := n) μ Ω F' c := by
  intro ψ hψ hψc hψΩ hψ0
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)) (hF ψ hψ hψc hψΩ hψ0)
  by_cases hy : y ∈ tsupport ψ
  · simp only [rgrad_congr_of_eventuallyEq (h y (hψΩ hy)).symm]
  · simp only [IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right]

end RicciGeometry
