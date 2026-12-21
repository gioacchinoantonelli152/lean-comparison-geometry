module

public import RicciGeometry.Analysis.WeakSobolevChain
public import IntermediateCurvature.PDE.ChartTransfer2
public import IntermediateCurvature.PDE.Local
public import IntermediateCurvature.PDE.WeakDeriv
public import IntermediateCurvature.Analysis.ChartIntegral
public import IntermediateCurvature.Analysis.DivergenceTheorem

/-!
# `W^{1,2}`: product rule with a test function and the chart coordinates of a weak gradient

* `MemW12On.smooth_mul`: `ψ u ∈ W^{1,2}(Ω)` with gradient `ψ V + u ∇ψ` for a smooth `ψ` with
  compact support in `Ω`.
* `chartCoGrad x₀ W y`: the coordinates `(⟪W, ∂_i⟫)_i` of a section `W` in the preferred chart at `x₀`
  (the covariant components `g_{ij} W^j`), with `⟪chartCoGrad x₀ W y, v⟫ = ⟪W z, Dφ⁻¹(y) v⟫`.
* `norm_sq_eq_chartQ`: `‖w‖² = ⟪Q g(w), g(w)⟫` (and its polarization), `Q = g^{ij}`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

section Product

variable {μ : Measure M} {Ω : Set M} {u : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}

/-- **Product rule in `W^{1,2}`** (LMS step 1): for `ψ` smooth with compact support in the open set
`Ω`, `ψ u ∈ L²`, `ψ V + u ∇ψ` is a weak gradient of `ψ u`, and it is square integrable. -/
theorem memW12_smooth_mul (hμ : IsRiemannianVolume n M μ) (hΩ : IsOpen Ω)
    (hu : MemLp u 2 (μ.restrict Ω)) (hV : RicciGeometry.HasWeakGradOn μ Ω u V)
    (hV2 : Integrable (fun x ↦ ‖V x‖ ^ 2) (μ.restrict Ω)) {ψ : M → ℝ} (hψ : CMDiff ∞ ψ)
    (hc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    MemLp (fun x ↦ ψ x * u x) 2 (μ.restrict Ω) ∧
      RicciGeometry.HasWeakGradOn μ Ω (fun x ↦ ψ x * u x)
        (fun x ↦ ψ x • V x + u x • rgrad (E := 𝔼 n) ψ x) ∧
      Integrable (fun x ↦ ‖ψ x • V x + u x • rgrad (E := 𝔼 n) ψ x‖ ^ 2) (μ.restrict Ω) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hloc : LocallyIntegrableOn u Ω μ := locallyIntegrableOn_of_memLp hΩ hu
  have hψc : Continuous ψ := hψ.continuous
  obtain ⟨C, hC⟩ := hψc.bounded_above_of_compact_support hc
  have hgr : CMDiff 1 (T% (rgrad (E := 𝔼 n) ψ)) := (cmdiff_infty_rgrad hψ).of_le (by simp)
  have hn2 : Continuous fun x ↦ ‖rgrad (E := 𝔼 n) ψ x‖ ^ 2 :=
    (continuous_inner_sections hgr hgr).congr fun z ↦ real_inner_self_eq_norm_sq _
  have hn2c : HasCompactSupport fun x ↦ ‖rgrad (E := 𝔼 n) ψ x‖ ^ 2 :=
    HasCompactSupport.intro hc fun x hx ↦ by simp [IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport hx]
  obtain ⟨C₂, hC₂⟩ := hn2.bounded_above_of_compact_support hn2c
  have hum : AEStronglyMeasurable u (μ.restrict Ω) := hu.aestronglyMeasurable
  have hpair : AEStronglyMeasurable (fun x ↦ ⟪V x, rgrad (E := 𝔼 n) ψ x⟫) (μ.restrict Ω) :=
    (hV _ (isTestFieldOn_rgrad hψ hc hψΩ)).1.aestronglyMeasurable.restrict
  have hmeas : AEStronglyMeasurable (fun x ↦ ψ x * u x) (μ.restrict Ω) :=
    hψc.aestronglyMeasurable.mul hum
  refine ⟨?_, hV.smooth_mul hloc hψ, ?_⟩
  · refine hu.of_le_mul (c := C) hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  · have hexp : ∀ x, ‖ψ x • V x + u x • rgrad (E := 𝔼 n) ψ x‖ ^ 2 =
        ψ x ^ 2 * ‖V x‖ ^ 2 + 2 * (ψ x * u x) * ⟪V x, rgrad (E := 𝔼 n) ψ x⟫ +
          u x ^ 2 * ‖rgrad (E := 𝔼 n) ψ x‖ ^ 2 := fun x ↦ by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hm : AEStronglyMeasurable
        (fun x ↦ ‖ψ x • V x + u x • rgrad (E := 𝔼 n) ψ x‖ ^ 2) (μ.restrict Ω) := by
      simp_rw [hexp]
      exact (((hψc.pow 2).aestronglyMeasurable.mul hV2.1).add
        ((hmeas.const_mul 2).mul hpair)).add (hum.pow 2 |>.mul hn2.aestronglyMeasurable)
    have hI : Integrable (fun x ↦ 2 * C ^ 2 * ‖V x‖ ^ 2 + 2 * C₂ * u x ^ 2) (μ.restrict Ω) :=
      (hV2.const_mul _).add (hu.integrable_sq.const_mul _)
    refine hI.mono' hm (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖ψ x • V x‖ ≤ |C| * ‖V x‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (norm_nonneg _)
    have h2 : ‖u x • rgrad (E := 𝔼 n) ψ x‖ ^ 2 ≤ C₂ * u x ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by simpa using hC₂ x)) (sq_nonneg _)
    have h3 := norm_add_le (ψ x • V x) (u x • rgrad (E := 𝔼 n) ψ x)
    have h1' : ‖ψ x • V x‖ ^ 2 ≤ C ^ 2 * ‖V x‖ ^ 2 := by
      calc ‖ψ x • V x‖ ^ 2 ≤ (|C| * ‖V x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C ^ 2 * ‖V x‖ ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖ψ x • V x‖ - ‖u x • rgrad (E := 𝔼 n) ψ x‖), norm_nonneg (ψ x • V x),
      norm_nonneg (u x • rgrad (E := 𝔼 n) ψ x),
      norm_nonneg (ψ x • V x + u x • rgrad (E := 𝔼 n) ψ x)]

end Product

section Coords

/-- The coordinate frame `Dφ⁻¹ v` at `z` of the preferred chart at `x₀`, as a tangent vector at `z`. -/
abbrev chartVec (x₀ z : M) (v : 𝔼 n) : TangentSpace 𝓘(ℝ, 𝔼 n) z := chartFrame (E := 𝔼 n) x₀ z v

variable (x₀ : M)

/-- The function `f` read in the preferred chart at `x₀`, extended by zero off the chart target. -/
def chartPush (f : M → ℝ) : (𝔼 n) → ℝ :=
  (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target.indicator fun y ↦ f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)

/-- The coordinates of a section `W` in the preferred chart at `x₀`: the vector
`(⟪W(φ⁻¹ y), ∂_i⟫)_i = (g_{ij} W^j)_i` of `𝔼 n` (zero off the chart target); see
`inner_chartCoGrad`. -/
def chartCoGrad (W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) : (𝔼 n) → 𝔼 n :=
  (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target.indicator fun y ↦
    ∑ i, (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) _
      (W ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (stdVec i))) • stdVec i

variable {x₀}

theorem chartPush_of_mem (f : M → ℝ) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    chartPush x₀ f y = f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := indicator_of_mem hy _

theorem chartPush_of_notMem (f : M → ℝ) {y : 𝔼 n}
    (hy : y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) : chartPush x₀ f y = 0 :=
  indicator_of_notMem hy _

theorem chartCoGrad_of_notMem (W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) {y : 𝔼 n}
    (hy : y ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) : chartCoGrad x₀ W y = 0 :=
  indicator_of_notMem hy _

/-- `⟪chartCoGrad x₀ W y, v⟫ = ⟪W z, Dφ⁻¹(y) v⟫` for `z = φ⁻¹ y`. -/
theorem inner_chartCoGrad (W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (v : 𝔼 n) :
    ⟪chartCoGrad x₀ W y, v⟫ =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) _
        (W ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
        (chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) v) := by
  have hR : chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) v =
      ∑ i, v i • chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (stdVec i) := by
    conv_lhs => rw [eq_sum_stdVec v]
    simp only [chartVec, map_sum, map_smul]
    rfl
  rw [chartCoGrad, indicator_of_mem hy, hR, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 := real_inner_smul_right (W ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
    (chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (stdVec i)) (v i)
  rw [real_inner_smul_left, h2]
  simp [stdVec, EuclideanSpace.inner_single_left, mul_comm]

theorem chartCoGrad_sub (W W' : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (y : 𝔼 n) :
    chartCoGrad x₀ (fun x ↦ W x - W' x) y = chartCoGrad x₀ W y - chartCoGrad x₀ W' y := by
  by_cases hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target
  · refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_sub_left, inner_chartCoGrad _ hy, inner_chartCoGrad _ hy, inner_chartCoGrad _ hy,
      inner_sub_left]
  · simp [chartCoGrad_of_notMem _ hy]

/-- `chartCoGrad` of the Riemannian gradient of a smooth function is the Euclidean gradient of
`f ∘ φ⁻¹`. -/
theorem chartCoGrad_rgrad {f : M → ℝ} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (hf : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) :
    chartCoGrad x₀ (rgrad (E := 𝔼 n) f) y =
      gradient (f ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have h1 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) _
      (rgrad (E := 𝔼 n) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) v) =
      mvfderiv 𝓘(ℝ, 𝔼 n) f ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
        (chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) v) := by
    rw [real_inner_comm]; exact inner_rgrad_right f _ (chartVec x₀ _ v)
  rw [inner_chartCoGrad _ hy, h1, ← fderiv_comp_extChartAt_symm_apply hy hf, inner_gradient_apply']

/-- **Metric in coordinates**: `⟪W z, W' z⟫ = ⟪Q(y) g(W), g(W')⟫`, `z = φ⁻¹ y`, `Q = g^{ij}`. -/
theorem inner_eq_chartQ (W W' : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ⟪W ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y), W' ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)⟫ =
      ⟪chartQ x₀ y (chartCoGrad x₀ W y), chartCoGrad x₀ W' y⟫ := by
  have hz : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  set z := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y with hzdef
  have key : ∀ W : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x,
      chartCoGrad x₀ W y = chartMetricOp x₀ y
        ((chartFrame (E := 𝔼 n) x₀ z).inverse (W z)) := fun W ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_chartCoGrad W hy v, inner_chartMetricOp, chartMetric_apply]
    have := chartFrame_inverse_apply hz (W z)
    exact congrArg (fun w ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ w (chartVec x₀ z v)) this.symm
  have hm : ∀ a b : 𝔼 n, chartMetric (E := 𝔼 n) x₀ y a b =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (chartVec x₀ z a) (chartVec x₀ z b) := fun a b ↦ rfl
  rw [key W, key W', chartQ_chartMetricOp hy, real_inner_comm (chartMetricOp x₀ y _),
    inner_chartMetricOp, hm]
  have e1 : ∀ w : TangentSpace 𝓘(ℝ, 𝔼 n) z,
      chartVec x₀ z ((chartFrame (E := 𝔼 n) x₀ z).inverse w) = w := fun w ↦
    chartFrame_inverse_apply hz w
  rw [e1, e1]
  exact real_inner_comm _ _

end Coords

end RicciGeometry
