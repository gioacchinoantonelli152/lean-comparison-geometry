module

public import IntermediateCurvature.Analysis.LipCalculus
public import IntermediateCurvature.Analysis.DivergenceChart
public import IntermediateCurvature.Analysis.HessianChart

/-!
# Measurability of gradient pairings

* `inner_eq_sum_gram_inv`: `⟪X, Y⟫ = Σᵢ Σₖ (G⁻¹)ᵢₖ ⟪bₖ, X⟫ ⟪bᵢ, Y⟫` for a basis `b` with Gram matrix
  `G`;
* `mvfderiv_eq_fderiv_extChartAt`: `df_x(w) = D(f ∘ φ⁻¹)(φ x)(Dφ_x w)` for **every** `f` and every
  `x` in the domain of the chart `φ` (both sides vanish where `f` is not differentiable);
* `inner_rgrad_eq_chart`: the chart formula `⟪∇f, ∇g⟫ = Σ (g⁻¹)ᵢₖ ∂ₖF ∂ᵢG` (any `f, g`);
* **`aemeasurable_inner_rgrad`**: `y ↦ ⟪∇f(y), ∇g(y)⟫` is a.e.-measurable for the Riemannian volume,
  for arbitrary `f, g : M → ℝ` (countable atlas, `measurable_fderiv`);
* **`integrable_inner_rgrad_of_lipschitzWith`**: integrable if `f, g` are Lipschitz and `g` has
  compact support.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory Matrix
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The inner product through the inverse Gram matrix of a basis. -/
lemma inner_eq_sum_gram_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (X Y : V) :
    ⟪X, Y⟫ = ∑ i, ∑ k, (gram ℝ ⇑b)⁻¹ i k * ⟪b k, X⟫ * ⟪b i, Y⟫ := by
  conv_lhs => rw [← b.sum_repr X]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, basis_repr_eq_sum_gram_inv, Finset.sum_mul]

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The differential in the chart at `x₀`, at any point of its domain and for any function. -/
lemma mvfderiv_eq_fderiv_extChartAt {x₀ x : M} (hx : x ∈ (chartAt E x₀).source) (f : M → ℝ)
    (w : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) f x w = fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (extChartAt 𝓘(ℝ, E) x₀ x) (tangentCoordChange 𝓘(ℝ, E) x x₀ x w) := by
  have hx' : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have hev : f =ᶠ[𝓝 x] (f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) ∘ extChartAt 𝓘(ℝ, E) x₀ := by
    filter_upwards [extChartAt_source_mem_nhds' hx'] with y hy
    simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
  by_cases hF : DifferentiableAt ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ x)
  · rw [mvfderiv_congr_of_eventuallyEq hev w]
    exact mvfderiv_comp_extChartAt_apply hx hF w
  · have hf : ¬ MDiffAt f x := by
      intro hf
      apply hF
      have htgt : extChartAt 𝓘(ℝ, E) x₀ x ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
        (extChartAt 𝓘(ℝ, E) x₀).map_source hx'
      have hsymm : MDiffAt (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x) :=
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 1) x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds htgt)).mdifferentiableAt one_ne_zero
      have hf' : MDiffAt f ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)) := by
        rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hx']
      exact mdifferentiableAt_iff_differentiableAt.mp (hf'.comp _ hsymm)
    rw [fderiv_zero_of_not_differentiableAt hF, mvfderiv,
      mfderiv_zero_of_not_mdifferentiableAt hf]
    simp

/-- The Gram matrix of the metric in the chart at `x₀`, in the basis `b` of `E`. -/
def chartGramB {ι : Type*} (x₀ : M) (b : Module.Basis ι ℝ E) (y : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ chartMetric x₀ y (b i) (b j)

/-- **`⟪∇f, ∇g⟫` in a chart**, for arbitrary `f, g`. -/
theorem inner_rgrad_eq_chart {ι : Type*} [Fintype ι] [DecidableEq ι] {x₀ x : M}
    (hx : x ∈ (chartAt E x₀).source) (f g : M → ℝ) (b : Module.Basis ι ℝ E) :
    ⟪rgrad (E := E) f x, rgrad (E := E) g x⟫ =
      ∑ i, ∑ k, (chartGramB x₀ b (extChartAt 𝓘(ℝ, E) x₀ x))⁻¹ i k *
        fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ x) (b k) *
        fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ x) (b i) := by
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  have hx' : x ∈ φ.source := by rwa [extChartAt_source]
  let e : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] E :=
    LinearEquiv.ofLinearMap (tangentCoordChange 𝓘(ℝ, E) x x₀ x).toLinearMap
      (chartFrame (E := E) x₀ x).toLinearMap
      (LinearMap.ext fun w ↦ tangentCoordChange_chartFrame hx w)
      (LinearMap.ext fun v ↦ chartFrame_tangentCoordChange hx v)
  set bT : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x) := b.map e.symm with hbT
  have hbTi : ∀ i, (bT i : TangentSpace 𝓘(ℝ, E) x) = chartFrame (E := E) x₀ x (b i) := fun i ↦ rfl
  have hG : gram ℝ ⇑bT = chartGramB x₀ b (φ x) := by
    ext i j
    rw [gram_apply, hbTi, hbTi, chartGramB, Matrix.of_apply, chartMetric_apply]
    have hxx : φ.symm (φ x) = x := φ.left_inv hx'
    rw [hxx]
  have hD : ∀ (h : M → ℝ) k, ⟪bT k, rgrad (E := E) h x⟫ =
      fderiv ℝ (h ∘ φ.symm) (φ x) (b k) := fun h k ↦ by
    rw [inner_rgrad_right, mvfderiv_eq_fderiv_extChartAt hx, hbTi, tangentCoordChange_chartFrame hx]
  rw [inner_eq_sum_gram_inv bT, hG]
  simp only [hD]

end Chart

section Measure

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] {μ : Measure M}

/-- **Measurability of gradient pairings**: `y ↦ ⟪∇f(y), ∇g(y)⟫` is a.e.-measurable for any
`f, g : M → ℝ` and any measure (countable atlas, `measurable_fderiv`). -/
theorem aemeasurable_inner_rgrad (f g : M → ℝ) :
    AEMeasurable (fun y ↦ ⟪rgrad (E := 𝔼 n) f y, rgrad (E := 𝔼 n) g y⟫) μ := by
  obtain ⟨s, hs⟩ := exists_seq_chartAt_source_cover (n := n) M
  rw [← Measure.restrict_univ (μ := μ), ← hs, aemeasurable_iUnion_iff]
  intro k
  set x₀ := s k with hx₀
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  set U := (chartAt (𝔼 n) x₀).source with hU
  have hUm : MeasurableSet U := (chartAt (𝔼 n) x₀).open_source.measurableSet
  have hUφ : U = φ.source := by rw [hφ, extChartAt_source]
  have hφc : ContinuousOn φ U := by rw [hUφ]; exact continuousOn_extChartAt x₀
  have hφm : AEMeasurable φ (μ.restrict U) := hφc.aemeasurable hUm
  set b : Module.Basis (Fin n) ℝ (𝔼 n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hb
  have hBc : ContinuousOn (fun x ↦ chartGramB x₀ b (φ x)) U := by
    have h1 : ContinuousOn (fun x ↦ chartMetric x₀ (φ x)) U := by
      refine ContinuousOn.comp (g := chartMetric x₀) (t := φ.target) (fun y hy ↦ ?_) hφc ?_
      · exact (contDiffAt_chartMetric hy).continuousAt.continuousWithinAt
      · intro x hx; rw [hUφ] at hx; exact φ.map_source hx
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    exact (h1.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hdet : AEMeasurable (fun x ↦ (chartGramB x₀ b (φ x)).det) (μ.restrict U) :=
    (continuous_id.matrix_det.comp_continuousOn hBc).aemeasurable hUm
  have hadj : ∀ i k, AEMeasurable (fun x ↦ (chartGramB x₀ b (φ x)).adjugate i k)
      (μ.restrict U) := fun i k ↦
    ((continuous_id.matrix_adjugate.matrix_elem i k).comp_continuousOn hBc).aemeasurable hUm
  have hder : ∀ (h : M → ℝ) i, AEMeasurable (fun x ↦ fderiv ℝ (h ∘ φ.symm) (φ x) (b i))
      (μ.restrict U) := fun h i ↦
    (measurable_fderiv_apply_const ℝ (h ∘ φ.symm) (b i)).comp_aemeasurable hφm
  refine AEMeasurable.congr (f := fun x ↦ ∑ i, ∑ k,
      ((chartGramB x₀ b (φ x)).det)⁻¹ * (chartGramB x₀ b (φ x)).adjugate i k *
        fderiv ℝ (f ∘ φ.symm) (φ x) (b k) * fderiv ℝ (g ∘ φ.symm) (φ x) (b i)) ?_ ?_
  · refine Finset.aemeasurable_fun_sum _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_
    exact ((hdet.inv.mul (hadj i k)).mul (hder f k)).mul (hder g i)
  · refine ae_restrict_of_forall_mem hUm fun x hx ↦ ?_
    beta_reduce
    rw [inner_rgrad_eq_chart hx f g b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

theorem aestronglyMeasurable_inner_rgrad (f g : M → ℝ) :
    AEStronglyMeasurable (fun y ↦ ⟪rgrad (E := 𝔼 n) f y, rgrad (E := 𝔼 n) g y⟫) μ :=
  (aemeasurable_inner_rgrad f g).aestronglyMeasurable

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- Gradient pairings of Lipschitz functions are integrable when one of them has compact support. -/
theorem integrable_inner_rgrad_of_lipschitzWith (hμ : IsRiemannianVolume n M μ) {f g : M → ℝ}
    {K₁ K₂ : ℝ≥0} (hf : LipschitzWith K₁ f) (hg : LipschitzWith K₂ g) (hgc : HasCompactSupport g) :
    Integrable (fun y ↦ ⟪rgrad (E := 𝔼 n) f y, rgrad (E := 𝔼 n) g y⟫) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hint : IntegrableOn (fun y ↦ ⟪rgrad (E := 𝔼 n) f y, rgrad (E := 𝔼 n) g y⟫)
      (tsupport g) μ := by
    refine Measure.integrableOn_of_bounded (M := (K₁ : ℝ) * K₂) hgc.isCompact.measure_ne_top
      (aestronglyMeasurable_inner_rgrad f g) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_rgrad_le_of_lipschitzWith hf y)
      (norm_rgrad_le_of_lipschitzWith hg y) (norm_nonneg _) K₁.coe_nonneg)
  refine hint.integrable_of_forall_notMem_eq_zero fun y hy ↦ ?_
  rw [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right]

end Measure

end IntermediateCurvature
