module

public import IntermediateCurvature.Analysis.ChartIntegral
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# The divergence theorem on a Riemannian manifold

Let `μ` be the Riemannian volume (`IsRiemannianVolume n M μ`).

* `integral_trace_fderiv_eq_zero`: the Euclidean divergence theorem `∫ tr DF = 0` for a
  compactly supported `C¹` vector field `F` on `𝔼 n` (integration by parts).
* `rdiv_eq_zero_of_eventuallyEq_zero` (locality), `rdiv_finset_sum` (finite additivity),
  `continuous_rdiv` (the divergence of a `C¹` field is continuous).
* `sqrt_det_mul_rdiv_eq_trace`: in a chart, `√det g · div X = tr D(√det g · X̂)` (Jacobi).
* `integral_rdiv_eq_zero_of_subset_chart`: the divergence theorem for fields supported in a
  compact subset of a chart domain.
* **`integral_rdiv_eq_zero`**: for every `C¹` vector field `X` vanishing outside a compact set,
  `∫ div X dμ = 0` (smooth partition of unity subordinate to the chart domains).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Euclidean divergence theorem -/

/-- The trace of a continuous linear endomorphism of `𝔼 n`, as a continuous linear functional. -/
def traceCLM (n : ℕ) : ((𝔼 n) →L[ℝ] (𝔼 n)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ (𝔼 n)).comp (ContinuousLinearMap.coeLM ℝ))

@[simp] theorem traceCLM_apply {n : ℕ} (A : (𝔼 n) →L[ℝ] (𝔼 n)) :
    traceCLM n A = LinearMap.trace ℝ (𝔼 n) A.toLinearMap := rfl

/-- **Euclidean divergence theorem**: `∫ tr DF = 0` for a compactly supported `C¹` field. -/
theorem integral_trace_fderiv_eq_zero {n : ℕ} {F : (𝔼 n) → 𝔼 n} (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    ∫ y, LinearMap.trace ℝ (𝔼 n) (fderiv ℝ F y).toLinearMap = 0 := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hcont : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hcs : HasCompactSupport (fderiv ℝ F) := hc.fderiv ℝ
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hterm : ∀ i, Continuous (fun y ↦ ⟪b i, fderiv ℝ F y (b i)⟫) ∧
      HasCompactSupport (fun y ↦ ⟪b i, fderiv ℝ F y (b i)⟫) := fun i ↦
    ⟨continuous_const.inner (hcont.clm_apply continuous_const),
      hcs.comp_left (g := fun A : (𝔼 n) →L[ℝ] (𝔼 n) ↦ ⟪b i, A (b i)⟫) (by simp)⟩
  have key : ∀ i, ∫ y, ⟪b i, fderiv ℝ F y (b i)⟫ = 0 := by
    intro i
    set g : (𝔼 n) → ℝ := fun y ↦ innerSL ℝ (b i) (F y) with hgdef
    have hg : ∀ y, HasFDerivAt g ((innerSL ℝ (b i)).comp (fderiv ℝ F y)) y :=
      fun y ↦ (innerSL ℝ (b i)).hasFDerivAt.comp y (hdiff y).hasFDerivAt
    have hgd : ∀ y, fderiv ℝ g y (b i) = ⟪b i, fderiv ℝ F y (b i)⟫ := fun y ↦ by
      rw [(hg y).fderiv]; rfl
    have hgc : HasCompactSupport g := hc.comp_left (g := fun v ↦ innerSL ℝ (b i) v) (by simp)
    have hgcont : Continuous g := (innerSL ℝ (b i)).continuous.comp hF.continuous
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : (𝔼 n) ↦ (1 : ℝ)) (g := g) (v := b i)
      (by simp) (by simpa [hgd] using (hterm i).1.integrable_of_hasCompactSupport (hterm i).2)
      (by simpa using hgcont.integrable_of_hasCompactSupport hgc)
      (fun _ _ ↦ differentiableAt_const _) (fun y _ ↦ (hg y).differentiableAt)
    simpa [hgd] using h
  have hint : ∀ i ∈ Finset.univ, Integrable (fun y ↦ ⟪b i, fderiv ℝ F y (b i)⟫) := fun i _ ↦
    (hterm i).1.integrable_of_hasCompactSupport (hterm i).2
  simp_rw [LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe]
  rw [integral_finsetSum _ hint]
  exact Finset.sum_eq_zero fun i _ ↦ key i

/-! ### Pointwise properties of the divergence -/

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M

theorem rdiv_zero (z : M) : rdiv (0 : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) z = 0 := by
  simp [rdiv, CovariantDerivative.zero]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem mdifferentiableAt_zero_vectorField (z : M) :
    MDiffAt (T% (0 : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x)) z :=
  mdifferentiable_zeroSection ℝ (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) (IB := 𝓘(ℝ, 𝔼 n))
    (F := 𝔼 n) z

/-- **Locality**: the divergence at `z` of a field vanishing near `z` is zero. -/
theorem rdiv_eq_zero_of_eventuallyEq_zero {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {z : M}
    (hX : MDiffAt (T% X) z) (h : ∀ᶠ w in 𝓝 z, X w = 0) : rdiv X z = 0 := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcov : IsCovariantDerivativeOn (𝔼 n)
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M).toFun univ :=
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M).isCovariantDerivativeOn
  have hc : cov X z = cov (0 : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) z :=
    hcov.congr_of_eventuallyEq (x := z) (σ := X) (σ' := 0) hX
      (mdifferentiableAt_zero_vectorField z) univ_mem h
  have : rdiv X z = rdiv (0 : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) z := by
    unfold rdiv; rw [hc]
  rw [this]
  exact rdiv_zero z

/-- Finite additivity of the divergence. -/
theorem rdiv_finset_sum {ι : Type*} (S : Finset ι) {Y : ι → Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    {z : M} (hY : ∀ i ∈ S, CMDiffAt 1 (T% (Y i)) z) :
    rdiv (fun x ↦ ∑ i ∈ S, Y i x) z = ∑ i ∈ S, rdiv (Y i) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact rdiv_zero z
  | insert a S ha ih =>
    have hS : CMDiffAt 1 (T% (fun x ↦ ∑ i ∈ S, Y i x)) z :=
      ContMDiffAt.sum_section fun i hi ↦ hY i (Finset.mem_insert_of_mem hi)
    have ha' := hY a (Finset.mem_insert_self a S)
    have : (fun x ↦ ∑ i ∈ insert a S, Y i x) = Y a + fun x ↦ ∑ i ∈ S, Y i x := by
      funext x; simp [Finset.sum_insert ha]
    rw [this, rdiv_add (ha'.mdifferentiableAt one_ne_zero) (hS.mdifferentiableAt one_ne_zero),
      ih fun i hi ↦ hY i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- In a chart, the Christoffel trace is the logarithmic derivative of the density. -/
theorem sqrt_det_mul_trace_christoffelLin {x₀ : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (u : 𝔼 n) :
    √(chartGram x₀ y).det * LinearMap.trace ℝ (𝔼 n) (christoffelLin x₀ y u) =
      fderiv ℝ (fun y' ↦ √(chartGram x₀ y').det) y u := by
  obtain ⟨L, hL, hLu⟩ := hasFDerivAt_sqrt_det_chartGram (x₀ := x₀) hy
  rw [hL.fderiv, hLu]

/-- The divergence in a chart, as a function of the coordinate point. -/
def rdivCoord (x₀ : M) (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (y : 𝔼 n) : ℝ :=
  LinearMap.trace ℝ (𝔼 n) (fderiv ℝ (coordVF x₀ X) y).toLinearMap +
    fderiv ℝ (fun y' ↦ √(chartGram x₀ y').det) y (coordVF x₀ X y) / √(chartGram x₀ y).det

theorem rdiv_eq_rdivCoord {x₀ z : M} (hz : z ∈ (chartAt (𝔼 n) x₀).source)
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : MDiffAt (T% X) z) :
    rdiv X z = rdivCoord x₀ X (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z) := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by rwa [extChartAt_source]
  have hy := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hz'
  rw [rdiv_eq_coord hz hX, rdivCoord, ← sqrt_det_mul_trace_christoffelLin hy,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (det_chartGram_pos hy)).ne']

theorem continuousOn_rdivCoord {x₀ : M} {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hX : ∀ z ∈ (chartAt (𝔼 n) x₀).source, CMDiffAt 1 (T% X) z) :
    ContinuousOn (rdivCoord x₀ X) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hc : ContDiffOn ℝ 1 (coordVF x₀ X) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    contDiffOn_coordVF (k := 1) (by simpa using hX)
  have hs := contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀
  refine ContinuousOn.add ?_ (ContinuousOn.div ?_ hs.continuousOn fun y hy ↦
    (Real.sqrt_pos.2 (det_chartGram_pos hy)).ne')
  · exact (traceCLM n).continuous.comp_continuousOn (hc.continuousOn_fderiv_of_isOpen ho le_rfl)
  · exact ((hs.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply hc.continuousOn)

/-- The divergence of a `C¹` vector field is continuous. -/
theorem continuous_rdiv {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 1 (T% X)) :
    Continuous (rdiv X) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have hsrc : (chartAt (𝔼 n) z).source ∈ 𝓝 z := chart_source_mem_nhds (𝔼 n) z
  have heq : rdiv X =ᶠ[𝓝 z] rdivCoord z X ∘ extChartAt 𝓘(ℝ, 𝔼 n) z := by
    filter_upwards [hsrc] with w hw
    exact rdiv_eq_rdivCoord hw ((hX w).mdifferentiableAt one_ne_zero)
  refine ContinuousAt.congr ?_ heq.symm
  have hy := mem_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) z
  exact ((continuousOn_rdivCoord (fun w _ ↦ hX w)).continuousAt
    ((isOpen_extChartAt_target z).mem_nhds hy)).comp (continuousAt_extChartAt z)

/-- In a chart, `√det g · div X = tr D(√det g · X̂)`. -/
theorem sqrt_det_mul_rdiv_eq_trace {x₀ : M} {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hX : ∀ z ∈ (chartAt (𝔼 n) x₀).source, CMDiffAt 1 (T% X) z) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    √(chartGram x₀ y).det * rdiv X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      LinearMap.trace ℝ (𝔼 n)
        (fderiv ℝ (fun y' ↦ √(chartGram x₀ y').det • coordVF x₀ X y') y).toLinearMap := by
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hz : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  have hXd : DifferentiableAt ℝ (coordVF x₀ X) y :=
    ((contDiffOn_coordVF (k := 1) (by simpa using hX)).contDiffAt (ho.mem_nhds hy)).differentiableAt
      one_ne_zero
  have hsd : DifferentiableAt ℝ (fun y' ↦ √(chartGram x₀ y').det) y :=
    ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).contDiffAt
      (ho.mem_nhds hy)).differentiableAt (by simp)
  rw [rdiv_eq_rdivCoord hz ((hX _ hz).mdifferentiableAt one_ne_zero),
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy, rdivCoord, fderiv_fun_smul hsd hXd,
    ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul, map_smul,
    smul_eq_mul]
  have htr : LinearMap.trace ℝ (𝔼 n)
      ((fderiv ℝ (fun y' ↦ √(chartGram x₀ y').det) y).smulRight (coordVF x₀ X y)).toLinearMap =
      fderiv ℝ (fun y' ↦ √(chartGram x₀ y').det) y (coordVF x₀ X y) :=
    LinearMap.trace_smulRight _ _
  rw [htr, mul_add, mul_div_cancel₀ _ (Real.sqrt_pos.2 (det_chartGram_pos hy)).ne']

/-! ### The divergence theorem -/

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The divergence vanishes outside the (closed) set off which the field vanishes. -/
theorem rdiv_eq_zero_of_notMem {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hX : CMDiff 1 (T% X)) {K : Set M} (hK : IsClosed K) (hXK : ∀ z ∉ K, X z = 0) {z : M}
    (hz : z ∉ K) : rdiv X z = 0 :=
  rdiv_eq_zero_of_eventuallyEq_zero ((hX z).mdifferentiableAt one_ne_zero)
    (eventually_of_mem (hK.isOpen_compl.mem_nhds hz) fun w hw ↦ hXK w hw)

/-- **Divergence theorem in a chart**: a `C¹` vector field vanishing outside a compact subset of
the domain of the preferred chart at `x₀` has `∫ div X dμ = 0`. -/
theorem integral_rdiv_eq_zero_of_subset_chart (hμ : IsRiemannianVolume n M μ) {x₀ : M}
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 1 (T% X)) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ (chartAt (𝔼 n) x₀).source) (hXK : ∀ z ∉ K, X z = 0) :
    ∫ z, rdiv X z ∂μ = 0 := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hKU' : K ⊆ φ.source := by rwa [extChartAt_source]
  have hKc : IsClosed K := hK.isClosed
  have hK' : IsCompact (φ '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKU')
  have hK'T : φ '' K ⊆ φ.target := by
    rintro _ ⟨w, hw, rfl⟩; exact φ.map_source (hKU' hw)
  have hXc : ∀ z ∈ (chartAt (𝔼 n) x₀).source, CMDiffAt 1 (T% X) z := fun z _ ↦ hX z
  -- the coordinate field `F = √det g · X̂`, extended by zero off the chart target
  set F : (𝔼 n) → 𝔼 n := φ.target.indicator fun y ↦ √(chartGram x₀ y).det • coordVF x₀ X y
    with hFdef
  have hF0 : ∀ y ∉ φ '' K, F y = 0 := by
    intro y hy
    by_cases hyT : y ∈ φ.target
    · have hz : φ.symm y ∈ (chartAt (𝔼 n) x₀).source := by
        rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]; exact φ.map_target hyT
      have hzK : φ.symm y ∉ K := fun h ↦ hy ⟨_, h, φ.right_inv hyT⟩
      have h1 := coordVF_apply (x₀ := x₀) X hz
      rw [φ.right_inv hyT, hXK _ hzK] at h1
      have h2 : coordVF x₀ X y = 0 := h1.trans (map_zero _)
      simp [hFdef, indicator_of_mem hyT, h2]
    · exact indicator_of_notMem hyT _
  have hFloc : ∀ y ∉ φ '' K, F =ᶠ[𝓝 y] fun _ ↦ 0 := fun y hy ↦
    eventually_of_mem (hK'.isClosed.isOpen_compl.mem_nhds hy) fun w hw ↦ hF0 w hw
  have hFT : ∀ y ∈ φ.target, F =ᶠ[𝓝 y] fun y' ↦ √(chartGram x₀ y').det • coordVF x₀ X y' :=
    fun y hy ↦ eventually_of_mem (ho.mem_nhds hy) fun w hw ↦ indicator_of_mem hw _
  have hFC : ContDiff ℝ 1 F := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ φ.target
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hFT y hy)
      exact (((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).contDiffAt
        (ho.mem_nhds hy)).of_le (by simp)).smul
        ((contDiffOn_coordVF (k := 1) (by simpa using hXc)).contDiffAt (ho.mem_nhds hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (hFloc y fun h ↦ hy (hK'T h))
  have hFs : HasCompactSupport F := HasCompactSupport.intro hK' hF0
  -- the integrand
  have hcont : Continuous (rdiv X) := continuous_rdiv hX
  have hvan : ∀ z ∉ φ.source, rdiv X z = 0 := fun z hz ↦
    rdiv_eq_zero_of_notMem hX hKc hXK fun h ↦ hz (hKU' h)
  rw [integral_eq_chart hμ x₀ hcont.measurable hvan]
  have hpt : ∀ y ∈ φ.target, √(chartGram x₀ y).det * rdiv X (φ.symm y) =
      LinearMap.trace ℝ (𝔼 n) (fderiv ℝ F y).toLinearMap := by
    intro y hy
    rw [sqrt_det_mul_rdiv_eq_trace hXc hy, (hFT y hy).fderiv_eq]
  rw [setIntegral_congr_fun (isOpen_extChartAt_target x₀).measurableSet hpt,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_]
  · exact integral_trace_fderiv_eq_zero hFC hFs
  · rw [(hFloc y fun h ↦ hy (hK'T h)).fderiv_eq]
    simp

/-- **The divergence theorem.** On a σ-compact Riemannian manifold with Riemannian volume `μ`,
every `C¹` vector field `X` vanishing outside a compact set satisfies `∫ div X dμ = 0`. -/
theorem integral_rdiv_eq_zero [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    {X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hX : CMDiff 1 (T% X)) {K : Set M}
    (hK : IsCompact K) (hXK : ∀ z ∉ K, X z = 0) :
    ∫ z, rdiv X z ∂μ = 0 := by
  classical
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, 𝔼 n) M
  set S : Finset M := (f.locallyFinite.finite_nonempty_inter_compact hK).toFinset with hS
  set Y : M → Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := fun i x ↦ f i x • X x with hY
  have hYC : ∀ i, CMDiff 1 (T% (Y i)) := fun i z ↦
    (((f i).contMDiff z).of_le (by simp)).smul_section (hX z)
  -- `X = Σ_{i ∈ S} f_i X`
  have hsum : X = fun x ↦ ∑ i ∈ S, Y i x := by
    funext x
    by_cases hx : x ∈ K
    · have h1 : ∑ i ∈ S, f i x = 1 := by
        rw [← f.sum_eq_one (mem_univ x)]
        refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_).symm
        rw [hS, Finite.coe_toFinset]
        exact ⟨x, hi, hx⟩
      simp only [hY, ← Finset.sum_smul, h1, one_smul]
    · simp [hY, hXK x hx]
  have hdiv : ∀ z, rdiv X z = ∑ i ∈ S, rdiv (Y i) z := fun z ↦ by
    rw [hsum]; exact rdiv_finset_sum S fun i _ ↦ hYC i z
  have hKi : ∀ i, IsCompact (tsupport (f i) ∩ K) := fun i ↦ hK.inter_left (isClosed_tsupport _)
  have hYK : ∀ i, ∀ z ∉ tsupport (f i) ∩ K, Y i z = 0 := by
    intro i z hz
    by_cases hzK : z ∈ K
    · have : f i z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨h, hzK⟩
      simp [hY, this]
    · simp [hY, hXK z hzK]
  have hint : ∀ i ∈ S, Integrable (rdiv (Y i)) μ := fun i _ ↦
    (continuous_rdiv (hYC i)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hKi i) fun z hz ↦
        rdiv_eq_zero_of_notMem (hYC i) (hKi i).isClosed (hYK i) hz)
  simp_rw [hdiv]
  rw [integral_finsetSum _ hint]
  exact Finset.sum_eq_zero fun i _ ↦ integral_rdiv_eq_zero_of_subset_chart hμ (hYC i) (hKi i)
    (inter_subset_left.trans (hf i)) (hYK i)

end IntermediateCurvature
