module

public import RicciGeometry.BV.DualityChartEuclid
public import RicciGeometry.Analysis.WeakSobolevChart7
public import RicciGeometry.Analysis.MeyersSerrinChart

/-!
# Chart mollification of a vector field: the fields `X^{(j)}`

Fix the preferred chart `φ = extChartAt x₀`,
a Euclidean cutoff `ζ` with compact support in the chart target and a smooth field `X` on `M`. Put
`X̂ = coordVF x₀ X` (coordinates of `X`) and

* `chartVecComp x₀ ζ X i = ζ · √det g · X̂_i` (component `i` of the compactly supported Euclidean
  field `V = ζ √g X̂`; `√g · div X = div_E V` where `ζ = 1`),
* `chartMollVT x₀ ζ X j i = ζ · (ρ_j ⋆ V_i)`,
* `chartMollField x₀ ζ j X = ∑_i chartTestField ((chartMollVT … i)/√g) e_i`, the field `X^{(j)}`.

This file contains the definitions, smoothness, the test field property
(`isTestFieldOn_chartMollField`) and the divergence formulas
`sqrt_det_mul_rdiv_chartMollField` (`√g · div X^{(j)} = ∑_i ∂_i (ζ ρ_j ⋆ V_i)`) and
`sqrt_det_mul_rdiv_eq_sum` (`√g · div X = ∑_i ∂_i V_i` near a point where `ζ = 1`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Euclid

variable {n : ℕ}

/-- The trace of the derivative of `F : 𝔼 n → 𝔼 n` is the sum of the partial derivatives of the
components. -/
theorem trace_fderiv_eq_sum {F : (𝔼 n) → 𝔼 n} {y : 𝔼 n} (hF : DifferentiableAt ℝ F y) :
    LinearMap.trace ℝ (𝔼 n) (fderiv ℝ F y).toLinearMap =
      ∑ i, fderiv ℝ (fun y' ↦ F y' i) y (stdVec i) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : HasFDerivAt (fun y' ↦ F y' i)
      ((EuclideanSpace.proj i : (𝔼 n) →L[ℝ] ℝ).comp (fderiv ℝ F y)) y :=
    (EuclideanSpace.proj i : (𝔼 n) →L[ℝ] ℝ).hasFDerivAt.comp y hF.hasFDerivAt
  rw [h.fderiv]
  simp [EuclideanSpace.inner_single_left]

/-- A smooth function with support in the open set `T` times a function smooth on `T` is smooth. -/
theorem contDiff_mul_of_contDiffOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ζ g : V → ℝ} {T : Set V} (hT : IsOpen T) (hζ : ContDiff ℝ ∞ ζ) (hts : tsupport ζ ⊆ T)
    (hg : ContDiffOn ℝ ∞ g T) : ContDiff ℝ ∞ (fun y ↦ ζ y * g y) := by
  refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
  by_cases hy : y ∈ T
  · exact hζ.contDiffAt.mul (hg.contDiffAt (hT.mem_nhds hy))
  · have hev : (fun y' ↦ ζ y' * g y') =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hy (hts h))] with y' hy'
      simp [hy']
    exact contDiffAt_const.congr_of_eventuallyEq hev

end Euclid

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Finite sums of test fields are test fields. -/
theorem isTestFieldOn_finset_sum {ι : Type*} (S : Finset ι) {Ω : Set M}
    {Y : ι → Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hY : ∀ i ∈ S, IsTestFieldOn Ω (Y i)) :
    IsTestFieldOn Ω (fun z ↦ ∑ i ∈ S, Y i z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : (fun z : M ↦ ∑ i ∈ (∅ : Finset ι), Y i z) = 0 := by funext z; simp
    rw [this]; exact IsTestFieldOn.zero Ω
  | insert a S ha ih =>
    have : (fun z : M ↦ ∑ i ∈ insert a S, Y i z) = Y a + fun z ↦ ∑ i ∈ S, Y i z := by
      funext x; simp [Finset.sum_insert ha]
    rw [this]
    exact (hY a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))

/-- The coordinate expression of a smooth vector field is smooth on the chart target. -/
theorem contDiffOn_coordVF_smooth {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} (hV : CMDiff ∞ (T% V))
    (x₀ : M) : ContDiffOn ℝ ∞ (coordVF x₀ V) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
  contDiffOn_infty.2 fun k ↦ contDiffOn_coordVF fun z _ ↦ (hV z).of_le (by exact_mod_cast le_top)

section Defs

variable (x₀ : M)

/-- Component `i` of the Euclidean field `V = ζ √det g · X̂`, `X̂ = coordVF x₀ X`. -/
def chartVecComp (ζ : (𝔼 n) → ℝ) (X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z) (i : Fin n) :
    (𝔼 n) → ℝ :=
  fun y ↦ ζ y * (√(chartGram (n := n) x₀ y).det * coordVF x₀ X y i)

/-- `ζ · (ρ_j ⋆ V_i)`, the coordinate (density) form of the `i`-th component of `X^{(j)}`. -/
def chartMollVT (ζ : (𝔼 n) → ℝ) (X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z) (j : ℕ) (i : Fin n) :
    (𝔼 n) → ℝ :=
  fun y ↦ ζ y * mollify j (chartVecComp x₀ ζ X i) y

/-- The mollified field `X^{(j)} = ∑_i chartTestField ((ζ ρ_j ⋆ V_i)/√det g) e_i`. -/
def chartMollField (ζ : (𝔼 n) → ℝ) (j : ℕ) (X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z) :
    Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z :=
  fun z ↦ ∑ i, chartTestField x₀
    (fun y ↦ chartMollVT x₀ ζ X j i y / √(chartGram (n := n) x₀ y).det) (stdVec i) z

variable {x₀}

section Smooth

variable {ζ : (𝔼 n) → ℝ} {Ω : Set M} {X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z}

theorem chartVecComp_of_notMem_tsupport {y : 𝔼 n} (hy : y ∉ tsupport ζ) (i : Fin n) :
    chartVecComp x₀ ζ X i y = 0 := by
  simp [chartVecComp, image_eq_zero_of_notMem_tsupport hy]

theorem contDiff_chartVecComp (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (hX : CMDiff ∞ (T% X)) (i : Fin n) : ContDiff ℝ ∞ (chartVecComp x₀ ζ X i) := by
  have hc : ContDiffOn ℝ ∞ (fun y ↦ coordVF x₀ X y i) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (EuclideanSpace.proj i : (𝔼 n) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (contDiffOn_coordVF_smooth hX x₀)
  exact contDiff_mul_of_contDiffOn (isOpen_extChartAt_target x₀) hζ.1
    (hζ.2.2.trans inter_subset_left) ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).mul hc)

theorem hasCompactSupport_chartVecComp (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (i : Fin n) : HasCompactSupport (chartVecComp x₀ ζ X i) :=
  HasCompactSupport.intro hζ.2.1 fun _ hy ↦ chartVecComp_of_notMem_tsupport hy i

theorem tsupport_chartVecComp_subset (i : Fin n) :
    tsupport (chartVecComp x₀ ζ X i) ⊆ tsupport ζ :=
  closure_minimal (fun y hy ↦ by
    by_contra h
    exact hy (chartVecComp_of_notMem_tsupport h i)) (isClosed_tsupport ζ)

theorem isTestFunctionOn_chartMollVT (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (hX : CMDiff ∞ (T% X)) (j : ℕ) (i : Fin n) :
    IsTestFunctionOn (chartΩ (n := n) x₀ Ω) (chartMollVT x₀ ζ X j i) :=
  hζ.mul_right (contDiff_mollify (contDiff_chartVecComp hζ hX i).continuous.locallyIntegrable j)

/-- **`X^{(j)}` is a test field on `Ω`**, whenever `ζ` is a test function in the chart image of `Ω`. -/
theorem isTestFieldOn_chartMollField (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (hX : CMDiff ∞ (T% X)) (j : ℕ) : IsTestFieldOn Ω (chartMollField x₀ ζ j X) :=
  isTestFieldOn_finset_sum Finset.univ fun i _ ↦
    isTestFieldOn_chartTestField (isTestFunctionOn_div_sqrt (isTestFunctionOn_chartMollVT hζ hX j i))
      (stdVec i)

end Smooth

section Div

variable {ζ : (𝔼 n) → ℝ} {Ω : Set M} {X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z}

/-- `√det g · div X^{(j)} = ∑_i ∂_i (ζ ρ_j ⋆ V_i)` in the chart. -/
theorem sqrt_det_mul_rdiv_chartMollField (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (hX : CMDiff ∞ (T% X)) (j : ℕ) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    √(chartGram (n := n) x₀ y).det *
        rdiv (chartMollField x₀ ζ j X) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      ∑ i, fderiv ℝ (chartMollVT x₀ ζ X j i) y (stdVec i) := by
  have hY : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      CMDiffAt 1 (T% (chartTestField x₀
        (fun y ↦ chartMollVT x₀ ζ X j i y / √(chartGram (n := n) x₀ y).det) (stdVec i)))
        ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) := fun i _ ↦
    ((isTestFieldOn_chartTestField (isTestFunctionOn_div_sqrt
      (isTestFunctionOn_chartMollVT hζ hX j i)) (stdVec i) (Ω := Ω)).1 _).of_le (by simp)
  have := rdiv_finset_sum (Finset.univ : Finset (Fin n)) hY
  change √(chartGram (n := n) x₀ y).det * rdiv (fun z ↦ ∑ i ∈ Finset.univ, _) _ = _
  rw [this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    sqrt_det_mul_rdiv_chartTestField (isTestFunctionOn_chartMollVT hζ hX j i) hy (stdVec i)

/-- `√det g · div X = ∑_i ∂_i V_i` at a point `y` of the chart target near which `ζ = 1`. -/
theorem sqrt_det_mul_rdiv_eq_sum (hX : CMDiff ∞ (T% X)) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (hζ1 : ∀ᶠ y' in 𝓝 y, ζ y' = 1) :
    √(chartGram (n := n) x₀ y).det * rdiv X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      ∑ i, fderiv ℝ (chartVecComp x₀ ζ X i) y (stdVec i) := by
  rw [sqrt_det_mul_rdiv_eq_trace (fun z _ ↦ (hX z).of_le (by simp)) hy]
  set G : (𝔼 n) → 𝔼 n := fun y' ↦ √(chartGram (n := n) x₀ y').det • coordVF x₀ X y' with hG
  have hGd : DifferentiableAt ℝ G y :=
    (((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).smul
      (contDiffOn_coordVF_smooth hX x₀)).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).differentiableAt (by simp)
  have hev : (fun y' ↦ ζ y' • G y') =ᶠ[𝓝 y] G := by
    filter_upwards [hζ1] with y' hy'
    simp [hy']
  have hFd : DifferentiableAt ℝ (fun y' ↦ ζ y' • G y') y := hGd.congr_of_eventuallyEq hev
  rw [← hev.fderiv_eq, trace_fderiv_eq_sum hFd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2

end Div

section Norm

variable {x₀ : M} {ζ : (𝔼 n) → ℝ} {Ω : Set M}

theorem chartVec_eq_sum (z : M) (w : 𝔼 n) :
    chartVec x₀ z w = ∑ i, w i • chartVec x₀ z (stdVec i) := by
  conv_lhs => rw [eq_sum_stdVec w]
  simp only [chartVec, map_sum, map_smul]
  rfl

/-- `‖Dφ⁻¹(y) w‖_g² = ⟪S_y w, w⟫` for the metric operator `S_y` of the chart. -/
theorem norm_chartVec_sq (y w : 𝔼 n) :
    ‖chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) w‖ ^ 2 = ⟪chartMetricOp x₀ y w, w⟫ := by
  rw [inner_chartMetricOp, chartMetric_apply]
  exact (real_inner_self_eq_norm_sq (chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) w)).symm

/-- **Uniform norm bound for `X^{(j)}`** (anisotropic mollification). For a cutoff `ζ` with values in
`[0, 1]` and `η > 0` there is `j₀`, depending only on `ζ` and `η`, such that for every `j ≥ j₀`
and every smooth field `X` with `‖X‖ ≤ 1` we have `‖X^{(j)}‖ ≤ 1 + η` everywhere. -/
theorem norm_chartMollField_le (hζ : IsTestFunctionOn (chartΩ (n := n) x₀ Ω) ζ)
    (hζ01 : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ X : Π z : M, TangentSpace 𝓘(ℝ, 𝔼 n) z, CMDiff ∞ (T% X) →
      (∀ z, ‖X z‖ ≤ 1) → ∀ z, ‖chartMollField x₀ ζ j X z‖ ≤ 1 + η := by
  have hK : IsCompact (tsupport ζ) := hζ.2.1
  have hKT : tsupport ζ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hζ.2.2.trans inter_subset_left
  set ε := min η 1 / 3 with hε
  have hm0 : 0 < min η 1 := lt_min hη one_pos
  have hε0 : 0 < ε := by positivity
  have hεη : (1 + ε) ^ 2 ≤ 1 + η := by
    nlinarith [min_le_left η 1, min_le_right η 1]
  obtain ⟨r₁, hr₁, h₁⟩ := MollifyL1.exists_inner_le_of_dist_lt hK (S := chartMetricOp x₀)
    ((contDiffOn_chartMetricOp x₀).continuousOn.mono hKT)
    (fun y hy ξ hξ ↦ by
      rw [inner_chartMetricOp]; exact chartMetric_self_pos (E := 𝔼 n) (hKT hy) hξ) hε0
  obtain ⟨r₂, hr₂, h₂⟩ := MollifyL1.exists_le_mul_of_dist_lt hK
    ((contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).continuousOn.mono hKT)
    (fun y hy ↦ Real.sqrt_pos.2 (det_chartGram_pos (hKT hy))) hε0
  obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt (lt_min hr₁ hr₂)
  refine ⟨j₀, fun j hj X hX hX1 z ↦ ?_⟩
  have hjr : 1 / ((j : ℝ) + 1) < min r₁ r₂ :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by have := (Nat.cast_le (α := ℝ)).2 hj; linarith)) hj₀
  by_cases hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source
  swap
  · have : chartMollField x₀ ζ j X z = 0 := by
      simp [chartMollField, chartTestField_of_notMem_source hz]
    rw [this, norm_zero]; linarith
  obtain ⟨y, hyT, rfl⟩ : ∃ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y = z :=
    ⟨_, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_source hz, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hz⟩
  set τ : Fin n → TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) :=
    fun i ↦ chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (stdVec i) with hτ
  have hs : 0 < √(chartGram (n := n) x₀ y).det := Real.sqrt_pos.2 (det_chartGram_pos hyT)
  have hval : chartMollField x₀ ζ j X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      (ζ y / √(chartGram (n := n) x₀ y).det) •
        ∑ i, mollify j (chartVecComp x₀ ζ X i) y • τ i := by
    simp only [chartMollField, chartTestField_apply hyT, Finset.smul_sum, smul_smul, hτ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [chartMollVT]; ring
  by_cases hζy : ζ y = 0
  · rw [hval, hζy, zero_div, zero_smul, norm_zero]; linarith
  have hyK : y ∈ tsupport ζ := subset_tsupport ζ hζy
  have hVi : ∀ i, Integrable (chartVecComp x₀ ζ X i) := fun i ↦
    (contDiff_chartVecComp hζ hX i).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_chartVecComp hζ i)
  have hB0 : 0 ≤ (1 + ε) ^ 2 * √(chartGram (n := n) x₀ y).det := by positivity
  have hsum := MollifyL1.norm_sum_mollify_smul_le (V := 𝔼 n) hVi τ j y
    (B := (1 + ε) ^ 2 * √(chartGram (n := n) x₀ y).det) (fun h hh ↦ by
      by_cases hζ' : ζ (y - h) = 0
      · have : ∀ i, chartVecComp x₀ ζ X i (y - h) = 0 := fun i ↦ by simp [chartVecComp, hζ']
        simp only [this, zero_smul, Finset.sum_const_zero, norm_zero]
        exact hB0
      · have hy'K : y - h ∈ tsupport ζ := subset_tsupport ζ hζ'
        have hy'T := hKT hy'K
        have hd : dist y (y - h) < min r₁ r₂ := by
          rw [dist_eq_norm, sub_sub_cancel]; exact lt_of_lt_of_le' hjr (by simpa using hh.le)
        have hd' : dist (y - h) y < min r₁ r₂ := by rwa [dist_comm]
        have e1 : ∑ i, chartVecComp x₀ ζ X i (y - h) • τ i =
            (ζ (y - h) * √(chartGram (n := n) x₀ (y - h)).det) •
              chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (coordVF x₀ X (y - h)) := by
          rw [chartVec_eq_sum _ (coordVF x₀ X (y - h)), Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [chartVecComp, hτ, smul_smul]
          congr 1; ring
        have hX' : chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (y - h)) (coordVF x₀ X (y - h))
            = X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (y - h)) := by
          have hz' : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (y - h) ∈ (chartAt (𝔼 n) x₀).source := by
            rw [← extChartAt_source (I := 𝓘(ℝ, 𝔼 n))]
            exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy'T
          have := chartFrame_coordVF (x₀ := x₀) X hz'
          rwa [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy'T] at this
        have hq := h₁ y hyK (y - h) hy'K (lt_of_lt_of_le hd (min_le_left _ _))
          (coordVF x₀ X (y - h))
        rw [← norm_chartVec_sq, ← norm_chartVec_sq, hX'] at hq
        have hn1 : ‖chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (coordVF x₀ X (y - h))‖
            ≤ 1 + ε := by
          have h1 := hX1 ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (y - h))
          have h2 : ‖chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
              (coordVF x₀ X (y - h))‖ ^ 2 ≤ (1 + ε) ^ 2 := by
            refine hq.trans ?_
            have : ‖X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (y - h))‖ ^ 2 ≤ 1 := by
              have := norm_nonneg (X ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (y - h)))
              nlinarith
            nlinarith
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
        have hs2 := h₂ (y - h) hy'K y hyK (lt_of_lt_of_le hd' (min_le_right _ _))
        rw [e1, norm_smul, Real.norm_of_nonneg (mul_nonneg (hζ01 _).1 (Real.sqrt_nonneg _))]
        calc ζ (y - h) * √(chartGram (n := n) x₀ (y - h)).det *
              ‖chartVec x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (coordVF x₀ X (y - h))‖
            ≤ 1 * √(chartGram (n := n) x₀ (y - h)).det * (1 + ε) := by
              gcongr
              exact (hζ01 _).2
          _ ≤ 1 * ((1 + ε) * √(chartGram (n := n) x₀ y).det) * (1 + ε) := by gcongr
          _ = (1 + ε) ^ 2 * √(chartGram (n := n) x₀ y).det := by ring)
  rw [hval, norm_smul, Real.norm_of_nonneg (div_nonneg (hζ01 y).1 hs.le)]
  calc ζ y / √(chartGram (n := n) x₀ y).det * ‖∑ i, mollify j (chartVecComp x₀ ζ X i) y • τ i‖
      ≤ ζ y / √(chartGram (n := n) x₀ y).det * ((1 + ε) ^ 2 * √(chartGram (n := n) x₀ y).det) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (hζ01 y).1 hs.le)
    _ = ζ y * (1 + ε) ^ 2 := by field_simp
    _ ≤ 1 * (1 + ε) ^ 2 := by gcongr; exact (hζ01 y).2
    _ ≤ 1 + η := by linarith

end Norm

end Defs

end RicciGeometry
