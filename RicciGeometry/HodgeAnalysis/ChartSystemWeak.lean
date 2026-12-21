module

public import RicciGeometry.HodgeAnalysis.ChartSystemForm
public import RicciGeometry.Poisson.ChartRegularity

/-!
# The chart weak system for `∫ ⟨∇β, ∇φ⟩`

For a smooth `p`-form `β`, an increasing multi-index `J` and a test function `ψ` supported in the
chart target of `x₀`, with the test form `φ_{ψ,J} = chartTestForm x₀ J ψ`
(`ChartSystemForm`) and the components `b_K = chartComp K β`:

`integral_covInner_chartTestForm`:
`∫_M ⟨∇β, ∇φ_{ψ,J}⟩ dμ = ∫ [⟨A ∇b_J, ∇ψ⟩ + ∑_K ⟨B_{JK} , ∇ψ⟩ b_K + ∑_K (⟨C_{JK}, ∇b_K⟩ + c_{JK} b_K) ψ] dy`

with `A = chartA x₀` (IC), and the smooth coefficients `B = chartCoefB`, `C = chartCoefC`,
`c = chartCoefc` given explicitly through `√det g`, the frame and the connection coefficients
`Θ = chartThetaIdx`; none depends on `β` or `ψ`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

open IntermediateCurvature IntermediateCurvature.PDE

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-! ### The coefficients -/

section Coef

variable (x₀ : M) {p : ℕ}

/-- `B_{JK}(y) = −√det g · ∑ᵢ Θⁱ_{JK}(y) aᵢ(y)`. -/
def chartCoefB (J K : Set.powersetCard (Fin n) p) (y : 𝔼 n) : 𝔼 n :=
  -(√(chartGram x₀ y).det) • ∑ i, chartThetaIdx x₀ i J K y • coordFrame x₀ i y

/-- `C_{JK}(y) = −√det g · ∑ᵢ Θⁱ_{KJ}(y) aᵢ(y)`. -/
def chartCoefC (J K : Set.powersetCard (Fin n) p) (y : 𝔼 n) : 𝔼 n :=
  -(√(chartGram x₀ y).det) • ∑ i, chartThetaIdx x₀ i K J y • coordFrame x₀ i y

/-- `c_{JK}(y) = √det g · ∑ᵢ ∑_{K'} Θⁱ_{K'J}(y) Θⁱ_{K'K}(y)`. -/
def chartCoefc (J K : Set.powersetCard (Fin n) p) (y : 𝔼 n) : ℝ :=
  √(chartGram x₀ y).det * ∑ i, ∑ K' : Set.powersetCard (Fin n) p,
    chartThetaIdx x₀ i K' J y * chartThetaIdx x₀ i K' K y

theorem contDiffOn_chartCoefB (J K : Set.powersetCard (Fin n) p) :
    ContDiffOn ℝ ∞ (chartCoefB x₀ J K) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
  (contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).neg.smul
    (ContDiffOn.sum fun i _ ↦ (contDiffOn_chartThetaIdx x₀ i J K).smul
      (contDiffOn_coordFrame x₀ i))

theorem contDiffOn_chartCoefC (J K : Set.powersetCard (Fin n) p) :
    ContDiffOn ℝ ∞ (chartCoefC x₀ J K) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
  (contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).neg.smul
    (ContDiffOn.sum fun i _ ↦ (contDiffOn_chartThetaIdx x₀ i K J).smul
      (contDiffOn_coordFrame x₀ i))

theorem contDiffOn_chartCoefc (J K : Set.powersetCard (Fin n) p) :
    ContDiffOn ℝ ∞ (chartCoefc x₀ J K) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
  (contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).mul
    (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun K' _ ↦
      (contDiffOn_chartThetaIdx x₀ i K' J).mul (contDiffOn_chartThetaIdx x₀ i K' K))

end Coef

/-! ### Algebra -/

/-- `∑ᵢ ⟨G, aᵢ⟩⟨aᵢ, H⟩ = ⟨g⁻¹ G, H⟩` for the `g`-orthonormal frame. -/
theorem sum_inner_coordFrame (x₀ : M) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (G H : 𝔼 n) :
    ∑ i, ⟪G, coordFrame x₀ i y⟫ * ⟪coordFrame x₀ i y, H⟫ = ⟪chartQ x₀ y G, H⟫ := by
  have hn : Module.finrank ℝ (𝔼 n) = n := finrank_euclideanSpace_fin
  have h := sum_smul_eq_of_orthonormal hn (chartMetric x₀ y)
    (fun u hu ↦ chartMetric_self_pos hy hu) (chartMetric_symm x₀ y) (fun k ↦ coordFrame x₀ k y)
    (fun j k ↦ chartMetric_coordFrame x₀ hy j k) (chartQ x₀ y G)
  have hc : ∀ i, chartMetric x₀ y (coordFrame x₀ i y) (chartQ x₀ y G) = ⟪G, coordFrame x₀ i y⟫ := by
    intro i
    rw [chartMetric_symm, ← inner_chartMetricOp, chartMetricOp_chartQ hy]
  conv_rhs => rw [← h]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hc, real_inner_smul_left]

theorem sum_sum_sum_comm' {ι N : Type*} [Fintype ι] [Fintype N] (f : ι → N → N → ℝ) :
    ∑ i, ∑ a, ∑ b, f i a b = ∑ b, ∑ i, ∑ a, f i a b :=
  (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm

theorem weak_algebra {ι N : Type*} [Fintype ι] [Fintype N] [DecidableEq N] (s ψ : ℝ) (J : N)
    (D : N → ι → ℝ) (Th : ι → N → N → ℝ) (b : N → ℝ) (dψ : ι → ℝ) :
    s * ∑ i, ∑ K, (D K i - ∑ L, Th i K L * b L) *
        ((if J = K then dψ i else 0) - Th i K J * ψ) =
      s * ∑ i, D J i * dψ i + ∑ K, (-s * ∑ i, Th i J K * dψ i) * b K +
        ∑ K, ((-s * ∑ i, Th i K J * D K i) +
          (s * ∑ i, ∑ K', Th i K' J * Th i K' K) * b K) * ψ := by
  set X : ι → N → ℝ := fun i K ↦ D K i - ∑ L, Th i K L * b L with hX
  have hA : ∑ i, ∑ K, X i K * ((if J = K then dψ i else 0) - Th i K J * ψ) =
      ∑ i, X i J * dψ i - ψ * ∑ i, ∑ K, X i K * Th i K J := by
    have e1 : ∀ i, ∑ K, X i K * ((if J = K then dψ i else 0) - Th i K J * ψ) =
        X i J * dψ i - ψ * ∑ K, X i K * Th i K J := by
      intro i
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun K _ ↦ by ring
    simp only [e1, Finset.sum_sub_distrib, Finset.mul_sum]
  have hB : ∑ i, X i J * dψ i =
      ∑ i, D J i * dψ i - ∑ K, (∑ i, Th i J K * dψ i) * b K := by
    simp only [hX, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hC : ∑ i, ∑ K, X i K * Th i K J =
      ∑ K, ∑ i, Th i K J * D K i -
        ∑ K, (∑ i, ∑ K', Th i K' J * Th i K' K) * b K := by
    have h1 : ∑ i, ∑ K, X i K * Th i K J = ∑ i, ∑ K, Th i K J * D K i -
        ∑ i, ∑ K, ∑ L, Th i K J * (Th i K L * b L) := by
      simp only [hX, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun K _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun K _ ↦
          Finset.sum_congr rfl fun L _ ↦ by ring
    rw [h1, Finset.sum_comm (f := fun i K ↦ Th i K J * D K i)]
    congr 1
    rw [sum_sum_sum_comm' (fun i K L ↦ Th i K J * (Th i K L * b L))]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun K' _ ↦ by ring
  have hR2 : ∑ K, (-s * ∑ i, Th i J K * dψ i) * b K =
      -s * ∑ K, (∑ i, Th i J K * dψ i) * b K := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by ring
  have hR3 : ∑ K, ((-s * ∑ i, Th i K J * D K i) +
      (s * ∑ i, ∑ K', Th i K' J * Th i K' K) * b K) * ψ =
      -(s * ψ) * ∑ K, ∑ i, Th i K J * D K i +
        s * ψ * ∑ K, (∑ i, ∑ K', Th i K' J * Th i K' K) * b K := by
    have h : ∀ K, ((-s * ∑ i, Th i K J * D K i) +
        (s * ∑ i, ∑ K', Th i K' J * Th i K' K) * b K) * ψ =
        -(s * ψ) * (∑ i, Th i K J * D K i) +
          s * ψ * ((∑ i, ∑ K', Th i K' J * Th i K' K) * b K) := fun K ↦ by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hA, hB, hC, hR2, hR3]
  ring

/-! ### The pointwise chart identity -/

section Pointwise

variable (x₀ : M) {p : ℕ}

theorem gradient_support_zero {ψ : (𝔼 n) → ℝ} {y : 𝔼 n} (hy : y ∉ tsupport ψ) :
    gradient ψ y = 0 := by
  rw [(notMem_tsupport_iff_eventuallyEq.mp hy).gradient_eq]; simp [gradient]

/-- **Pointwise chart identity.**  For `y` in the chart target,
`√det g · ⟨∇β, ∇φ_{ψ,J}⟩(Ψ y) = ⟨A ∇b_J, ∇ψ⟩ + ∑_K ⟨B_{JK}, ∇ψ⟩ b_K
  + ∑_K (⟨C_{JK}, ∇b_K⟩ + c_{JK} b_K) ψ`. -/
theorem pointwise_covInner_chart (β : Form (𝔼 n) M p) (hβ : IsSmoothForm β)
    (J : Set.powersetCard (Fin n) p) {ψ : (𝔼 n) → ℝ}
    (hψ : IsTestFunctionOn (chartΩ (n := n) x₀ (univ : Set M)) ψ) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    √(chartGram x₀ y).det *
        covInner β (chartTestForm x₀ J ψ) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      ⟪chartA x₀ y (gradient (chartComp x₀ J β) y), gradient ψ y⟫ +
        ∑ K, ⟪chartCoefB x₀ J K y, gradient ψ y⟫ * chartComp x₀ K β y +
        ∑ K, (⟪chartCoefC x₀ J K y, gradient (chartComp x₀ K β) y⟫ +
          chartCoefc x₀ J K y * chartComp x₀ K β y) * ψ y := by
  classical
  have hψT : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hψ.2.2.trans inter_subset_left
  have hφs := isSmoothForm_chartTestForm x₀ J hψ.1 hψ.2.1 hψT
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  rw [covInner_apply_chart x₀ β _ hβ hφs hy]
  set s := √(chartGram x₀ y).det with hs
  have hψd : DifferentiableAt ℝ ψ y := (hψ.1.differentiable (by simp)) y
  have hc : ∀ K, chartComp x₀ K (chartTestForm x₀ J ψ) =ᶠ[𝓝 y]
      fun y' ↦ ψ y' * (if J = K then (1 : ℝ) else 0) := fun K ↦ by
    filter_upwards [ho.mem_nhds hy] with y' hy'
    exact chartComp_chartTestForm x₀ J K ψ hy'
  have hd : ∀ (K : Set.powersetCard (Fin n) p) (i : Fin n),
      fderiv ℝ (chartComp x₀ K (chartTestForm x₀ J ψ)) y (coordFrame x₀ i y) =
        (if J = K then (1 : ℝ) else 0) * fderiv ℝ ψ y (coordFrame x₀ i y) := fun K i ↦ by
    rw [(hc K).fderiv_eq, fderiv_mul_const hψd]
    by_cases h : J = K <;> simp [h]
  have hY : ∀ (i : Fin n) (K : Set.powersetCard (Fin n) p),
      fderiv ℝ (chartComp x₀ K (chartTestForm x₀ J ψ)) y (coordFrame x₀ i y) -
          ∑ L, chartThetaIdx x₀ i K L y * chartComp x₀ L (chartTestForm x₀ J ψ) y =
        (if J = K then fderiv ℝ ψ y (coordFrame x₀ i y) else 0) -
          chartThetaIdx x₀ i K J y * ψ y := by
    intro i K
    rw [hd]
    have : ∑ L, chartThetaIdx x₀ i K L y * chartComp x₀ L (chartTestForm x₀ J ψ) y =
        chartThetaIdx x₀ i K J y * ψ y := by
      simp only [chartComp_chartTestForm x₀ J _ ψ hy, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single J]
      · simp [mul_comm]
      · intro L _ hL; simp [Ne.symm hL]
      · simp
    rw [this]
    by_cases h : J = K <;> simp [h]
  simp_rw [hY]
  rw [weak_algebra s (ψ y) J (fun K i ↦ fderiv ℝ (chartComp x₀ K β) y (coordFrame x₀ i y))
    (fun i K L ↦ chartThetaIdx x₀ i K L y) (fun L ↦ chartComp x₀ L β y)
    (fun i ↦ fderiv ℝ ψ y (coordFrame x₀ i y))]
  have P1 : ⟪chartA x₀ y (gradient (chartComp x₀ J β) y), gradient ψ y⟫ =
      s * ∑ i, fderiv ℝ (chartComp x₀ J β) y (coordFrame x₀ i y) *
        fderiv ℝ ψ y (coordFrame x₀ i y) := by
    rw [chartA, ContinuousLinearMap.smul_apply, real_inner_smul_left,
      ← sum_inner_coordFrame x₀ hy]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_apply', real_inner_comm, inner_gradient_apply']
  have P2 : ∀ K, ⟪chartCoefB x₀ J K y, gradient ψ y⟫ =
      -s * ∑ i, chartThetaIdx x₀ i J K y * fderiv ℝ ψ y (coordFrame x₀ i y) := by
    intro K
    rw [chartCoefB, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm, inner_gradient_apply']
  have P3 : ∀ K, ⟪chartCoefC x₀ J K y, gradient (chartComp x₀ K β) y⟫ =
      -s * ∑ i, chartThetaIdx x₀ i K J y * fderiv ℝ (chartComp x₀ K β) y (coordFrame x₀ i y) := by
    intro K
    rw [chartCoefC, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm, inner_gradient_apply']
  rw [P1]
  simp only [P2, P3, chartCoefc, ← hs]

end Pointwise

end RicciGeometry
