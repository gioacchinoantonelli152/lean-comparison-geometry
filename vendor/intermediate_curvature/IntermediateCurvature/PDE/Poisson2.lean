module

public import IntermediateCurvature.PDE.ChartTransfer3
public import IntermediateCurvature.PDE.Dirichlet4

/-!
# The Poisson problem `Δw = c`, zero boundary values: variational part

* `IsPoissonSeq μ U c C φ`: test functions `φ_k` on `U`, fast Cauchy in `L²(μ)` (constant `C`) and
  in the Dirichlet energy, with `c ∫ψ + ∫⟪∇φ_k, ∇ψ⟫ → 0` for every test function `ψ` on `U`
  (Euler–Lagrange equation of `w ↦ ½∫‖∇w‖² + c∫w`, i.e. `Δw = c` weakly).
* `exists_isPoissonSeq`: such a sequence exists when `U` has compact closure and satisfies a
  Poincaré inequality (`exists_minimizing_seq` with `ℓ(φ) = c∫φ`; the energy is bounded below by
  the Poincaré inequality).
* `IsPoissonSeq.chart_conv`, `IsPoissonSeq.l2`: the convergence statements of
  `IsDirichletSeq.chart_conv` / `IsDirichletSeq.l2`, which use only the Cauchy fields
  (proofs copied verbatim).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- `φ` is a **Poisson sequence** for `Δw = c` on `U` (zero boundary values, `L²` constant `C`). -/
def IsPoissonSeq (μ : Measure M) (U : Set M) (c C : ℝ) (φ : ℕ → M → ℝ) : Prop :=
  (∀ k, IsTestFnOn (𝔼 n) U (φ k)) ∧
    (∀ N k l, N ≤ k → N ≤ l → ∫ x, (φ k x - φ l x) ^ 2 ∂μ ≤ C * (1 / 4 : ℝ) ^ N) ∧
    (∀ N k l, N ≤ k → N ≤ l →
      ∫ x, ‖rgrad (E := 𝔼 n) (φ k - φ l) x‖ ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ N) ∧
    ∀ ψ, IsTestFnOn (𝔼 n) U ψ →
      Tendsto (fun k ↦ c * ∫ x, ψ x ∂μ + dirE (n := n) μ (φ k) ψ) atTop (𝓝 0)

/-- The pointwise bound behind the lower bound of the Poisson energy. -/
theorem two_mul_mul_ge (c a C' : ℝ) (hC' : 0 < C') : -(a ^ 2 / C') - C' * c ^ 2 ≤ 2 * c * a := by
  have h : 0 ≤ (a + C' * c) ^ 2 / C' := div_nonneg (sq_nonneg _) hC'.le
  have e : (a + C' * c) ^ 2 / C' = a ^ 2 / C' + 2 * c * a + C' * c ^ 2 := by
    field_simp
    ring
  linarith

/-- **Variational Poisson sequence.** -/
theorem exists_isPoissonSeq (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {C : ℝ} (hP : DirichletPoincare (n := n) μ U C) (hC : 0 ≤ C)
    (c : ℝ) : ∃ φ : ℕ → M → ℝ, IsPoissonSeq (n := n) μ U c C φ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set T := mTestSubmodule (𝔼 n) U with hT
  set B : T → T → ℝ := fun a b ↦ dirE (n := n) μ (a : M → ℝ) (b : M → ℝ) with hB
  set ℓ : T → ℝ := fun b ↦ c * ∫ x, (b : M → ℝ) x ∂μ with hℓ
  have hTe : ∀ a : T, IsTestFnOn (𝔼 n) U (a : M → ℝ) := fun a ↦ mem_mTestSubmodule.mp a.2
  have hint : ∀ a : T, Integrable (a : M → ℝ) μ := fun a ↦
    (hTe a).1.continuous.integrable_of_hasCompactSupport (hTe a).2.1
  have hBadd : ∀ a b c : T, B (a + b) c = B a c + B b c := fun a b c ↦
    dirE_add_left hμ (hTe a).1 (hTe b).1 (hTe c)
  have hBsmul : ∀ (t : ℝ) (a b : T), B (t • a) b = t * B a b := fun t a b ↦
    dirE_smul_left (hTe a).1 t
  have hℓadd : ∀ a b : T, ℓ (a + b) = ℓ a + ℓ b := fun a b ↦ by
    simp only [hℓ, Submodule.coe_add, Pi.add_apply]
    rw [integral_add (hint a) (hint b)]
    ring
  have hℓsmul : ∀ (t : ℝ) (a : T), ℓ (t • a) = t * ℓ a := fun t a ↦ by
    simp only [hℓ, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    ring
  set C' := C + 1 with hC'
  have hC'0 : 0 < C' := by linarith
  have hμU : μ U ≠ (⊤ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hUc.measure_lt_top).ne
  have hI : Integrable (U.indicator fun _ ↦ C' * c ^ 2) μ :=
    (integrableOn_const hμU).integrable_indicator hU.measurableSet
  set K := ∫ x, U.indicator (fun _ ↦ C' * c ^ 2) x ∂μ with hK
  have hbd : ∀ a : T, -K ≤ B a a + 2 * ℓ a := by
    intro a
    have ha := hTe a
    have hc2 : HasCompactSupport (fun x ↦ (a : M → ℝ) x ^ 2) :=
      ha.2.1.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    have ha2 : Integrable (fun x ↦ (a : M → ℝ) x ^ 2) μ :=
      (ha.1.continuous.pow 2).integrable_of_hasCompactSupport hc2
    have ha2' : Integrable (fun x ↦ -((a : M → ℝ) x ^ 2 / C')) μ := (ha2.div_const C').neg
    have hpt : (fun x ↦ -((a : M → ℝ) x ^ 2 / C') - U.indicator (fun _ ↦ C' * c ^ 2) x) ≤
        fun x ↦ 2 * c * (a : M → ℝ) x := by
      intro x
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]
        exact two_mul_mul_ge c _ C' hC'0
      · have hx' : x ∉ tsupport (a : M → ℝ) := fun h ↦ hx (ha.2.2 h)
        simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx']
    have hmono : ∫ x, (-((a : M → ℝ) x ^ 2 / C') - U.indicator (fun _ ↦ C' * c ^ 2) x) ∂μ ≤
        ∫ x, 2 * c * (a : M → ℝ) x ∂μ :=
      integral_mono (ha2'.sub hI) ((hint a).const_mul (2 * c)) hpt
    rw [integral_sub ha2' hI, integral_neg, integral_div, integral_const_mul] at hmono
    have hPa := hP _ ha
    have hBa : B a a = ∫ x, ‖rgrad (E := 𝔼 n) (a : M → ℝ) x‖ ^ 2 ∂μ := dirE_self_eq _
    have hB0 : 0 ≤ B a a := dirE_self_nonneg _
    have h1 : (∫ x, (a : M → ℝ) x ^ 2 ∂μ) / C' ≤ B a a := by
      rw [div_le_iff₀ hC'0]
      nlinarith
    simp only [hℓ]
    nlinarith
  obtain ⟨φ, hφ1, hφ2⟩ := exists_minimizing_seq B ℓ hBadd hBsmul (fun a b ↦ dirE_comm _ _)
    (fun a ↦ dirE_self_nonneg _) hℓadd hℓsmul hbd
  have hφ : ∀ k, IsTestFnOn (𝔼 n) U (φ k : M → ℝ) := fun k ↦ hTe (φ k)
  have hE : ∀ N k l, N ≤ k → N ≤ l →
      dirE (n := n) μ ((φ k : M → ℝ) - (φ l : M → ℝ)) ((φ k : M → ℝ) - (φ l : M → ℝ)) ≤ (1 / 4 : ℝ) ^ N :=
    fun N k l hk hl ↦ by simpa [hB] using hφ1 N k l hk hl
  refine ⟨fun k ↦ (φ k : M → ℝ), hφ, fun N k l hk hl ↦ ?_, fun N k l hk hl ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have h1 := hP _ ((hφ k).sub (hφ l))
    have h2 := hE N k l hk hl
    rw [dirE_self_eq] at h2
    calc ∫ x, ((φ k : M → ℝ) x - (φ l : M → ℝ) x) ^ 2 ∂μ
        = ∫ x, ((φ k : M → ℝ) - (φ l : M → ℝ)) x ^ 2 ∂μ := rfl
      _ ≤ C * ∫ x, ‖rgrad (E := 𝔼 n) ((φ k : M → ℝ) - (φ l : M → ℝ)) x‖ ^ 2 ∂μ := h1
      _ ≤ C * (1 / 4 : ℝ) ^ N := mul_le_mul_of_nonneg_left h2 hC
  · have h2 := hE N k l hk hl
    rwa [dirE_self_eq] at h2
  · have := hφ2 ⟨ψ, mem_mTestSubmodule.mpr hψ⟩
    simpa [hB, hℓ] using this

/-- Convergence in the chart, on a compact subset `K` of the chart target. -/
theorem IsPoissonSeq.chart_conv (hμ : IsRiemannianVolume n M μ) {U : Set M} {c : ℝ}
    {C : ℝ} {φ : ℕ → M → ℝ} (hD : IsPoissonSeq (n := n) μ U c C φ) (hC : 0 ≤ C) (x₀ : M)
    {K : Set (𝔼 n)} (hK : IsCompact K) (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    (∀ k, MemLp (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K)) ∧
    MemLp (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K) ∧
    Tendsto (fun k ↦ eLpNorm (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm - limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K)) atTop
      (𝓝 0) ∧
    (∀ k, MemLp (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) 2 (volume.restrict K)) ∧
    MemLp (chartGradLim x₀ φ) 2 (volume.restrict K) ∧
    Tendsto (fun k ↦ eLpNorm (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) - chartGradLim x₀ φ) 2
      (volume.restrict K)) atTop (𝓝 0) ∧
    (∀ᵐ y ∂(volume.restrict K), Tendsto (fun k ↦ gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y) atTop
      (𝓝 (chartGradLim x₀ φ y))) := by
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower x₀ hK hKT
  obtain ⟨c₀, hc0, hc⟩ := exists_elliptic_chartQ x₀ hK hKT
  have hTo := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hKm := hK.measurableSet
  have hgT : ∀ k, ContDiffOn ℝ ∞ (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun k ↦
    contDiffOn_comp_extChartAt_symm (hD.1 k).1 x₀
  have hgradT : ∀ k, ContinuousOn (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun k ↦
    continuousOn_gradient hTo ((hgT k).of_le (by simp))
  have htest : ∀ k l, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (φ k - φ l) ∧ HasCompactSupport (φ k - φ l) :=
    fun k l ↦ ⟨(hD.1 k).1.sub (hD.1 l).1, (hD.1 k).2.1.sub (hD.1 l).2.1⟩
  -- values
  have hval := limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict K)
    (f := fun k ↦ φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (a := C / d)
    (fun k ↦ ((hgT k).continuousOn.mono hKT).aestronglyMeasurable hKm) (by positivity)
    (fun k l ↦ (((hgT k).continuousOn.sub (hgT l).continuousOn).mono hKT).norm.pow 2
      |>.integrableOn_compact hK)
    (fun N k l hk hl ↦ by
      have h1 := chart_integral_sq_le hμ x₀ hK hKT hd (htest k l).1 (htest k l).2
      have h2 := hD.2.1 N k l hk hl
      have h3 : d * ∫ y in K, ‖(φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y - (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 ≤
          C * (1 / 4 : ℝ) ^ N := by
        exact le_trans h1 h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
      linarith)
  have hmemv : ∀ k, MemLp (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict K) := fun k ↦
    memLp_two_of_continuousOn hK ((hgT k).continuousOn.mono hKT)
  -- gradients
  have hgrad := limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict K)
    (f := fun k ↦ gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) (a := 1 / (c₀ * d))
    (fun k ↦ ((hgradT k).mono hKT).aestronglyMeasurable hKm) (by positivity)
    (fun k l ↦ (((hgradT k).sub (hgradT l)).mono hKT).norm.pow 2 |>.integrableOn_compact hK)
    (fun N k l hk hl ↦ by
      have h1 := chart_integral_grad_sq_le hμ x₀ hK hKT hd0.le hd hc (htest k l).1 (htest k l).2
      have h2 := hD.2.2.1 N k l hk hl
      have heq : ∫ y in K, c₀ * ‖gradient ((φ k - φ l) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 =
          c₀ * ∫ y in K, ‖gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y - gradient (φ l ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hKm fun y hy ↦ ?_
        have hdk := ((hgT k).differentiableOn (by simp)).differentiableAt
          (hTo.mem_nhds (hKT hy))
        have hdl := ((hgT l).differentiableOn (by simp)).differentiableAt
          (hTo.mem_nhds (hKT hy))
        rw [← gradient_sub_apply hdk hdl]
        rfl
      rw [heq] at h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith)
  have hmemg : ∀ k, MemLp (gradient (φ k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) 2 (volume.restrict K) := fun k ↦
    memLp_two_of_continuousOn hK ((hgradT k).mono hKT)
  refine ⟨hmemv, ?_, hval.2, hmemg, ?_, hgrad.2, hgrad.1⟩
  · exact memLp_of_tendsto_eLpNorm hmemv
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmemv k).aestronglyMeasurable) hval.1) hval.2
  · exact memLp_of_tendsto_eLpNorm hmemg
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmemg k).aestronglyMeasurable) hgrad.1) hgrad.2

variable {U : Set M} {c C : ℝ} {φ : ℕ → M → ℝ}

/-- `φ_k → lim φ_k` a.e. and in `L²(μ)`. -/
theorem IsPoissonSeq.l2 (hμ : IsRiemannianVolume n M μ)
    (hD : IsPoissonSeq (n := n) μ U c C φ) (hC : 0 ≤ C) :
    (∀ᵐ x ∂μ, Tendsto (fun k ↦ φ k x) atTop (𝓝 (limFn φ x))) ∧
      Tendsto (fun k ↦ eLpNorm (φ k - limFn φ) 2 μ) atTop (𝓝 0) :=
  limUnder_ae_and_tendsto_eLpNorm (μ := μ) (f := φ)
    (fun k ↦ (hD.1 k).1.continuous.aestronglyMeasurable) hC
    (fun k l ↦ by
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact integrable_sq_sub_of_isTestFnOn hμ (hD.1 k) (hD.1 l))
    (fun N k l hk hl ↦ by
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact hD.2.1 N k l hk hl)

end IntermediateCurvature.PDE
