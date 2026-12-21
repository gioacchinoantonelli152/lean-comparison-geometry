module

public import RicciGeometry.HeatConstruct.KernelSmoothMain

/-!
# Smooth heat series: the package

For the concrete eigendata and coefficients `a_i` with polynomial bounds, the series
`F(t, z) = c₀ + ∑ e^{-λ_i t} a_i φ_i(z)` is `C^∞` in `z` for `t > 0` and satisfies
`∂ₜ F(t, x) = Δ F(t, ·)(x)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Abs

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] {ι : Type*}
  {μ : Measure M} [IsFiniteMeasure μ] {φ : ι → M → ℝ} {lam : ι → ℝ}

/-- Pointwise polynomial bound of the eigenfunctions. -/
theorem heatKSm_eig_bound (h : HeatKerEigenData μ φ lam) :
    ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ i z, |φ i z| ≤ C * (1 + lam i) ^ j := by
  obtain ⟨C, j, hC, hS⟩ := h.sup
  refine ⟨C, j, hC, fun i z => ?_⟩
  have hl := (h.lam_pos i).le
  have b1 := heatCount_bessel hC hS hl {i} (by simp) z
  simp only [Finset.sum_singleton] at b1
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc φ i z ^ 2 ≤ C ^ 2 * (1 + lam i) ^ (2 * j) := b1
    _ = (C * (1 + lam i) ^ j) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm j 2]

end Abs

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M} {ι : Type*} [Countable ι]

/-- **Smooth heat series.** -/
theorem heatKSm_series_heat (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (a : ι → ℝ) (c₀ : ℝ)
    (ha1 : ∃ (A : ℝ) (k : ℕ), ∀ i, |a i| ≤ A * (1 + (ν i)⁻¹) ^ k)
    (ha2 : ∃ (A : ℝ) (k : ℕ), ∀ i z, |a i * heatEigFun hn hμ b ν i z| ≤ A * (1 + (ν i)⁻¹) ^ k) :
    (∀ t : ℝ, 0 < t → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun z => c₀ + ∑' i,
      Real.exp (-(ν i)⁻¹ * t) * (a i * heatEigFun hn hμ b ν i z))) ∧
    ∀ (x : M) (t : ℝ), 0 < t →
      HasDerivAt (fun s => c₀ + ∑' i, Real.exp (-(ν i)⁻¹ * s) * (a i * heatEigFun hn hμ b ν i x))
        (rlap (𝔼 n) (fun z => c₀ + ∑' i, Real.exp (-(ν i)⁻¹ * t) *
          (a i * heatEigFun hn hμ b ν i z)) x) t := by
  have := heatL2_isFiniteMeasure hμ
  have hd := heatEigS_kernelData hn hμ b ν hν heig
  have hb := heatKSm_chartBound_eigen hn hμ b ν hν heig
  have hl : ∀ i, 0 ≤ (ν i)⁻¹ := fun i => (inv_pos.2 (hν i)).le
  obtain ⟨A, k, hA⟩ := ha1
  obtain ⟨A', k', hA'⟩ := ha2
  have hw : ∀ s : ℝ, 0 < s → ∀ p : ℕ, Summable
      (fun i => (1 + (ν i)⁻¹) ^ p * Real.exp (-(ν i)⁻¹ * s)) :=
    fun s hs p => heatKSm_summable_weight hd hs p
  have hsm : ∀ t : ℝ, 0 < t → ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun z => c₀ + ∑' i,
      (Real.exp (-(ν i)⁻¹ * t) * a i) * heatEigFun hn hμ b ν i z) := by
    intro t ht
    refine heatKSm_spatial_smooth (φ := fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (lam := fun i ↦ (ν i)⁻¹)
      hl (fun i => heatEigFun_contMDiff hn hμ b ν hν heig i) hb c₀ _ fun p => ?_
    refine Summable.of_nonneg_of_le (fun i => by have := hl i; positivity) (fun i => ?_)
      ((hw t ht (k + p)).mul_left |A|)
    have hli := hl i
    have h1 : |a i| ≤ |A| * (1 + (ν i)⁻¹) ^ k :=
      (hA i).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(ν i)⁻¹ * t) * |a i| * (1 + (ν i)⁻¹) ^ p
        ≤ Real.exp (-(ν i)⁻¹ * t) * (|A| * (1 + (ν i)⁻¹) ^ k) * (1 + (ν i)⁻¹) ^ p := by
          gcongr
      _ = |A| * ((1 + (ν i)⁻¹) ^ (k + p) * Real.exp (-(ν i)⁻¹ * t)) := by
          rw [pow_add]; ring
  refine ⟨fun t ht => ?_, fun x t ht => ?_⟩
  · have e : (fun z => c₀ + ∑' i, Real.exp (-(ν i)⁻¹ * t) * (a i * heatEigFun hn hμ b ν i z)) =
        (fun z => c₀ + ∑' i, (Real.exp (-(ν i)⁻¹ * t) * a i) * heatEigFun hn hμ b ν i z) := by
      funext z
      congr 1
      exact tsum_congr fun i => (mul_assoc _ _ _).symm
    rw [e]
    exact hsm t ht
  · -- time derivative
    have hβ : ∀ s : ℝ, 0 < s → Summable (fun i => |a i * heatEigFun hn hμ b ν i x| *
        (1 + (ν i)⁻¹) * Real.exp (-(ν i)⁻¹ * s)) := by
      intro s hs
      refine Summable.of_nonneg_of_le (fun i => by have := hl i; positivity) (fun i => ?_)
        ((hw s hs (k' + 1)).mul_left |A'|)
      have hli := hl i
      have h1 : |a i * heatEigFun hn hμ b ν i x| ≤ |A'| * (1 + (ν i)⁻¹) ^ k' :=
        (hA' i x).trans (mul_le_mul_of_nonneg_right (le_abs_self A') (by positivity))
      calc |a i * heatEigFun hn hμ b ν i x| * (1 + (ν i)⁻¹) * Real.exp (-(ν i)⁻¹ * s)
          ≤ (|A'| * (1 + (ν i)⁻¹) ^ k') * (1 + (ν i)⁻¹) * Real.exp (-(ν i)⁻¹ * s) := by
            gcongr
        _ = |A'| * ((1 + (ν i)⁻¹) ^ (k' + 1) * Real.exp (-(ν i)⁻¹ * s)) := by
            rw [pow_succ]; ring
    have T1 := heatKSm_hasDerivAt_series (lam := fun i ↦ (ν i)⁻¹) hl
      (fun i => a i * heatEigFun hn hμ b ν i x) hβ c₀ ht
    -- the Laplacian
    have hu : Summable (fun i => |A'| * ((1 + (ν i)⁻¹) ^ k' * Real.exp (-(ν i)⁻¹ * t))) :=
      (hw t ht k').mul_left _
    have hu' : Summable (fun i => |A'| * ((1 + (ν i)⁻¹) ^ (k' + 1) * Real.exp (-(ν i)⁻¹ * t))) :=
      (hw t ht (k' + 1)).mul_left _
    have T3 := heatKSm_rlap_series hn hμ b ν hν heig c₀ (fun i => Real.exp (-(ν i)⁻¹ * t) * a i)
      _ _ hu hu'
      (fun i z => by
        have hli := hl i
        have h1 : |a i * heatEigFun hn hμ b ν i z| ≤ |A'| * (1 + (ν i)⁻¹) ^ k' :=
          (hA' i z).trans (mul_le_mul_of_nonneg_right (le_abs_self A') (by positivity))
        calc |Real.exp (-(ν i)⁻¹ * t) * a i * heatEigFun hn hμ b ν i z|
            = Real.exp (-(ν i)⁻¹ * t) * |a i * heatEigFun hn hμ b ν i z| := by
              rw [mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ Real.exp (-(ν i)⁻¹ * t) * (|A'| * (1 + (ν i)⁻¹) ^ k') := by gcongr
          _ = _ := by ring)
      (fun i z => by
        have hli := hl i
        have h1 : |a i * heatEigFun hn hμ b ν i z| ≤ |A'| * (1 + (ν i)⁻¹) ^ k' :=
          (hA' i z).trans (mul_le_mul_of_nonneg_right (le_abs_self A') (by positivity))
        calc |(ν i)⁻¹ * (Real.exp (-(ν i)⁻¹ * t) * a i) * heatEigFun hn hμ b ν i z|
            = (ν i)⁻¹ * Real.exp (-(ν i)⁻¹ * t) * |a i * heatEigFun hn hμ b ν i z| := by
              rw [show (ν i)⁻¹ * (Real.exp (-(ν i)⁻¹ * t) * a i) * heatEigFun hn hμ b ν i z =
                ((ν i)⁻¹ * Real.exp (-(ν i)⁻¹ * t)) * (a i * heatEigFun hn hμ b ν i z) by ring,
                abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (1 + (ν i)⁻¹) * Real.exp (-(ν i)⁻¹ * t) * (|A'| * (1 + (ν i)⁻¹) ^ k') := by
              gcongr
              linarith
          _ = _ := by rw [pow_succ]; ring)
      (hsm t ht) x
    have e : (fun z => c₀ + ∑' i, Real.exp (-(ν i)⁻¹ * t) * (a i * heatEigFun hn hμ b ν i z)) =
        (fun z => c₀ + ∑' i, (Real.exp (-(ν i)⁻¹ * t) * a i) * heatEigFun hn hμ b ν i z) := by
      funext z
      congr 1
      exact tsum_congr fun i => (mul_assoc _ _ _).symm
    rw [e, T3]
    have e2 : ∑' i, -((ν i)⁻¹ * (Real.exp (-(ν i)⁻¹ * t) * a i)) * heatEigFun hn hμ b ν i x =
        ∑' i, -(ν i)⁻¹ * Real.exp (-(ν i)⁻¹ * t) * (a i * heatEigFun hn hμ b ν i x) :=
      tsum_congr fun i => by ring
    rw [e2]
    exact T1

end RicciGeometry
