module

public import RicciGeometry.HeatConstruct.CountingBasic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The heat-kernel series (heat-kernel construction)

Spectral data `φ i`, `lam i` on a finite measure space with a topology, an explicit interface
`HeatKerEigenData` (continuous, mean-zero, orthonormal eigenfunctions, positive eigenvalues, Parseval
completeness, the sup bound `heatCountSup`) so that the eigenfunction regularity results can plug in.
The kernel is `heatKer μ φ lam x y t = (μ univ)⁻¹ + ∑' i, exp(-lam i t) φ i x φ i y`.

This file: absolute and uniform convergence, continuity in `(x, y)`, symmetry.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Countable ι]

open scoped Classical in
/-- The interface of spectral data for the heat-kernel series on a finite measure space `(M, μ)`:
`φ i` are continuous, mean zero, orthonormal in `L²(μ)`; `lam i > 0`; the Parseval identity holds for
continuous functions (completeness of `{φ i}` in the mean-zero subspace); the sup bound `heatCountSup`
of K5 holds for some `C ≥ 0` and `j`; and `0 < μ(univ)`. -/
structure HeatKerEigenData (μ : Measure M) [IsFiniteMeasure μ] (φ : ι → M → ℝ) (lam : ι → ℝ) :
    Prop where
  cont : ∀ i, Continuous (φ i)
  mean_zero : ∀ i, ∫ x, φ i x ∂μ = 0
  orthonormal : ∀ i k, ∫ x, φ i x * φ k x ∂μ = if i = k then 1 else 0
  lam_pos : ∀ i, 0 < lam i
  complete : ∀ ψ : M → ℝ, Continuous ψ →
    Summable (fun i => (∫ x, ψ x * φ i x ∂μ) ^ 2) ∧
    ∫ x, ψ x ^ 2 ∂μ = (∫ x, ψ x ∂μ) ^ 2 / μ.real univ + ∑' i, (∫ x, ψ x * φ i x ∂μ) ^ 2
  sup : ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ heatCountSup φ lam C j
  vol_pos : 0 < μ univ

/-- The heat kernel `H(x, y, t) = (μ univ)⁻¹ + ∑ exp(-lam i t) φ i x φ i y`. -/
def heatKer (μ : Measure M) (φ : ι → M → ℝ) (lam : ι → ℝ) (x y : M) (t : ℝ) : ℝ :=
  (μ.real univ)⁻¹ + ∑' i, Real.exp (-lam i * t) * (φ i x * φ i y)

variable {μ : Measure M} [IsFiniteMeasure μ] {φ : ι → M → ℝ} {lam : ι → ℝ}

theorem heatKer_measurable (h : HeatKerEigenData μ φ lam) (i : ι) : Measurable (φ i) :=
  (h.cont i).measurable

theorem heatKer_norm_one (h : HeatKerEigenData μ φ lam) (i : ι) :
    ∫ x, φ i x * φ i x ∂μ = 1 := by
  simpa using h.orthonormal i i

/-- Uniform bound of the products `φ i x φ i y` by a summable family (after the heat weight). -/
theorem heatKer_summable_bound (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) :
    ∃ u : ι → ℝ, Summable u ∧ (∀ i, 0 ≤ u i) ∧
      ∀ i x y, |Real.exp (-lam i * t) * (φ i x * φ i y)| ≤ u i := by
  obtain ⟨C, j, hC, hS⟩ := h.sup
  refine ⟨fun i => C ^ 2 * (Real.exp (-lam i * t) * (1 + lam i) ^ (2 * j)), ?_, fun i => ?_,
    fun i x y => ?_⟩
  · exact (heatCount_summable hC hS (heatKer_measurable h) (heatKer_norm_one h)
      (fun i => (h.lam_pos i).le) ht (2 * j)).mul_left _
  · have := (h.lam_pos i).le
    positivity
  · have hl := (h.lam_pos i).le
    have bx := heatCount_bessel hC hS hl {i} (by simp) x
    have by' := heatCount_bessel hC hS hl {i} (by simp) y
    simp only [Finset.sum_singleton] at bx by'
    have hp : |φ i x * φ i y| ≤ C ^ 2 * (1 + lam i) ^ (2 * j) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (φ i x - φ i y), sq_nonneg (φ i x + φ i y)]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-lam i * t) * |φ i x * φ i y|
        ≤ Real.exp (-lam i * t) * (C ^ 2 * (1 + lam i) ^ (2 * j)) := by gcongr
      _ = _ := by ring

/-- Absolute convergence, uniformly in `(x, y)`: the dominating family is independent of `x, y`. -/
theorem heatKer_summable (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) (x y : M) :
    Summable (fun i => Real.exp (-lam i * t) * (φ i x * φ i y)) := by
  obtain ⟨u, hu, _, hb⟩ := heatKer_summable_bound h ht
  exact Summable.of_norm_bounded hu fun i => by simpa using hb i x y

/-- Uniform absolute convergence: one summable majorant for all `(x, y)`. -/
theorem heatKer_uniform_summable (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) :
    ∃ u : ι → ℝ, Summable u ∧ ∀ i x y, |Real.exp (-lam i * t) * (φ i x * φ i y)| ≤ u i :=
  let ⟨u, hu, _, hb⟩ := heatKer_summable_bound h ht
  ⟨u, hu, hb⟩

/-- Continuity of the kernel in `(x, y)`, by uniform convergence of continuous functions. -/
theorem heatKer_continuous (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : M × M => heatKer μ φ lam p.1 p.2 t) := by
  obtain ⟨u, hu, hb⟩ := heatKer_uniform_summable h ht
  unfold heatKer
  refine continuous_const.add (continuous_tsum (fun i => ?_) hu (fun i p => ?_))
  · exact continuous_const.mul (((h.cont i).comp continuous_fst).mul ((h.cont i).comp continuous_snd))
  · simpa using hb i p.1 p.2

theorem heatKer_symm (x y : M) (t : ℝ) : heatKer μ φ lam x y t = heatKer μ φ lam y x t := by
  unfold heatKer
  simp_rw [mul_comm (φ _ x) (φ _ y)]

/-- Uniform bound of the kernel. -/
theorem heatKer_bounded (h : HeatKerEigenData μ φ lam) {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, ∀ x y, |heatKer μ φ lam x y t| ≤ K := by
  obtain ⟨u, hu, hb⟩ := heatKer_uniform_summable h ht
  refine ⟨|(μ.real univ)⁻¹| + ∑' i, u i, fun x y => ?_⟩
  unfold heatKer
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  have h1 : ‖∑' i, Real.exp (-lam i * t) * (φ i x * φ i y)‖ ≤ ∑' i, u i :=
    tsum_of_norm_bounded hu.hasSum fun i => by simpa using hb i x y
  simpa using h1

end RicciGeometry
