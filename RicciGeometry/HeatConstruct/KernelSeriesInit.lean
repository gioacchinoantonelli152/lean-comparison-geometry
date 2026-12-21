module

public import RicciGeometry.HeatConstruct.KernelSeriesInt
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The initial condition, spectral part (heat-kernel construction)

For `ψ` continuous on a compact `M` whose coefficients `c_i = ∫ ψ φ_i` satisfy the absolute pointwise
expansion at `y`, `∫ H(x, y, t) ψ(x) dμ(x) → ψ(y)` as `t → 0⁺`.  The expansion hypothesis is discharged
for smooth `ψ` in later files (`c_i = lam_i^{-m} ∫ (-Δ)^m ψ φ_i`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Filter
open scoped Topology

set_option linter.unusedSectionVars false

namespace RicciGeometry

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Countable ι] {μ : Measure M} [IsFiniteMeasure μ] {φ : ι → M → ℝ} {lam : ι → ℝ}

/-- Spectral initial condition: if `ψ` is continuous on compact `M`, `ψ(y) = avg ψ + ∑ c_i φ_i(y)` with
`c_i = ∫ ψ φ_i` and `∑ |c_i| |φ_i(y)| < ∞`, then `∫ H(x, y, t) ψ(x) dμ(x) → ψ(y)` as `t → 0⁺`. -/
theorem heatKer_initial [CompactSpace M] (h : HeatKerEigenData μ φ lam) (y : M) {ψ : M → ℝ}
    (hψ : Continuous ψ)
    (hexp : ψ y = (μ.real univ)⁻¹ * ∫ x, ψ x ∂μ + ∑' i, (∫ x, ψ x * φ i x ∂μ) * φ i y)
    (hsum : Summable fun i => |∫ x, ψ x * φ i x ∂μ| * |φ i y|) :
    Tendsto (fun t => ∫ x, heatKer μ φ lam x y t * ψ x ∂μ) (𝓝[>] 0) (𝓝 (ψ y)) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuousOn
  have hB' : ∀ z, |ψ z| ≤ B := fun z => by simpa using hB z (mem_univ z)
  set c : ι → ℝ := fun i => ∫ x, ψ x * φ i x ∂μ with hc
  have hform : ∀ t : ℝ, 0 < t → ∫ x, heatKer μ φ lam x y t * ψ x ∂μ =
      (μ.real univ)⁻¹ * ∫ x, ψ x ∂μ + ∑' i, Real.exp (-lam i * t) * (c i * φ i y) := by
    intro t ht
    have e : ∀ x, heatKer μ φ lam x y t = heatKer μ φ lam y x t := fun x => heatKer_symm _ _ _
    simp_rw [e]
    rw [heatKer_integral_mul h ht y hψ hB']
    congr 1
    refine tsum_congr fun i => ?_
    have : ∫ z, φ i z * ψ z ∂μ = c i := by
      simp only [hc]; exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
    rw [this]; ring
  have hlim : Tendsto (fun t : ℝ => ∑' i, Real.exp (-lam i * t) * (c i * φ i y)) (𝓝[>] 0)
      (𝓝 (∑' i, c i * φ i y)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun i => |c i| * |φ i y|) hsum
      (fun i => ?_) ?_
    · have : Tendsto (fun t : ℝ => Real.exp (-lam i * t) * (c i * φ i y)) (𝓝 0)
          (𝓝 (Real.exp (-lam i * 0) * (c i * φ i y))) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht k
      have hk := h.lam_pos k
      have : Real.exp (-lam k * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 ht])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-lam k * t) * (|c k| * |φ k y|) ≤ 1 * (|c k| * |φ k y|) := by gcongr
        _ = _ := one_mul _
  have := (hlim.const_add ((μ.real univ)⁻¹ * ∫ x, ψ x ∂μ))
  rw [hexp]
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hform t ht).symm

end RicciGeometry
