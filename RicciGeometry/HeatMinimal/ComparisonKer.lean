module

public import RicciGeometry.HeatMinimal.Kato
public import RicciGeometry.HeatMinimal.DirichletKernelBound

/-!
# Comparison theorem: the kernel side

For eigendata `E` of a precompact open `U`, `x ∈ M` and `τ > 0`, let `p_τ = hmHeatKerE E · x τ`.

* `hmCmp_hmKer_hasDerivAt`, `hmCmp_deriv_ae`: `τ ↦ k^τ_x` is differentiable in `L²(U)`, with
  derivative represented by `Δ p_τ`;
* `hmCmp_slice_smooth`, `hmCmp_isH10Limit`: `p_τ` is smooth on `U` and an `H¹₀` limit (it represents
  `k^τ_x = ι(ι†((1 - L) P_{τ/2} k^{τ/2}_x))`);
* `hmCmp_zero`: if `p ≥ 0`, then `Δ p_τ = 0 = ∇ p_τ` on the zero set of `p_τ` in `U` (space-time
  minima);
* `hmCmp_key`: the duality inequality `∫_U f Δp_τ ≤ ∫_U p_τ Δf` for `f ≥ 0` smooth (Kato plus
  pairing);
* `hmCmp_integrableOn`: `p_τ · g` is integrable on `U` for `g` continuous on `closure U`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}

section Kernel

variable [SigmaCompactSpace M]

/-- The kernel vector `τ ↦ k^τ_x` is differentiable in `L²(U)`. -/
theorem hmCmp_hmKer_hasDerivAt (E : HmEig hμ hU) (x : M) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun σ ↦ hmKer E σ x) (hmSGd E.b E.hl 1 (τ / 2) (hmKer E (τ / 2) x)) τ := by
  have h2 : 0 < τ / 2 := by linarith
  have hd : HasDerivAt (fun σ ↦ hmSGd E.b E.hl 0 (σ - τ / 2)) (hmSGd E.b E.hl 1 (τ / 2)) τ := by
    have := (hmSGd_hasDerivAt E.b E.hl 0 (t := τ - τ / 2) (by linarith)).comp_sub_const τ (τ / 2)
    rwa [zero_add, show τ - τ / 2 = τ / 2 by ring] at this
  have hd2 := hd.clm_apply (hasDerivAt_const τ (hmKer E (τ / 2) x))
  simp only [map_zero, add_zero] at hd2
  refine hd2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show τ / 2 < τ by linarith)] with σ hσ
  have hσ' : 0 < σ - τ / 2 := by simp only [mem_Ioi] at hσ; linarith
  rw [← hmSG_eq_hmSGd E.b E.hl hσ', ← hmKer_add_time E h2 hσ'.le,
    show τ / 2 + (σ - τ / 2) = σ by ring]

/-- The smooth slice `p_τ = hmHeatKerE E · x τ` on `U`. -/
theorem hmCmp_slice_smooth (E : HmEig hμ hU) (x : M) {τ : ℝ} (hτ : 0 < τ) :
    ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun w ↦ hmHeatKerE E w x τ) U := by
  have h2 : 0 < τ / 2 := by linarith
  refine (hmSGRep_spec E (show 0 < τ - τ / 2 by linarith) (hmKer E (τ / 2) x)).1.congr
    fun w hw ↦ ?_
  exact hmHeatKerE_eq_rep E h2 (by linarith) hw x

/-- The `L²` time derivative of `k^τ_x` is represented by `Δ p_τ` on `U`. -/
theorem hmCmp_deriv_ae (E : HmEig hμ hU) (x : M) {τ : ℝ} (hτ : 0 < τ) :
    ⇑(hmSGd E.b E.hl 1 (τ / 2) (hmKer E (τ / 2) x)) =ᵐ[μ.restrict U]
      fun z ↦ rlap (𝔼 n) (fun w ↦ hmHeatKerE E w x τ) z := by
  have h2 : 0 < τ / 2 := by linarith
  have h4 : 0 < τ / 2 / 2 := by linarith
  have e : hmSG E.b E.hl (τ / 2 / 2) (hmSGd E.b E.hl 1 (τ / 2 / 2) (hmKer E (τ / 2) x)) =
      hmSGd E.b E.hl 1 (τ / 2) (hmKer E (τ / 2) x) := by
    rw [hmSG_hmSGd E h4.le h4 1 _, add_halves]
  obtain ⟨-, hae⟩ := hmSGRep_spec E h4 (hmSGd E.b E.hl 1 (τ / 2 / 2) (hmKer E (τ / 2) x))
  rw [e] at hae
  refine hae.symm.trans ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  rw [← hmSGRep_rlap E h2 _ hz]
  have hsm : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (hmSGRep E (τ / 2) (hmKer E (τ / 2) x)) z :=
    ((hmSGRep_spec E h2 _).1.contMDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have hloc : (fun w ↦ hmHeatKerE E w x τ) =ᶠ[𝓝 z] hmSGRep E (τ / 2) (hmKer E (τ / 2) x) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [hmHeatKerE_eq_rep E h2 (by linarith) hw x, show τ - τ / 2 = τ / 2 by ring]
  exact (rlap_congr hsm hloc).symm

/-- `p_τ` is an `H¹₀` limit on `U`. -/
theorem hmCmp_isH10Limit (E : HmEig hμ hU) (x : M) {τ : ℝ} (hτ : 0 < τ) :
    IsH10Limit (n := n) μ U (fun w ↦ hmHeatKerE E w x τ) := by
  have h2 : 0 < τ / 2 := by linarith
  set g := hmKer E (τ / 2) x with hg
  set w : HmH10 hμ U := (hmIota hμ hU).adjoint (E.u (τ / 2) 0 g - E.u (τ / 2) 1 g) with hw
  have hιw : hmIota hμ hU w = hmKer E τ x := by
    have e1 : hmIota hμ hU w = hmRes hμ hU (E.u (τ / 2) 0 g - E.u (τ / 2) 1 g) := by
      rw [hw, hmRes, ContinuousLinearMap.comp_apply]
    rw [e1, E.res_u_sub h2 0 g]
    simp only [HmEig.u]
    rw [← hmSG_eq_hmSGd E.b E.hl h2, hg, ← hmKer_add_time E h2 h2.le, add_halves]
  refine (hmH10_isH10Limit hU w (hmCmp_slice_smooth E x hτ) ?_).1
  rw [hιw]
  exact hmHeatKerE_ae E hτ x

/-- On the zero set of a nonnegative kernel slice, its Laplacian and gradient vanish. -/
theorem hmCmp_zero (E : HmEig hμ hU) (x : M) {τ : ℝ} (hτ : 0 < τ)
    (hnn : ∀ w σ, 0 ≤ hmHeatKerE E w x σ) {z : M} (hz : z ∈ U)
    (h0 : hmHeatKerE E z x τ = 0) :
    rlap (𝔼 n) (fun w ↦ hmHeatKerE E w x τ) z = 0 ∧
      rgrad (E := 𝔼 n) (fun w ↦ hmHeatKerE E w x τ) z = 0 := by
  constructor
  · have hmin : IsLocalMin (fun σ ↦ hmHeatKerE E z x σ) τ :=
      Eventually.of_forall fun σ ↦ by
        show hmHeatKerE E z x τ ≤ hmHeatKerE E z x σ
        rw [h0]; exact hnn z σ
    exact hmin.hasDerivAt_eq_zero (hmHeatKerE_heat E hz x hτ)
  · have hd : MDiffAt (fun w ↦ hmHeatKerE E w x τ) z :=
      ((hmCmp_slice_smooth E x hτ).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
    have hmax : IsLocalMax (fun w ↦ -hmHeatKerE E w x τ) z :=
      Eventually.of_forall fun w ↦ by
        show -hmHeatKerE E w x τ ≤ -hmHeatKerE E z x τ
        rw [h0, neg_zero, neg_nonpos]; exact hnn w τ
    have h1 := rgrad_eq_zero_of_isLocalMax (E := 𝔼 n) (f := fun w ↦ -hmHeatKerE E w x τ) hd.neg hmax
    rw [rgrad_neg] at h1
    simpa using h1

end Kernel

/-- An `H¹₀` limit has square-integrable gradient on `U`. -/
theorem hmCmp_grad_sq_integrable [ConnectedSpace M] (hμ : IsRiemannianVolume n M μ) {v : M → ℝ}
    (hv : IsH10Limit (n := n) μ U v) :
    IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) v x‖ ^ 2) U μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨φ, hφ, -, hi1, -, -⟩ := hv
  have hφ2 : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) (φ 0) x‖ ^ 2) U μ :=
    (integrable_norm_rgrad_sq_of_isTestFnOn hμ (hφ 0).1 (hφ 0).2.1).integrableOn
  refine Integrable.mono' ((hφ2.const_mul 2).add ((hi1 0).const_mul 2))
    (aestronglyMeasurable_norm_rgrad_sq v) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := norm_sq_le_of_sub (rgrad (E := 𝔼 n) v y) (rgrad (E := 𝔼 n) (φ 0) y) one_pos
  rw [norm_sub_rev] at this
  simp only [Pi.add_apply]
  linarith

section Key

variable [SigmaCompactSpace M]

/-- `(Δ p_τ)²` is integrable on `U`. -/
theorem hmCmp_lap_sq (E : HmEig hμ hU) (x : M) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun z ↦ rlap (𝔼 n) (fun w ↦ hmHeatKerE E w x τ) z ^ 2) U μ :=
  ((Lp.memLp (hmSGd E.b E.hl 1 (τ / 2) (hmKer E (τ / 2) x))).integrable_sq).congr
    ((hmCmp_deriv_ae E x hτ).mono fun z hz ↦ by simp only [hz])

/-- **Duality inequality** (Kato plus pairing): `∫_U f Δp_τ ≤ ∫_U p_τ Δf` for `f ≥ 0` smooth with
the bounds of `hmKato`. -/
theorem hmCmp_key [ConnectedSpace M] (E : HmEig hμ hU) (x : M) {τ : ℝ} (hτ : 0 < τ)
    (hUf : μ U < ⊤) (hnn : ∀ w σ, 0 ≤ hmHeatKerE E w x σ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∀ z, 0 ≤ f z)
    (hb : ∃ B : ℝ, ∀ z ∈ U, |f z| ≤ B ∧ ‖rgrad (E := 𝔼 n) f z‖ ≤ B)
    (hgf : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) f z‖ ^ 2) U μ)
    (hΔf : IntegrableOn (fun z ↦ rlap (𝔼 n) f z ^ 2) U μ) :
    ∫ z in U, f z * rlap (𝔼 n) (fun w ↦ hmHeatKerE E w x τ) z ∂μ ≤
      ∫ z in U, hmHeatKerE E z x τ * rlap (𝔼 n) f z ∂μ := by
  have hp := hmCmp_isH10Limit E x hτ
  have hps := hmCmp_slice_smooth E x hτ
  have hK := hmKato hμ hU hUf hp hps (fun z _ ↦ hnn z τ) (hmCmp_grad_sq_integrable hμ hp)
    (hmCmp_lap_sq E x hτ) (fun z hz h0 ↦ hmCmp_zero E x hτ hnn hz h0) hf hf0 hb
  have hP := hmPairing hμ hU hp hf.contMDiffOn hgf hΔf
  have hc : ∫ z in U, ⟪rgrad (E := 𝔼 n) f z,
        rgrad (E := 𝔼 n) (fun w ↦ hmHeatKerE E w x τ) z⟫ ∂μ =
      ∫ z in U, ⟪rgrad (E := 𝔼 n) (fun w ↦ hmHeatKerE E w x τ) z,
        rgrad (E := 𝔼 n) f z⟫ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun z ↦ real_inner_comm _ _)
  linarith

/-- `p_τ · g` is integrable on `U` for `g` continuous on the compact closure of `U`. -/
theorem hmCmp_integrableOn (E : HmEig hμ hU) (hUc : IsCompact (closure U)) (x : M) {τ : ℝ}
    (hτ : 0 < τ) {g : M → ℝ} (hg : ContinuousOn g (closure U)) :
    IntegrableOn (fun z ↦ hmHeatKerE E z x τ * g z) U μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hUf : μ U < ⊤ := (measure_mono subset_closure).trans_lt hUc.measure_lt_top
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2 hUf.ne
  have hp : MemLp (fun z ↦ hmHeatKerE E z x τ) 2 (μ.restrict U) :=
    (Lp.memLp (hmKer E τ x)).ae_eq (hmHeatKerE_ae E hτ x).symm
  obtain ⟨C, hC⟩ := hUc.exists_bound_of_continuousOn hg
  exact (hp.integrable one_le_two).mul_bdd
    ((hg.mono subset_closure).aestronglyMeasurable hU.measurableSet)
    ((ae_restrict_iff' hU.measurableSet).2
      (Eventually.of_forall fun z hz ↦ hC z (subset_closure hz)))

end Key

end RicciGeometry
