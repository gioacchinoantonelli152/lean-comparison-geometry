module

public import RicciGeometry.HeatMinimal.H10BridgeAux2
public import IntermediateCurvature.PDE.Dirichlet6

/-!
# The `H¹₀` bridge and the pairing

* `hmH10_isH10Limit`: if `w ∈ H¹₀(U)` and `u` is smooth on `U` with `u = ι w` a.e. on `U`, then
  `IsH10Limit μ U u` and `∫_U ‖∇u‖² + u² = ‖w‖²` (the fast approximating sequence `hmSeq w`,
  Fatou along it, and the a.e. identification of the chart gradients with `∇(u ∘ Ψ)`);
* `hmPairing`: for `IsH10Limit μ U v` and `p` smooth on `U` with `|∇p|², (Δp)² ∈ L¹(U)`:
  `∫_U ⟪∇v, ∇p⟫ = -∫_U v Δp` (Green's identity for test functions, passed to the limit).

Note: `hmPairing` carries `[ConnectedSpace M]` (as ruled by the author): the
IC lemmas for a global smooth extension (`exists_global_eq_near`) and for the measurability of
gradient pairings assume it.  `hmH10_isH10Limit` needs only `[SigmaCompactSpace M]`.
-/


@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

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
  {hμ : IsRiemannianVolume n M μ} {U : Set M}


/-- **Bridge.** If `w ∈ H¹₀(U)` and `u` is smooth on `U` with `u = ι w` a.e. on `U`, then
`u` is an `H¹₀` limit in the sense of `IsH10Limit` and `∫_U ‖∇u‖² + u² = ‖w‖²`. -/
theorem hmH10_isH10Limit [SigmaCompactSpace M] (hU : IsOpen U) (w : HmH10 hμ U) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U) (hae : u =ᵐ[μ.restrict U] ⇑(hmIota hμ hU w)) :
    IsH10Limit (n := n) μ U u ∧
      ∫ x in U, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 + u x ^ 2 ∂μ = ‖w‖ ^ 2 := by
  obtain ⟨hi0, hi1, hb0, hb1⟩ := hm_fatou hU w hu hae
  set φ : ℕ → M → ℝ := fun k ↦ (hmSeq w k : M → ℝ) with hφ
  have hT1 : Tendsto (fun k ↦ ∫ x in U, (φ k x - u x) ^ 2 ∂μ) atTop (𝓝 0) :=
    tendsto_of_le_mul_quarter_pow (a := 1) (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      fun k ↦ hb0 k
  have hT2 : Tendsto (fun k ↦ ∫ x in U, ‖rgrad (E := 𝔼 n) (φ k) x - rgrad (E := 𝔼 n) u x‖ ^ 2 ∂μ)
      atTop (𝓝 0) :=
    tendsto_of_le_mul_quarter_pow (a := 1) (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      fun k ↦ hb1 k
  refine ⟨⟨φ, fun k ↦ hmFn_isTest (hmSeq w k), hi0, hi1, hT1, hT2⟩, ?_⟩
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set ν : Measure M := μ.restrict U with hν
  -- measurability and `L²` membership
  have hga : ∀ k, MemLp (fun x ↦ ‖rgrad (E := 𝔼 n) (φ k) x‖) 2 ν := fun k ↦
    (memLp_two_iff_integrable_sq (hm_aesm_norm_rgrad (hmFn_contMDiff (hmSeq w k)))).2
      (integrable_norm_rgrad_sq_of_isTestFnOn hμ (hmFn_contMDiff (hmSeq w k))
        (hmFn_hasCompactSupport (hmSeq w k))).restrict
  have hAlim : ∀ᵐ x ∂ν, Tendsto (fun l ↦ ‖rgrad (E := 𝔼 n) (φ l) x‖) atTop
      (𝓝 (‖rgrad (E := 𝔼 n) u x‖)) := by
    rw [hν, ae_restrict_iff' hU.measurableSet]
    filter_upwards [hm_ae_tendsto_norm_rgrad hU w hu hae] with x hx hxU
    have h1 := hx hxU u hu
    rw [sub_self, norm_zero] at h1
    have h2 : Tendsto (fun l ↦ ‖rgrad (E := 𝔼 n) u x - rgrad (E := 𝔼 n) (φ l) x‖) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp h1
      rw [zero_pow two_ne_zero, Real.sqrt_zero] at this
      refine this.congr fun l ↦ ?_
      simp only [Function.comp, Real.sqrt_sq (norm_nonneg _)]
      rfl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun l ↦ norm_nonneg _) (fun l ↦ ?_) h2
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  have hAm : AEStronglyMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun l ↦ (hga l).aestronglyMeasurable) hAlim
  have hA2 : MemLp (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) 2 ν := by
    refine (memLp_two_iff_integrable_sq hAm).2 ?_
    refine Integrable.mono' (((hga 0).integrable_sq.const_mul 2).add (hi1 0 |>.const_mul 2))
      (hAm.pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := norm_sq_le_of_sub (rgrad (E := 𝔼 n) u x) (rgrad (E := 𝔼 n) (φ 0) x) one_pos
    rw [norm_sub_rev] at this
    simp only [Pi.add_apply]
    linarith
  have hu2 : MemLp u 2 ν := (Lp.memLp (hmIota hμ hU w)).ae_eq hae.symm
  have hφ2 : ∀ k, MemLp (φ k) 2 ν := fun k ↦ hmFn_memLp (hmSeq w k)
  -- convergence of the two parts
  have hT3 : Tendsto (fun k ↦ ∫ x, (‖rgrad (E := 𝔼 n) (φ k) x‖ - ‖rgrad (E := 𝔼 n) u x‖) ^ 2 ∂ν)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hT2
    refine integral_mono (((hga k).sub hA2).integrable_sq) (hi1 k) fun x ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  have hL1 := hm_integral_sq_tendsto hga hA2 hT3
  have hL2 := hm_integral_sq_tendsto hφ2 hu2 (by simpa using hT1)
  have hsum := hL1.add hL2
  -- the norms
  have hnorm : ∀ k, ∫ x, (‖rgrad (E := 𝔼 n) (φ k) x‖) ^ 2 ∂ν + ∫ x, (φ k x) ^ 2 ∂ν =
      ‖(hmSeq w k : HmH10 hμ U)‖ ^ 2 := fun k ↦ by
    rw [UniformSpace.Completion.norm_coe, hmTest_norm_sq]
    have e1 : ∫ x, (‖rgrad (E := 𝔼 n) (φ k) x‖) ^ 2 ∂ν = dirE (n := n) μ (φ k) (φ k) := by
      rw [hν]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans ?_
      · have : x ∉ tsupport (φ k) := fun h ↦ hx ((hmFn_isTest (hmSeq w k)).2.2 h)
        rw [IntermediateCurvature.PDE.rgrad_eq_zero_of_notMem_tsupport this, norm_zero, zero_pow two_ne_zero]
      · unfold dirE
        exact integral_congr_ae (Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)
    have e2 : ∫ x, (φ k x) ^ 2 ∂ν = ∫ x, (hmSeq w k : M → ℝ) x * (hmSeq w k : M → ℝ) x ∂μ := by
      rw [hν]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans ?_
      · show (hmSeq w k : M → ℝ) x ^ 2 = 0
        rw [hmFn_eq_zero_of_notMem (hmSeq w k) hx, zero_pow two_ne_zero]
      · exact integral_congr_ae (Eventually.of_forall fun x ↦ sq _)
    rw [e1, e2]
  have hlim : Tendsto (fun k ↦ ‖(hmSeq w k : HmH10 hμ U)‖ ^ 2) atTop (𝓝 (‖w‖ ^ 2)) :=
    (((continuous_norm.tendsto w).comp (hmSeq_tendsto w))).pow 2
  simp_rw [hnorm] at hsum
  have := tendsto_nhds_unique hlim hsum
  rw [this, integral_add hA2.integrable_sq hu2.integrable_sq]

/-- **Pairing of an `H¹₀` limit with a function smooth on `U`.** For `v ∈ H¹₀(U)` and
`p` smooth on `U` with `|∇p|², (Δp)² ∈ L¹(U)`: `∫_U ⟨∇v, ∇p⟩ = -∫_U v Δp`.  -/
theorem hmPairing [ConnectedSpace M] (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U)
    {v p : M → ℝ} (hv : IsH10Limit (n := n) μ U v)
    (hp : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ p U)
    (hgp : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) p x‖ ^ 2) U μ)
    (hΔp : IntegrableOn (fun x ↦ rlap (𝔼 n) p x ^ 2) U μ) :
    ∫ x in U, ⟪rgrad (E := 𝔼 n) v x, rgrad (E := 𝔼 n) p x⟫ ∂μ =
      -∫ x in U, v x * rlap (𝔼 n) p x ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hvm := hm_aesm_of_isH10Limit hv
  obtain ⟨φ, hφ, hi0, hi1, h0, h1⟩ := hv
  have hφ2 : ∀ k, IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) (φ k) x‖ ^ 2) U μ := fun k ↦
    (integrable_norm_rgrad_sq_of_isTestFnOn hμ (hφ k).1 (hφ k).2.1).integrableOn
  have hv2 : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) v x‖ ^ 2) U μ := by
    refine Integrable.mono' (((hφ2 0).const_mul 2).add ((hi1 0).const_mul 2))
      (aestronglyMeasurable_norm_rgrad_sq v) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := norm_sq_le_of_sub (rgrad (E := 𝔼 n) v y) (rgrad (E := 𝔼 n) (φ 0) y) one_pos
    rw [norm_sub_rev] at this
    simp only [Pi.add_apply]
    linarith
  have hsq0 : IntegrableOn (fun y ↦ φ 0 y ^ 2) U μ := by
    have hc : HasCompactSupport (fun y ↦ φ 0 y ^ 2) :=
      (hφ 0).2.1.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    exact (((hφ 0).1.continuous.pow 2).integrable_of_hasCompactSupport hc).integrableOn
  have hv22 : IntegrableOn (fun y ↦ v y ^ 2) U μ := by
    refine Integrable.mono' ((hsq0.const_mul 2).add ((hi0 0).const_mul 2)) (hvm.pow 2)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (φ 0 y + (φ 0 y - v y)), sq_nonneg (φ 0 y - 2 * (φ 0 y - v y))]
  have hφm : ∀ k, AEStronglyMeasurable (φ k) (μ.restrict U) := fun k ↦
    (hφ k).1.continuous.aestronglyMeasurable
  have hφk2 : ∀ k, IntegrableOn (fun y ↦ φ k y ^ 2) U μ := fun k ↦ by
    have hc : HasCompactSupport (fun y ↦ φ k y ^ 2) :=
      (hφ k).2.1.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    exact (((hφ k).1.continuous.pow 2).integrable_of_hasCompactSupport hc).integrableOn
  -- the measurability of the Laplacian: from its `L²` integrability, a.e.-strongly measurable
  have hΔm : AEStronglyMeasurable (fun x ↦ rlap (𝔼 n) p x) (μ.restrict U) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hU.measurableSet
    exact hm_continuousOn_rlap hU hp
  -- gradient part
  have hG : Tendsto (fun k ↦ ∫ x in U, ⟪rgrad (E := 𝔼 n) (φ k) x, rgrad (E := 𝔼 n) p x⟫ ∂μ -
      ∫ x in U, ⟪rgrad (E := 𝔼 n) v x, rgrad (E := 𝔼 n) p x⟫ ∂μ) atTop (𝓝 0) := by
    refine hm_tendsto_zero_of_young (P := ∫ y in U, ‖rgrad (E := 𝔼 n) p y‖ ^ 2 ∂μ)
      (setIntegral_nonneg hU.measurableSet fun y _ ↦ sq_nonneg _)
      (e := fun k ↦ ∫ y in U, ‖rgrad (E := 𝔼 n) (φ k) y - rgrad (E := 𝔼 n) v y‖ ^ 2 ∂μ) h1
      fun k s hs ↦ ?_
    exact abs_setIntegral_inner_rgrad_sub_le (hφ2 k) hv2 hgp hs
  -- value part
  have hV : Tendsto (fun k ↦ ∫ x in U, φ k x * rlap (𝔼 n) p x ∂μ -
      ∫ x in U, v x * rlap (𝔼 n) p x ∂μ) atTop (𝓝 0) := by
    refine hm_tendsto_zero_of_young (P := ∫ y in U, rlap (𝔼 n) p y ^ 2 ∂μ)
      (setIntegral_nonneg hU.measurableSet fun y _ ↦ sq_nonneg _)
      (e := fun k ↦ ∫ y in U, (φ k y - v y) ^ 2 ∂μ) h0 fun k s hs ↦ ?_
    exact hm_abs_setIntegral_sub_mul_le (hφm k) hvm hΔm (hφk2 k) hv22 hΔp hs
  have hlimG : Tendsto (fun k ↦ ∫ x in U, ⟪rgrad (E := 𝔼 n) (φ k) x, rgrad (E := 𝔼 n) p x⟫ ∂μ) atTop
      (𝓝 (∫ x in U, ⟪rgrad (E := 𝔼 n) v x, rgrad (E := 𝔼 n) p x⟫ ∂μ)) := by
    simpa using hG.add_const (∫ x in U, ⟪rgrad (E := 𝔼 n) v x, rgrad (E := 𝔼 n) p x⟫ ∂μ)
  have hlimV : Tendsto (fun k ↦ -∫ x in U, φ k x * rlap (𝔼 n) p x ∂μ) atTop
      (𝓝 (-∫ x in U, v x * rlap (𝔼 n) p x ∂μ)) := by
    have := (hV.add_const (∫ x in U, v x * rlap (𝔼 n) p x ∂μ)).neg
    simpa using this
  refine tendsto_nhds_unique hlimG (hlimV.congr fun k ↦ ?_)
  exact (hm_green_test hμ hU (hφ k) hp).symm

end RicciGeometry
