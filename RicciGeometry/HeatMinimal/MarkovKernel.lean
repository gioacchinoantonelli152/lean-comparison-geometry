module

public import RicciGeometry.HeatMinimal.Markov
public import RicciGeometry.HeatMinimal.DirichletKernelBound

/-!
# Positivity and mass bound of the Dirichlet heat kernel

From `hmSG_nonneg` and `hmSG_le_one` (file `Markov.lean`):

* `hmKer_nonneg_ae`: the kernel vector `k^s_x` is a.e. nonnegative (`⟪k^s_x, g⟫ = (P_s g)~(x) ≥ 0`
  for `g ≥ 0`, tested against the negative part of `k^s_x`);
* `hmHeatKer_nonneg`: `p_U(x,y,t) = ⟪k^{t/2}_x, k^{t/2}_y⟫ ≥ 0`;
* `hmHeatKer_integrableOn`, `hmHeatKer_mass_le`: `∫_U p_U(x,y,t) dx = ⟪k^t_y, 1⟫ = (P_t 1)~(y) ≤ 1`
  (`U` has finite measure since its closure is compact).

All results need `[ConnectedSpace M]` (as ruled by the author).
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
  {hμ : IsRiemannianVolume n M μ} {U : Set M}

section Helpers

variable [SigmaCompactSpace M]

/-- A function continuous on `U` that is a.e. nonnegative on `U` is nonnegative on `U`. -/
theorem hm_nonneg_on_of_ae (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) {f : M → ℝ}
    (hf : ContinuousOn f U) (h : 0 ≤ᵐ[μ.restrict U] f) : ∀ x ∈ U, 0 ≤ f x := fun x hx ↦ by
  have := hm_eqOn_of_ae hμ hU hf
    ((continuous_id.max continuous_const).comp_continuousOn hf : ContinuousOn (fun y ↦ max (f y) 0) U)
    (h.mono fun y hy ↦ (max_eq_left hy).symm) hx
  rw [this]; exact le_max_right _ _

/-- A function continuous on `U` that is a.e. `≤ 1` on `U` is `≤ 1` on `U`. -/
theorem hm_le_one_on_of_ae (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) {f : M → ℝ}
    (hf : ContinuousOn f U) (h : f ≤ᵐ[μ.restrict U] 1) : ∀ x ∈ U, f x ≤ 1 := fun x hx ↦ by
  have := hm_eqOn_of_ae hμ hU hf
    ((continuous_id.min continuous_const).comp_continuousOn hf : ContinuousOn (fun y ↦ min (f y) 1) U)
    (h.mono fun y hy ↦ (min_eq_left hy).symm) hx
  rw [this]; exact min_le_right _ _

end Helpers

section Kernel

variable [ConnectedSpace M] [SigmaCompactSpace M] {hU : IsOpen U}

/-- `(P_s g)~ ≥ 0` on `U` for `g ≥ 0`. -/
theorem hmSGRep_nonneg (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (g : HmL2 μ U)
    (hg : 0 ≤ᵐ[μ.restrict U] ⇑g) {x : M} (hx : x ∈ U) : 0 ≤ hmSGRep E s g x := by
  obtain ⟨hs1, hs2⟩ := hmSGRep_spec E hs g
  refine hm_nonneg_on_of_ae hμ hU hs1.continuousOn ?_ x hx
  filter_upwards [hs2, hmSG_nonneg E g hg hs.le] with y h2 h1
  rw [h2]; exact h1

/-- `(P_s g)~ ≤ 1` on `U` for `g ≤ 1`. -/
theorem hmSGRep_le_one (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) (g : HmL2 μ U)
    (hg : ⇑g ≤ᵐ[μ.restrict U] 1) {x : M} (hx : x ∈ U) : hmSGRep E s g x ≤ 1 := by
  obtain ⟨hs1, hs2⟩ := hmSGRep_spec E hs g
  refine hm_le_one_on_of_ae hμ hU hs1.continuousOn ?_ x hx
  filter_upwards [hs2, hmSG_le_one E g hg hs.le] with y h2 h1
  rw [h2]; exact h1

/-- **The kernel vector `k^s_x` is a.e. nonnegative.** Test `⟪k^s_x, g⟫ = (P_s g)~(x) ≥ 0` against the
negative part `g = max (-k) 0 ≥ 0`: this gives `-‖g‖² ≥ 0`. -/
theorem hmKer_nonneg_ae (E : HmEig hμ hU) {s : ℝ} (hs : 0 < s) {x : M} (hx : x ∈ U) :
    0 ≤ᵐ[μ.restrict U] ⇑(hmKer E s x) := by
  set k := hmKer E s x with hk
  have hlip : LipschitzWith 1 (fun r : ℝ ↦ max (-r) 0) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    refine (abs_max_sub_max_le_abs (-a) (-b) 0).trans (le_of_eq ?_)
    rw [← abs_neg]; congr 1; ring
  set N : HmL2 μ U := hlip.compLp (by simp) k with hN
  have hNae : N =ᵐ[μ.restrict U] fun a ↦ max (-k a) 0 := LipschitzWith.coeFn_compLp _ _ k
  have hNnn : 0 ≤ᵐ[μ.restrict U] ⇑N := hNae.mono fun a ha ↦ by
    show (0 : ℝ) ≤ N a
    rw [ha]; exact le_max_right _ _
  have h1 : 0 ≤ ⟪k, N⟫ := by
    rw [hk, hmKer_inner E hs hx]
    exact hmSGRep_nonneg E hs N hNnn hx
  have h2 : ⟪k, N⟫ = -‖N‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hNae] with a ha
    rw [Real.inner_apply, Real.inner_apply, ha]
    rcases le_total 0 (k a) with h | h
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith)]; ring
  have h3 : N = 0 := by
    have : ‖N‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg N])
  filter_upwards [hNae, Lp.coeFn_zero ℝ 2 (μ.restrict U)] with a ha h0
  have : max (-k a) 0 = 0 := by rw [← ha, h3]; exact h0
  show (0 : ℝ) ≤ k a
  have := le_max_left (-k a) 0
  linarith

end Kernel

section Final

/-- **Positivity of the Dirichlet heat kernel**: `p_U(x,y,t) ≥ 0` for all `x, y, t`. -/
theorem hmHeatKer_nonneg [ConnectedSpace M] [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (x y : M) (t : ℝ) : 0 ≤ hmHeatKer hμ U x y t := by
  by_cases h : x ∈ U ∧ y ∈ U ∧ 0 < t
  · obtain ⟨hx, hy, ht⟩ := h
    have ht2 : 0 < t / 2 := by linarith
    rw [hmHeatKer_eq hUc (hmEigOf hμ hU hUc), hmHeatKerE, L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hmKer_nonneg_ae (hmEigOf hμ hU hUc) ht2 hx,
      hmKer_nonneg_ae (hmEigOf hμ hU hUc) ht2 hy] with a h1 h2
    rw [Real.inner_apply]
    exact mul_nonneg h1 h2
  · rw [hmHeatKer_eq_zero hμ h]

/-- `U` has finite measure when `closure U` is compact. -/
theorem hm_isFiniteMeasure_restrict (hμ : IsRiemannianVolume n M μ) (hUc : IsCompact (closure U)) :
    IsFiniteMeasure (μ.restrict U) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono subset_closure) hUc.measure_lt_top

/-- **Integrability of the Dirichlet heat kernel** in `x`, on `U`. -/
theorem hmHeatKer_integrableOn [ConnectedSpace M] [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (y : M) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x ↦ hmHeatKer hμ U x y t) U μ := by
  have := hm_isFiniteMeasure_restrict hμ hUc
  by_cases hy : y ∈ U
  · have E := hmEigOf hμ hU hUc
    rw [hmHeatKer_eq hUc E]
    exact ((Lp.memLp (hmKer E t y)).integrable one_le_two).congr
      (hmHeatKerE_ae E ht y).symm
  · have : (fun x ↦ hmHeatKer hμ U x y t) = fun _ ↦ 0 :=
      funext fun x ↦ hmHeatKer_eq_zero hμ fun h ↦ hy h.2.1
    rw [this]; exact integrable_zero _ _ _

/-- **Mass bound**: `∫_U p_U(x,y,t) dx ≤ 1` for `t > 0`. -/
theorem hmHeatKer_mass_le [ConnectedSpace M] [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (y : M) {t : ℝ} (ht : 0 < t) :
    ∫ x in U, hmHeatKer hμ U x y t ∂μ ≤ 1 := by
  have := hm_isFiniteMeasure_restrict hμ hUc
  by_cases hy : y ∈ U
  · set E := hmEigOf hμ hU hUc
    set c : HmL2 μ U := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) with hc
    have hcae : c =ᵐ[μ.restrict U] fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp _
    have h1 : ⟪hmKer E t y, c⟫ = ∫ x in U, hmHeatKer hμ U x y t ∂μ := by
      rw [L2.inner_def, hmHeatKer_eq hUc E]
      refine integral_congr_ae ?_
      filter_upwards [hcae, hmHeatKerE_ae E ht y] with a h1 h2
      rw [Real.inner_apply, h1, ← h2, mul_one]
    rw [← h1, hmKer_inner E ht hy]
    exact hmSGRep_le_one E ht c (hcae.mono fun a ha ↦ ha.le) hy
  · have : (fun x ↦ hmHeatKer hμ U x y t) = fun _ ↦ 0 :=
      funext fun x ↦ hmHeatKer_eq_zero hμ fun h ↦ hy h.2.1
    rw [this]; simp

end Final

end RicciGeometry
