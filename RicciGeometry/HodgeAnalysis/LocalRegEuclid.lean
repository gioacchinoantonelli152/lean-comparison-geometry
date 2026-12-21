module

public import RicciGeometry.HodgeAnalysis.LocalRegEq

/-!
# The Euclidean chart regularity theorem

`lreg_chart_regularity`: let `b_k j` be smooth functions on an open set `T ⊇ closedBall c r`,
`L²`-Cauchy together with their gradients on the closed ball, satisfying the chart weak system
`lregInt (b_k) j ψ → ∫ z_j ψ` (all `ψ` test functions on the open ball, symmetric elliptic principal
part `A`, smooth coefficients `B, C, c, z`).  Then each `b_k j` converges in `L²(ball c r)` to a
function `ũ_j` that is smooth on `ball c r`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem lreg_integral_norm_sq_eq {μ : Measure V} {f : V → ℝ} (hf : MemLp f 2 μ) :
    ∫ y, ‖f y‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h := hf.eLpNorm_eq_integral_rpow_norm (p := 2) (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat] at h
  have hnn : 0 ≤ ∫ y, ‖f y‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun y ↦ by positivity
  rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
    ← Real.rpow_mul hnn]
  norm_num

section Main

variable {ι : Type*} [Fintype ι] {T : Set V} {c : V} {r : ℝ} {A : V → V →L[ℝ] V}
  {Bc Cc : ι → ι → V → V} {cc : ι → ι → V → ℝ} {zz : ι → V → ℝ}

/-- **Chart regularity (Euclidean form).** -/
theorem lreg_chart_regularity {ι' : Type*} [Fintype ι'] (e : OrthonormalBasis ι' ℝ V)
    (hT : IsOpen T) (hBT : closedBall c r ⊆ T)
    (hA : ContDiffOn ℝ ∞ A T) (hAsymm : ∀ y ∈ T, ∀ a a' : V, ⟪A y a, a'⟫ = ⟪a, A y a'⟫)
    (hell : ∀ K ⊆ T, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    (hB : ∀ j K, ContDiffOn ℝ ∞ (Bc j K) T) (hC : ∀ j K, ContDiffOn ℝ ∞ (Cc j K) T)
    (hcc : ∀ j K, ContDiffOn ℝ ∞ (cc j K) T) (hzz : ∀ j, ContDiffOn ℝ ∞ (zz j) T)
    {b : ℕ → ι → V → ℝ} (hb : ∀ k j, ContDiffOn ℝ ∞ (b k j) T)
    (hcau : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, ∀ j,
      ∫ y in closedBall c r, ‖b k j y - b l j y‖ ^ 2 < ε ∧
      ∫ y in closedBall c r, ‖gradient (b k j) y - gradient (b l j) y‖ ^ 2 < ε)
    (hlim : ∀ j ψ, IsTestFunctionOn (ball c r) ψ →
      Tendsto (fun k ↦ (∫ y, lregInt A Bc Cc cc (b k) j ψ y) - ∫ y, zz j y * ψ y) atTop (𝓝 0))
    (j : ι) :
    ∃ ũ : V → ℝ, ContDiffOn ℝ ∞ ũ (ball c r) ∧
      (∀ k, IntegrableOn (fun y ↦ (b k j y - ũ y) ^ 2) (ball c r)) ∧
      Tendsto (fun k ↦ ∫ y in ball c r, (b k j y - ũ y) ^ 2) atTop (𝓝 0) := by
  obtain ⟨φ, u, G, hφ, hweak, hmu, hmG, hconvu, hconvG⟩ := lreg_limit hT hBT hb hcau
  have hΩT : ball c r ⊆ T := ball_subset_closedBall.trans hBT
  have hsys := lreg_exists_smooth_of_system (Ω := ball c r) (A := A) (u := u) (G := G)
    (b := fun j K x ↦ Cc j K x - Bc j K x)
    (d := fun j K x ↦ cc j K x - lregDiv e (Cc j K) x) (z := fun j x ↦ -zz j x)
    isOpen_ball (hA.mono hΩT) (fun K hK hc ↦ hell K (hK.trans hΩT) hc) hweak
    (fun i ↦ lreg_memLpLoc_ball (hmu i)) (fun i ↦ lreg_memLpLoc_ball (hmG i))
    (fun i K ↦ ((hC i K).sub (hB i K)).mono hΩT)
    (fun i K ↦ ((hcc i K).sub (contDiffOn_lregDiv e hT (hC i K))).mono hΩT)
    (fun i ↦ (hzz i).neg.mono hΩT)
    (fun i ψ hψ ↦ lreg_limit_equation e hT hBT hA hAsymm hB hC hcc hzz hb hφ hweak hmu hmG hconvu
      hconvG hlim i hψ) j
  obtain ⟨ũ, hũ, hae⟩ := hsys
  refine ⟨ũ, hũ, ?_⟩
  set Ω := ball c r with hΩdef
  set B := closedBall c r with hBdef
  have hBc : IsCompact B := isCompact_closedBall c r
  have hΩB : Ω ⊆ B := ball_subset_closedBall
  have hae' : u j =ᵐ[volume.restrict Ω] ũ := by
    refine (ae_restrict_iff' isOpen_ball.measurableSet).2 ?_
    filter_upwards [hae] with x hx hxΩ using (hx hxΩ).symm
  have hmũ : MemLp ũ 2 (volume.restrict Ω) :=
    ((hmu j).mono_measure (Measure.restrict_mono hΩB le_rfl)).ae_eq hae'
  have hmb : ∀ k, MemLp (b k j) 2 (volume.restrict Ω) := fun k ↦
    (memLp_two_of_continuousOn hBc ((hb k j).continuousOn.mono hBT)).mono_measure
      (Measure.restrict_mono hΩB le_rfl)
  -- the subsequence converges in `L²(Ω)` to `ũ`
  have hg : Tendsto (fun m ↦ ∫ y in Ω, ‖b (φ m) j y - ũ y‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ eLpNorm (b (φ m) j - ũ) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconvu j)
        (fun _ ↦ zero_le) fun m ↦ ?_
      calc eLpNorm (b (φ m) j - ũ) 2 (volume.restrict Ω)
          = eLpNorm (b (φ m) j - u j) 2 (volume.restrict Ω) :=
            eLpNorm_congr_ae (by filter_upwards [hae'] with x hx; simp [hx])
        _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hΩB le_rfl)
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    have h3 := (h2.pow 2)
    simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h3
    refine h3.congr fun m ↦ ?_
    simp only [comp_apply]
    exact (lreg_integral_norm_sq_eq ((hmb (φ m)).sub hmũ)).symm
  refine ⟨fun k ↦ ((hmb k).sub hmũ).integrable_sq, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hcau (ε / 5) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hg (ε / 5) (by positivity)
  set m := max N M with hm
  have hmM : M ≤ m := le_max_right _ _
  have hmN : N ≤ m := le_max_left _ _
  have hφm : N ≤ φ m := hmN.trans (hφ.id_le m)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hintB : ∀ k l, IntegrableOn (fun y ↦ ‖b k j y - b l j y‖ ^ 2) B := fun k l ↦
    (((hb k j).continuousOn.sub (hb l j).continuousOn).mono hBT).norm.pow 2
      |>.integrableOn_compact hBc
  set l := φ m with hl
  have hI : ∫ y in Ω, (b k j y - b l j y) ^ 2 ≤ ε / 5 := by
    have h1 := (hN k hk l hφm j).1
    have h2 : ∫ y in Ω, ‖b k j y - b l j y‖ ^ 2 ≤ ∫ y in B, ‖b k j y - b l j y‖ ^ 2 :=
      setIntegral_mono_set (hintB k l) (Eventually.of_forall fun y ↦ by positivity)
        (Eventually.of_forall fun x hx ↦ hΩB hx)
    simp only [Real.norm_eq_abs, sq_abs] at h1 h2
    linarith
  have hg' : ∫ y in Ω, (b l j y - ũ y) ^ 2 < ε / 5 := by
    have := hM m hmM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y ↦ by positivity)] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    exact this
  have hi1 : Integrable (fun y ↦ (b k j y - ũ y) ^ 2) (volume.restrict Ω) :=
    ((hmb k).sub hmũ).integrable_sq
  have hi2 : Integrable (fun y ↦ (b k j y - b l j y) ^ 2) (volume.restrict Ω) :=
    ((hmb k).sub (hmb l)).integrable_sq
  have hi3 : Integrable (fun y ↦ (b l j y - ũ y) ^ 2) (volume.restrict Ω) :=
    ((hmb l).sub hmũ).integrable_sq
  have hmono : ∫ y in Ω, (b k j y - ũ y) ^ 2 ≤
      ∫ y in Ω, (2 * (b k j y - b l j y) ^ 2 + 2 * (b l j y - ũ y) ^ 2) :=
    integral_mono hi1 ((hi2.const_mul 2).add (hi3.const_mul 2)) fun y ↦ by
      nlinarith [sq_nonneg (b k j y - b l j y - (b l j y - ũ y))]
  rw [integral_add (hi2.const_mul 2) (hi3.const_mul 2), integral_const_mul,
    integral_const_mul] at hmono
  rw [abs_of_nonneg (integral_nonneg fun y ↦ by positivity)]
  linarith

end Main

end RicciGeometry
