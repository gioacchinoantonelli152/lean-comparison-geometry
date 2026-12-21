module

public import IntermediateCurvature.PDE.ChartTransfer3
public import IntermediateCurvature.PDE.SobolevL2
public import IntermediateCurvature.PDE.Regularity

/-!
# `L²` limits of component sequences

Euclidean part.  For smooth functions `b_k j` on an open set `T ⊇ closedBall c r`, `L²`-Cauchy on the
closed ball together with their gradients, `lreg_limit` extracts a subsequence converging in
`L²(closedBall c r)` to `u j` with gradient limits `G j`, and `G j` is the weak gradient of `u j`
on the open ball (the argument of IC `IsClosedPoissonSeq.chart_weak`, with the chart replaced by the
identity).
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

theorem lreg_memLp_mono {E : Type*} [NormedAddCommGroup E] {f : V → E} {K B : Set V}
    (h : K ⊆ B) (hf : MemLp f 2 (volume.restrict B)) : MemLp f 2 (volume.restrict K) :=
  hf.mono_measure (Measure.restrict_mono h le_rfl)

theorem lreg_tendsto_mono {E : Type*} [NormedAddCommGroup E] {f : ℕ → V → E} {g : V → E}
    {K B : Set V} (h : K ⊆ B)
    (hf : Tendsto (fun k ↦ eLpNorm (f k - g) 2 (volume.restrict B)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (f k - g) 2 (volume.restrict K)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ ↦ zero_le)
    fun k ↦ eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)

theorem lreg_memLpLoc_ball {E : Type*} [NormedAddCommGroup E] {f : V → E} {c : V} {r : ℝ}
    (hf : MemLp f 2 (volume.restrict (closedBall c r))) : MemLpLoc (ball c r) 2 f :=
  fun _ hK _ ↦ lreg_memLp_mono (hK.trans ball_subset_closedBall) hf

section Limit

variable {ι : Type*} [Fintype ι]

/-- **Extraction of an `L²`-limit with weak gradient.** -/
theorem lreg_limit {T : Set V} (hT : IsOpen T) {c : V} {r : ℝ} (hBT : closedBall c r ⊆ T)
    {b : ℕ → ι → V → ℝ} (hb : ∀ k j, ContDiffOn ℝ ∞ (b k j) T)
    (hcau : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, ∀ j,
      ∫ y in closedBall c r, ‖b k j y - b l j y‖ ^ 2 < ε ∧
      ∫ y in closedBall c r, ‖gradient (b k j) y - gradient (b l j) y‖ ^ 2 < ε) :
    ∃ (φ : ℕ → ℕ) (u : ι → V → ℝ) (G : ι → V → V), StrictMono φ ∧
      (∀ j, HasWeakGradOn (ball c r) (u j) (G j)) ∧
      (∀ j, MemLp (u j) 2 (volume.restrict (closedBall c r))) ∧
      (∀ j, MemLp (G j) 2 (volume.restrict (closedBall c r))) ∧
      (∀ j, Tendsto (fun k ↦ eLpNorm (b (φ k) j - u j) 2 (volume.restrict (closedBall c r)))
        atTop (𝓝 0)) ∧
      (∀ j, Tendsto (fun k ↦ eLpNorm (gradient (b (φ k) j) - G j) 2
        (volume.restrict (closedBall c r))) atTop (𝓝 0)) := by
  set B := closedBall c r with hBdef
  have hB : IsCompact B := isCompact_closedBall c r
  have hBm : MeasurableSet B := hB.measurableSet
  have hex : ∀ m : ℕ, ∀ᶠ k in atTop, ∀ k' ≥ k, ∀ l ≥ k, ∀ j,
      ∫ y in B, ‖b k' j y - b l j y‖ ^ 2 < (1 / 4 : ℝ) ^ m ∧
      ∫ y in B, ‖gradient (b k' j) y - gradient (b l j) y‖ ^ 2 < (1 / 4 : ℝ) ^ m := by
    intro m
    obtain ⟨N, hN⟩ := hcau ((1 / 4 : ℝ) ^ m) (by positivity)
    exact eventually_atTop.2 ⟨N, fun k hk k' hk' l hl ↦ hN k' (hk.trans hk') l (hk.trans hl)⟩
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_eventually hex
  have fast : ∀ N k l, N ≤ k → N ≤ l → ∀ j,
      ∫ y in B, ‖b (φ k) j y - b (φ l) j y‖ ^ 2 ≤ 1 * (1 / 4 : ℝ) ^ N ∧
      ∫ y in B, ‖gradient (b (φ k) j) y - gradient (b (φ l) j) y‖ ^ 2 ≤ 1 * (1 / 4 : ℝ) ^ N := by
    intro N k l hk hl j
    have h := hφP N (φ k) (hφ.monotone hk) (φ l) (hφ.monotone hl) j
    exact ⟨by rw [one_mul]; exact h.1.le, by rw [one_mul]; exact h.2.le⟩
  have hgradT : ∀ k j, ContinuousOn (gradient (b k j)) T := fun k j ↦
    continuousOn_gradient hT ((hb k j).of_le (by simp))
  have hval : ∀ j, _ := fun j ↦ limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict B)
    (f := fun k ↦ b (φ k) j) (a := 1)
    (fun k ↦ ((hb _ j).continuousOn.mono hBT).aestronglyMeasurable hBm) (by norm_num)
    (fun k l ↦ (((hb _ j).continuousOn.sub (hb _ j).continuousOn).mono hBT).norm.pow 2
      |>.integrableOn_compact hB)
    (fun N k l hk hl ↦ (fast N k l hk hl j).1)
  have hgrad : ∀ j, _ := fun j ↦ limUnder_ae_and_tendsto_eLpNorm (μ := volume.restrict B)
    (f := fun k ↦ gradient (b (φ k) j)) (a := 1)
    (fun k ↦ ((hgradT _ j).mono hBT).aestronglyMeasurable hBm) (by norm_num)
    (fun k l ↦ (((hgradT _ j).sub (hgradT _ j)).mono hBT).norm.pow 2 |>.integrableOn_compact hB)
    (fun N k l hk hl ↦ (fast N k l hk hl j).2)
  have hmemv : ∀ k j, MemLp (b (φ k) j) 2 (volume.restrict B) := fun k j ↦
    memLp_two_of_continuousOn hB ((hb _ j).continuousOn.mono hBT)
  have hmemg : ∀ k j, MemLp (gradient (b (φ k) j)) 2 (volume.restrict B) := fun k j ↦
    memLp_two_of_continuousOn hB ((hgradT _ j).mono hBT)
  set u : ι → V → ℝ := fun j y ↦ limUnder atTop fun k ↦ b (φ k) j y with hu
  set G : ι → V → V := fun j y ↦ limUnder atTop fun k ↦ gradient (b (φ k) j) y with hG
  have hmu : ∀ j, MemLp (u j) 2 (volume.restrict B) := fun j ↦
    memLp_of_tendsto_eLpNorm (hmemv · j)
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmemv k j).aestronglyMeasurable)
        (hval j).1) (hval j).2
  have hmG : ∀ j, MemLp (G j) 2 (volume.restrict B) := fun j ↦
    memLp_of_tendsto_eLpNorm (hmemg · j)
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmemg k j).aestronglyMeasurable)
        (hgrad j).1) (hgrad j).2
  refine ⟨φ, u, G, hφ, fun j ↦ ?_, hmu, hmG, fun j ↦ (hval j).2, fun j ↦ (hgrad j).2⟩
  have hΩo : IsOpen (ball c r) := isOpen_ball
  have hΩT : ball c r ⊆ T := ball_subset_closedBall.trans hBT
  have hu2 : MemLpLoc (ball c r) 2 (u j) := lreg_memLpLoc_ball (hmu j)
  have hG2 : MemLpLoc (ball c r) 2 (G j) := lreg_memLpLoc_ball (hmG j)
  refine fun v ↦ ⟨(hu2.mono_exponent (by norm_num)).locallyIntegrableOn hΩo,
    ((hG2.inner_const v).mono_exponent (by norm_num)).locallyIntegrableOn hΩo, fun ψ hψ ↦ ?_⟩
  set K := tsupport ψ with hKdef
  have hK : IsCompact K := hψ.2.1
  have hKΩ : K ⊆ ball c r := hψ.2.2
  have hKB : K ⊆ B := hKΩ.trans ball_subset_closedBall
  set θ₁ : V → ℝ := fun y ↦ fderiv ℝ ψ y v with hθ₁
  set θ₂ : V → V := fun y ↦ ψ y • v with hθ₂
  have hθ₁c : Continuous θ₁ := (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hθ₂c : Continuous θ₂ := hψ.1.continuous.smul continuous_const
  have hθ₁K : tsupport θ₁ ⊆ K := tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
    simp [hθ₁, (notMem_tsupport_iff_eventuallyEq.mp hy).fderiv_eq]
  have hθ₂K : tsupport θ₂ ⊆ K := tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
    simp [hθ₂, image_eq_zero_of_notMem_tsupport hy]
  have hL : ∀ w : V → ℝ, ∫ y, w y * fderiv ℝ ψ y v = ∫ y, ⟪w y, θ₁ y⟫ := fun w ↦ by
    simp_rw [real_inner_eq_mul]
    rfl
  have hR : ∀ H : V → V, ∫ y, ⟪H y, v⟫ * ψ y = ∫ y, ⟪H y, θ₂ y⟫ := fun H ↦ by
    simp_rw [hθ₂, inner_smul_right, mul_comm]
  have hk : ∀ k, ∫ y, ⟪b (φ k) j y, θ₁ y⟫ = -∫ y, ⟪gradient (b (φ k) j) y, θ₂ y⟫ := fun k ↦ by
    rw [← hL, ← hR, integral_mul_fderiv_of_contDiffOn hT
      ((hb _ j).of_le (by simp)) (hψ.mono hΩT) v]
    simp_rw [inner_gradient_apply']
  have hlim1 := tendsto_integral_inner_of_tsupport hK
    (fun k ↦ lreg_memLp_mono hKB (hmemv k j)) (lreg_memLp_mono hKB (hmu j)) hθ₁c hθ₁K
    (lreg_tendsto_mono hKB (hval j).2)
  have hlim2 := (tendsto_integral_inner_of_tsupport hK
    (fun k ↦ lreg_memLp_mono hKB (hmemg k j)) (lreg_memLp_mono hKB (hmG j)) hθ₂c hθ₂K
    (lreg_tendsto_mono hKB (hgrad j).2)).neg
  simp_rw [← hk] at hlim2
  rw [hL, hR]
  exact tendsto_nhds_unique hlim1 hlim2

end Limit

end RicciGeometry
