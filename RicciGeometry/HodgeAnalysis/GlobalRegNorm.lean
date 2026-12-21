module

public import RicciGeometry.HodgeAnalysis.GlobalRegForm
public import RicciGeometry.HodgeAnalysis.GlobalRegAlg
public import IntermediateCurvature.PDE.ChartTransfer2

/-!
# `L²` norm of a chart-supported form by its frame components

`gr_integral_le_chart`: for a closed ball `K = closedBall c ρ` in the chart target at `x₀` there is
`C > 0` with `∫_M ⟪w, w⟫ dμ ≤ C ∑_K' ∫_K (chartComp x₀ K' w)²` for all smooth forms `w` vanishing off
`Ψ(K)` (the Gram density `√det g` is bounded on `K`).  `gr_piece_le` applies it to the pieces
`grW P i u γ`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

open IntermediateCurvature (IsRiemannianVolume chartGram)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

theorem gr_integral_le_chart (hμ : IsRiemannianVolume n M μ) (x₀ : M) {c : 𝔼 n} {ρ : ℝ}
    (hK : closedBall c ρ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Form (𝔼 n) M q, IsSmoothForm w →
      (∀ z, z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm '' closedBall c ρ → w z = 0) →
      ∫ z, formInner (w z) (w z) ∂μ ≤
        C * ∫ y in closedBall c ρ, ∑ K : Set.powersetCard (Fin n) q, (chartComp x₀ K w y) ^ 2 := by
  have hKc := isCompact_closedBall c ρ
  have hdens : ContinuousOn (fun y ↦ √(chartGram x₀ y).det) (closedBall c ρ) :=
    (IntermediateCurvature.contDiffOn_sqrt_det_chartGram (M := M) x₀).continuousOn.mono hK
  obtain ⟨C₀, hC₀⟩ := hKc.exists_bound_of_continuousOn hdens
  refine ⟨max C₀ 1, lt_max_of_lt_right one_pos, fun w hw h0 ↦ ?_⟩
  have hF : Continuous fun z ↦ formInner (w z) (w z) := continuous_formInner hw hw
  have hΨ : ContinuousOn (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (closedBall c ρ) :=
    (continuousOn_extChartAt_symm x₀).mono hK
  have hsrc : ∀ z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, formInner (w z) (w z) = 0 := by
    intro z hz
    refine formInner_self_eq_zero.2 (h0 z fun h ↦ hz ?_)
    obtain ⟨y, hy, rfl⟩ := h
    exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target (hK hy)
  have hsum : ∀ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
      formInner (w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) =
        ∑ K : Set.powersetCard (Fin n) q, (chartComp x₀ K w y) ^ 2 := by
    intro y hy
    rw [formInner_eq_sum_orthoFrame x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy)]
    rfl
  have hSc : ContinuousOn (fun y ↦ ∑ K : Set.powersetCard (Fin n) q, (chartComp x₀ K w y) ^ 2)
      (closedBall c ρ) :=
    continuousOn_finsetSum _ fun K _ ↦
      ((contDiffOn_chartComp x₀ K w hw).continuousOn.mono hK).pow 2
  rw [IntermediateCurvature.integral_eq_chart hμ x₀ hF.measurable hsrc,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_extChartAt_target x₀).measurableSet hK
      (fun y hy ↦ ?_)]
  · rw [← integral_const_mul]
    have hcong : ∫ y in closedBall c ρ, √(chartGram x₀ y).det *
          formInner (w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
            (w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) =
        ∫ y in closedBall c ρ, √(chartGram x₀ y).det *
          ∑ K : Set.powersetCard (Fin n) q, (chartComp x₀ K w y) ^ 2 :=
      setIntegral_congr_fun isClosed_closedBall.measurableSet fun y hy ↦ by
        rw [hsum y (hK hy)]
    rw [hcong]
    refine setIntegral_mono_on ?_ ?_ isClosed_closedBall.measurableSet fun y hy ↦ ?_
    · exact (hdens.mul hSc).integrableOn_compact hKc
    · exact (continuousOn_const.mul hSc).integrableOn_compact hKc
    · have h1 : √(chartGram x₀ y).det ≤ max C₀ 1 :=
        (le_abs_self _).trans ((by simpa using hC₀ y hy : |√(chartGram x₀ y).det| ≤ C₀).trans
          (le_max_left _ _))
      exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun K _ ↦ sq_nonneg _)
  · have hyK : y ∉ closedBall c ρ := hy.2
    have : w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = 0 := by
      refine h0 _ fun h ↦ hyK ?_
      obtain ⟨y', hy', hyy⟩ := h
      have := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm.injOn (hK hy') hy.1 hyy
      exact this ▸ hy'
    rw [this, formInner_self_eq_zero.2 rfl, mul_zero]

variable (P : ChartPOU n M) (i : Fin P.N) {q : ℕ}
  (u : Set.powersetCard (Fin n) q → (𝔼 n) → ℝ)

/-- **The `L²` norm of a piece is controlled by the `L²(ball)` distance of the components.** -/
theorem gr_piece_le (hμ : IsRiemannianVolume n M μ)
    (hB : ball (P.ctr i) (2 * P.rad i) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : Form (𝔼 n) M q, IsSmoothForm γ →
      (∀ K, ContDiffOn ℝ ∞ (u K) (ball (P.ctr i) (2 * P.rad i))) →
      (∀ K, IntegrableOn (fun y ↦ (chartComp (P.pt i) K γ y - u K y) ^ 2)
        (ball (P.ctr i) (2 * P.rad i))) →
      ∫ z, formInner (grW P i u γ z) (grW P i u γ z) ∂μ ≤
        C * ∑ K : Set.powersetCard (Fin n) q,
          ∫ y in ball (P.ctr i) (2 * P.rad i), (chartComp (P.pt i) K γ y - u K y) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := gr_integral_le_chart hμ (P.pt i) (P.closedBall_subset i) q
  refine ⟨C, hC0, fun γ hγ hu hint ↦ ?_⟩
  have hw := isSmoothForm_grW P i u hγ hB hu
  refine (hC _ hw fun z hz ↦ grW_eq_zero P i u γ hB hz).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC0.le
  have hKc := isCompact_closedBall (P.ctr i) (P.rad i)
  have hsub : closedBall (P.ctr i) (P.rad i) ⊆ ball (P.ctr i) (2 * P.rad i) :=
    closedBall_subset_ball (by linarith [P.rad_pos i])
  have hSc : ContinuousOn (fun y ↦ ∑ K : Set.powersetCard (Fin n) q,
      (chartComp (P.pt i) K (grW P i u γ) y) ^ 2) (closedBall (P.ctr i) (P.rad i)) :=
    continuousOn_finsetSum _ fun K _ ↦
      ((contDiffOn_chartComp (P.pt i) K _ hw).continuousOn.mono (P.closedBall_subset i)).pow 2
  have hgi : ∀ K : Set.powersetCard (Fin n) q, IntegrableOn
      (fun y ↦ (chartComp (P.pt i) K γ y - u K y) ^ 2) (closedBall (P.ctr i) (P.rad i)) :=
    fun K ↦ (hint K).mono_set hsub
  calc ∫ y in closedBall (P.ctr i) (P.rad i), ∑ K : Set.powersetCard (Fin n) q,
        (chartComp (P.pt i) K (grW P i u γ) y) ^ 2
      ≤ ∫ y in closedBall (P.ctr i) (P.rad i), ∑ K : Set.powersetCard (Fin n) q,
          (chartComp (P.pt i) K γ y - u K y) ^ 2 := by
        refine setIntegral_mono_on (hSc.integrableOn_compact hKc)
          (integrable_finsetSum _ fun K _ ↦ hgi K) isClosed_closedBall.measurableSet
          fun y hy ↦ Finset.sum_le_sum fun K _ ↦
            chartComp_grW_sq_le P i u K γ (hsub hy) hB
    _ = ∑ K : Set.powersetCard (Fin n) q,
          ∫ y in closedBall (P.ctr i) (P.rad i), (chartComp (P.pt i) K γ y - u K y) ^ 2 :=
        integral_finsetSum _ fun K _ ↦ hgi K
    _ ≤ _ := by
        refine Finset.sum_le_sum fun K _ ↦ setIntegral_mono_set (hint K)
          (Eventually.of_forall fun y ↦ sq_nonneg _) (Eventually.of_forall hsub)

end RicciGeometry
