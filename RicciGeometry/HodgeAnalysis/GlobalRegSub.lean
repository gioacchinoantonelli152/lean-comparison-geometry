module

public import RicciGeometry.HodgeAnalysis.GlobalRegMain

/-!
# Subsequence version of the chart-local conclusion

`gr_comp_sq_le`: `∫_{closedBall} (b_K)² ≤ C ∫_M ⟪w, w⟫` for smooth forms `w`.  Consequently an
`L²`-Cauchy sequence whose frame components converge in `L²(ball)` along a subsequence converges along
the full sequence (`localRegConclusion_of_subseq`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume chartGram)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

theorem gr_comp_sq_le (hμ : IsRiemannianVolume n M μ) (x₀ : M) {c : 𝔼 n} {ρ : ℝ}
    (hK : closedBall c ρ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Form (𝔼 n) M q, IsSmoothForm w →
      ∀ K : Set.powersetCard (Fin n) q,
        ∫ y in closedBall c ρ, (chartComp x₀ K w y) ^ 2 ≤ C * ∫ z, formInner (w z) (w z) ∂μ := by
  have hKc := isCompact_closedBall c ρ
  obtain ⟨d, hd, hdK⟩ := IntermediateCurvature.PDE.exists_sqrt_det_lower x₀ hKc hK
  refine ⟨1 / d, by positivity, fun w hw K ↦ ?_⟩
  have hF : Continuous fun z ↦ formInner (w z) (w z) := continuous_formInner hw hw
  have h1 := IntermediateCurvature.PDE.chart_integral_le hμ x₀ hKc hK hdK hF
    (fun z ↦ formInner_self_nonneg _) (integrable_formInner_closed hμ hw hw)
  have hΨ : ContinuousOn (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (closedBall c ρ) :=
    (continuousOn_extChartAt_symm x₀).mono hK
  have hsum : ∀ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target,
      formInner (w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) =
        ∑ K : Set.powersetCard (Fin n) q, (chartComp x₀ K w y) ^ 2 := by
    intro y hy
    rw [formInner_eq_sum_orthoFrame x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy)]
    rfl
  have hcc : ∀ K' : Set.powersetCard (Fin n) q, ContinuousOn (fun y ↦ (chartComp x₀ K' w y) ^ 2)
      (closedBall c ρ) := fun K' ↦
    ((contDiffOn_chartComp x₀ K' w hw).continuousOn.mono hK).pow 2
  have h2 : ∫ y in closedBall c ρ, (chartComp x₀ K w y) ^ 2 ≤
      ∫ y in closedBall c ρ, formInner (w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
        (w ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) := by
    refine setIntegral_mono_on ((hcc K).integrableOn_compact hKc)
      ((hF.comp_continuousOn hΨ).integrableOn_compact hKc) isClosed_closedBall.measurableSet
      fun y hy ↦ ?_
    rw [hsum y (hK hy)]
    exact Finset.single_le_sum (f := fun K' ↦ (chartComp x₀ K' w y) ^ 2)
      (fun K' _ ↦ sq_nonneg _) (Finset.mem_univ K)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hd]
  nlinarith [h1, h2]

/-- **The chart-local conclusion from its subsequence version** (using that the sequence is
`L²`-Cauchy). -/
theorem localRegConclusion_of_subseq (hμ : IsRiemannianVolume n M μ)
    (hSub : ∀ (q : ℕ) (γ : ℕ → Form (𝔼 n) M q) (ζ : Form (𝔼 n) M q), HodgeRegData μ γ ζ →
      ∀ x₀ : M, ∃ r : ℝ, 0 < r ∧
        closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ũ : Set.powersetCard (Fin n) q → (𝔼 n) → ℝ,
          (∀ K, ContDiffOn ℝ ∞ (ũ K) (ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r)) ∧
          ∀ K, (∀ k, IntegrableOn (fun y ↦ (chartComp x₀ K (γ (φ k)) y - ũ K y) ^ 2)
              (ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r)) ∧
            Tendsto (fun k ↦ ∫ y in ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r,
              (chartComp x₀ K (γ (φ k)) y - ũ K y) ^ 2) atTop (𝓝 0)) :
    LocalRegConclusion n μ := by
  intro q γ ζ hdata x₀
  obtain ⟨r, hr, hrT, φ, hφ, ũ, hu, hK⟩ := hSub q γ ζ hdata x₀
  refine ⟨r, hr, hrT, ũ, hu, fun K ↦ ?_⟩
  obtain ⟨hγ, -, hL2, -, -⟩ := hdata
  set c := extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀ with hc
  obtain ⟨C, hC0, hC⟩ := gr_comp_sq_le hμ x₀ hrT q
  have hKc := isCompact_closedBall c r
  have hbc : ∀ k, ContinuousOn (chartComp x₀ K (γ k)) (closedBall c r) := fun k ↦
    (contDiffOn_chartComp x₀ K (γ k) (hγ k)).continuousOn.mono hrT
  have hũc : ContinuousOn (ũ K) (ball c r) := (hu K).continuousOn
  -- the `L²(ball)` distance of two components
  have hdist : ∀ k l, ∫ y in ball c r, (chartComp x₀ K (γ k) y - chartComp x₀ K (γ l) y) ^ 2 ≤
      C * ∫ z, formInner ((γ k - γ l) z) ((γ k - γ l) z) ∂μ := fun k l ↦ by
    have h1 := hC (γ k - γ l) ((hγ k).sub (hγ l)) K
    have hcomp : ∀ y, chartComp x₀ K (γ k - γ l) y =
        chartComp x₀ K (γ k) y - chartComp x₀ K (γ l) y := fun y ↦ rfl
    simp_rw [hcomp] at h1
    refine le_trans ?_ h1
    refine setIntegral_mono_set (((hbc k).sub (hbc l)).pow 2 |>.integrableOn_compact hKc)
      (Eventually.of_forall fun y ↦ sq_nonneg _)
      (Eventually.of_forall ball_subset_closedBall)
  have hdi : ∀ k l, IntegrableOn
      (fun y ↦ (chartComp x₀ K (γ k) y - chartComp x₀ K (γ l) y) ^ 2) (ball c r) := fun k l ↦
    ((((hbc k).sub (hbc l)).pow 2).integrableOn_compact hKc).mono_set ball_subset_closedBall
  have hmeas : ∀ k, AEStronglyMeasurable (fun y ↦ (chartComp x₀ K (γ k) y - ũ K y) ^ 2)
      (volume.restrict (ball c r)) := fun k ↦
    (((hbc k).mono ball_subset_closedBall).sub hũc).pow 2 |>.aestronglyMeasurable
      measurableSet_ball
  have hpt : ∀ k l y, (chartComp x₀ K (γ k) y - ũ K y) ^ 2 ≤
      2 * (chartComp x₀ K (γ k) y - chartComp x₀ K (γ l) y) ^ 2 +
        2 * (chartComp x₀ K (γ l) y - ũ K y) ^ 2 := fun k l y ↦ by
    nlinarith [sq_nonneg (chartComp x₀ K (γ k) y - chartComp x₀ K (γ l) y -
      (chartComp x₀ K (γ l) y - ũ K y))]
  have hbound : ∀ k l, IntegrableOn (fun y ↦ (chartComp x₀ K (γ l) y - ũ K y) ^ 2) (ball c r) →
      IntegrableOn (fun y ↦ (chartComp x₀ K (γ k) y - ũ K y) ^ 2) (ball c r) ∧
      ∫ y in ball c r, (chartComp x₀ K (γ k) y - ũ K y) ^ 2 ≤
        2 * (∫ y in ball c r, (chartComp x₀ K (γ k) y - chartComp x₀ K (γ l) y) ^ 2) +
          2 * ∫ y in ball c r, (chartComp x₀ K (γ l) y - ũ K y) ^ 2 := by
    intro k l hl
    have hs := ((hdi k l).const_mul 2).add (hl.const_mul 2)
    have hi : IntegrableOn (fun y ↦ (chartComp x₀ K (γ k) y - ũ K y) ^ 2) (ball c r) :=
      hs.mono' (hmeas k) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt k l y)
    refine ⟨hi, ?_⟩
    calc ∫ y in ball c r, (chartComp x₀ K (γ k) y - ũ K y) ^ 2
        ≤ ∫ y in ball c r, (2 * (chartComp x₀ K (γ k) y - chartComp x₀ K (γ l) y) ^ 2 +
            2 * (chartComp x₀ K (γ l) y - ũ K y) ^ 2) := integral_mono hi hs (hpt k l)
      _ = _ := by
        rw [integral_add ((hdi k l).const_mul 2) (hl.const_mul 2), integral_const_mul,
          integral_const_mul]
  refine ⟨fun k ↦ (hbound k (φ 0) ((hK K).1 0)).1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * C + 3) := by positivity
  set δ := ε / (2 * C + 3) with hδdef
  have hδε : (2 * C + 3) * δ = ε := by rw [hδdef]; field_simp
  obtain ⟨N0, hN0⟩ := hL2 δ hδ
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hK K).2 δ hδ
  have hl : N0 ≤ φ (max N0 N1) := (le_max_left N0 N1).trans (hφ.id_le (max N0 N1))
  refine ⟨N0, fun k hk ↦ ?_⟩
  have hb := (hbound k (φ (max N0 N1)) ((hK K).1 (max N0 N1))).2
  have e1 := hN0 k hk (φ (max N0 N1)) hl
  have e2 := hN1 (max N0 N1) (le_max_right N0 N1)
  have nn : ∀ f : (𝔼 n) → ℝ, (∀ y, 0 ≤ f y) → 0 ≤ ∫ y in ball c r, f y := fun f hf ↦
    setIntegral_nonneg measurableSet_ball fun y _ ↦ hf y
  have nn1 := nn (fun y ↦ (chartComp x₀ K (γ (φ (max N0 N1))) y - ũ K y) ^ 2)
    fun y ↦ sq_nonneg _
  have nn2 := nn (fun y ↦ (chartComp x₀ K (γ k) y - ũ K y) ^ 2) fun y ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nn2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nn1] at e2
  have h3 := hdist k (φ (max N0 N1))
  have h4 := mul_le_mul_of_nonneg_left e1.le hC0.le
  linarith

end RicciGeometry
