module

public import RicciGeometry.HeatConstruct.KernelSmoothChart

/-!
# Smoothness of the heat-kernel series

Under `HeatKSmChartBound`: spatial smoothness of `c₀ + ∑ b_i φ_i` for coefficients with
`∑ |b_i| (1+λ_i)^p < ∞` (all `p`), and joint smoothness of `heatKer` on `M × M × (0, ∞)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] {ι : Type*} {φ : ι → M → ℝ} {lam : ι → ℝ}

/-- Spatial smoothness of a series with rapidly decaying coefficients. -/
theorem heatKSm_spatial_smooth (hl : ∀ i, 0 ≤ lam i)
    (hφ : ∀ i, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (φ i)) (hb : HeatKSmChartBound n φ lam) (c₀ : ℝ)
    (b : ι → ℝ) (hbs : ∀ p : ℕ, Summable (fun i => |b i| * (1 + lam i) ^ p)) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun x => c₀ + ∑' i, b i * φ i x) := by
  intro x₀
  obtain ⟨c, hc⟩ := heatKSm_chart_PB hφ hl hb x₀
  have hG := heatKSmPB_mul hl (fun i => abs_nonneg (b i)) (heatKSmPB_const hl b) hc
  have hS : ∀ p : ℕ, Summable (fun i => (1 + lam i) ^ p * (|b i| * 1)) := fun p =>
    (hbs p).congr fun i => by ring
  have hsm := heatKSmPB_contDiff_tsum hG hS
  have hg : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun x => c₀ + ∑' i, b i *
      (c (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) * φ i ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm
        (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x)))) x₀ :=
    (((contDiff_const.add hsm).contMDiff).contMDiffAt).comp x₀
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) (x := x₀))
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [heatKSm_chart_eventually x₀ c] with x hx
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hx.1, hx.2]
  simp

theorem heatKSm_norm_fst_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ‖ContinuousLinearMap.fst ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using norm_fst_le x

theorem heatKSm_norm_snd_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ‖ContinuousLinearMap.snd ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using norm_snd_le x

theorem heatKSm_norm_comp_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L₁ : F →L[ℝ] G} {L₂ : E →L[ℝ] F} (h₁ : ‖L₁‖ ≤ 1) (h₂ : ‖L₂‖ ≤ 1) :
    ‖L₁.comp L₂‖ ≤ 1 :=
  (L₁.opNorm_comp_le L₂).trans (by nlinarith [norm_nonneg L₁, norm_nonneg L₂])

section Joint

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] [Countable ι]

/-- The weights `(1+λ)^p e^{-λ s}` are summable. -/
theorem heatKSm_summable_weight (h : HeatKerEigenData μ φ lam) {s : ℝ} (hs : 0 < s) (p : ℕ) :
    Summable (fun i => (1 + lam i) ^ p * Real.exp (-lam i * s)) := by
  obtain ⟨C, j, hC, hS⟩ := h.sup
  exact (heatCount_summable hC hS (heatKer_measurable h) (heatKer_norm_one h)
    (fun i => (h.lam_pos i).le) hs p).congr fun i => mul_comm _ _

/-- **Joint smoothness of the eigen-kernel** on `M × M × (0, ∞)`. -/
theorem heatKSm_joint_smooth (h : HeatKerEigenData μ φ lam)
    (hφ : ∀ i, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (φ i)) (hb : HeatKSmChartBound n φ lam) :
    ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ => heatKer μ φ lam q.1.1 q.1.2 q.2) (univ ×ˢ Ioi 0) := by
  have hl : ∀ i, 0 ≤ lam i := fun i => (h.lam_pos i).le
  rintro ⟨⟨x₁, x₂⟩, t₀⟩ ⟨-, ht₀⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have ht0 : 0 < t₀ := ht₀
  obtain ⟨c₁, hc₁⟩ := heatKSm_chart_PB hφ hl hb x₁
  obtain ⟨c₂, hc₂⟩ := heatKSm_chart_PB hφ hl hb x₂
  let c₃ : ContDiffBump t₀ := ⟨t₀ / 4, t₀ / 2, by positivity, by linarith⟩
  have hc₃ : c₃.rOut < t₀ := by show t₀ / 2 < t₀; linarith
  have hs : 0 < t₀ - c₃.rOut := by show 0 < t₀ - t₀ / 2; linarith
  have hT := heatKSmPB_time hl c₃ hc₃
  have n1 : ‖(ContinuousLinearMap.fst ℝ (𝔼 n) (𝔼 n)).comp
      (ContinuousLinearMap.fst ℝ ((𝔼 n) × (𝔼 n)) ℝ)‖ ≤ 1 :=
    heatKSm_norm_comp_le (heatKSm_norm_fst_le) (heatKSm_norm_fst_le)
  have n2 : ‖(ContinuousLinearMap.snd ℝ (𝔼 n) (𝔼 n)).comp
      (ContinuousLinearMap.fst ℝ ((𝔼 n) × (𝔼 n)) ℝ)‖ ≤ 1 :=
    heatKSm_norm_comp_le (heatKSm_norm_snd_le) (heatKSm_norm_fst_le)
  have n3 : ‖ContinuousLinearMap.snd ℝ ((𝔼 n) × (𝔼 n)) ℝ‖ ≤ 1 := heatKSm_norm_snd_le
  have hF1 := heatKSmPB_comp hc₁ _ n1
  have hF2 := heatKSmPB_comp hc₂ _ n2
  have hT' := heatKSmPB_comp hT _ n3
  have hG := heatKSmPB_mul hl (fun i => (Real.exp_pos _).le) hT'
    (heatKSmPB_mul hl (fun _ => zero_le_one) hF1 hF2)
  have hS : ∀ p : ℕ, Summable (fun i => (1 + lam i) ^ p *
      (Real.exp (-lam i * (t₀ - c₃.rOut)) * ((1 : ℝ) * 1))) := fun p =>
    (heatKSm_summable_weight h hs p).congr fun i => by ring
  have hsm := heatKSmPB_contDiff_tsum hG hS
  -- the chart map
  set q₀ : (M × M) × ℝ := ((x₁, x₂), t₀) with hq₀
  have e1 : ContMDiffAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, 𝔼 n) ∞
      (fun q : (M × M) × ℝ => extChartAt 𝓘(ℝ, 𝔼 n) x₁ q.1.1) q₀ :=
    (contMDiffAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) (x := x₁)).comp q₀
      ((contMDiff_fst.comp contMDiff_fst).contMDiffAt)
  have e2 : ContMDiffAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, 𝔼 n) ∞
      (fun q : (M × M) × ℝ => extChartAt 𝓘(ℝ, 𝔼 n) x₂ q.1.2) q₀ :=
    (contMDiffAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) (x := x₂)).comp q₀
      ((contMDiff_snd.comp contMDiff_fst).contMDiffAt)
  have e3 : ContMDiffAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (M × M) × ℝ => q.2) q₀ := contMDiff_snd.contMDiffAt
  have e123 := (e1.prodMk_space e2).prodMk_space e3
  have hg := ((((contDiff_const (c := (μ.real univ)⁻¹)).add hsm).contMDiff).contMDiffAt (x := ((extChartAt 𝓘(ℝ, 𝔼 n) x₁ x₁,
    extChartAt 𝓘(ℝ, 𝔼 n) x₂ x₂), t₀))).comp q₀ e123
  refine hg.congr_of_eventuallyEq ?_
  have ev1 : ∀ᶠ q in 𝓝 q₀, q.1.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₁).source ∧
      c₁ (extChartAt 𝓘(ℝ, 𝔼 n) x₁ q.1.1) = 1 :=
    Filter.Tendsto.eventually (f := fun q : (M × M) × ℝ => q.1.1)
      (p := fun x : M => x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₁).source ∧
        c₁ (extChartAt 𝓘(ℝ, 𝔼 n) x₁ x) = 1)
      (continuous_fst.comp continuous_fst).continuousAt (heatKSm_chart_eventually x₁ c₁)
  have ev2 : ∀ᶠ q in 𝓝 q₀, q.1.2 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₂).source ∧
      c₂ (extChartAt 𝓘(ℝ, 𝔼 n) x₂ q.1.2) = 1 :=
    Filter.Tendsto.eventually (f := fun q : (M × M) × ℝ => q.1.2)
      (p := fun x : M => x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₂).source ∧
        c₂ (extChartAt 𝓘(ℝ, 𝔼 n) x₂ x) = 1)
      (continuous_snd.comp continuous_fst).continuousAt (heatKSm_chart_eventually x₂ c₂)
  have ev3 : ∀ᶠ q in 𝓝 q₀, q.2 ∈ ball t₀ c₃.rIn :=
    continuous_snd.continuousAt.eventually (ball_mem_nhds _ c₃.rIn_pos)
  filter_upwards [ev1, ev2, ev3] with q hq1 hq2 hq3
  have h3 : c₃ q.2 = 1 := c₃.one_of_mem_closedBall (ball_subset_closedBall hq3)
  unfold heatKer
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  congr 1
  refine tsum_congr fun i => ?_
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₁).left_inv hq1.1, (extChartAt 𝓘(ℝ, 𝔼 n) x₂).left_inv hq2.1,
    hq1.2, hq2.2, h3]
  ring

end Joint

end RicciGeometry
