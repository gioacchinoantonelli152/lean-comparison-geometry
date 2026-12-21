module

public import RicciGeometry.HeatConstruct.EigenDerivAbstract
public import RicciGeometry.HeatConstruct.EigenDerivFourier
public import RicciGeometry.HeatConstruct.EigenRegSmooth

/-!
# Polynomial bounds for chart derivatives of eigenfunctions (heat-kernel construction)

* `heatEigD_chart_rep`: a `W^{n+1+m,2}` function on a ball of `𝔼 n` has a `C^m` representative on a
  smaller ball (cutoff and `heatEigD_exists_contDiff_ae_eq`).
* `heatEigD_bound`: for an eigenfunction `φ` of the Green operator (`G b = ν b`, `ν > 0`, `‖b‖ = 1`,
  `φ` continuous with `φ = b` a.e.), the `m`-th derivative of the chart function `φ ∘ Ψ⁻¹`
  on `closedBall y₀ ρ` is bounded by `C (1 + 1/ν)^{n+m+2}`, with `C` independent of the eigenfunction.
  (Closed graph for `g ↦ G^{n+m+2} g`, `heatEigD_abstract`, and `b = ν^{-(j+1)} G^{j+1} b`.)
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A `W^{n+1+m,2}` function on a ball has a `C^m` representative on a smaller ball. -/
theorem heatEigD_chart_rep {n : ℕ} {y₀ : 𝔼 n} {s t s1 : ℝ} (hs : 0 < s) (hst : s < t)
    (hts : t < s1) {u : (𝔼 n) → ℝ} (m : ℕ) (hu : MemWLoc (ball y₀ s1) 2 (n + 1 + m) u) :
    ∃ f : (𝔼 n) → ℝ, ContDiff ℝ m f ∧ ∀ᵐ y, y ∈ ball y₀ s → f y = u y := by
  let c : ContDiffBump y₀ := ⟨s, t, hs, hst⟩
  have hχ : IsTestFunctionOn (ball y₀ s1) c := ⟨c.contDiff, c.hasCompactSupport, by
    rw [c.tsupport_eq]
    exact closedBall_subset_ball hts⟩
  have hreg1 : MemWLoc (ball y₀ s1) 1 (n + 1 + m) u := hu.mono_exponent one_le_two
  have hw : MemWLoc univ 1 (Module.finrank ℝ (𝔼 n) + 1 + m) (fun x ↦ c x * u x) := by
    refine (hreg1.mul_testFunction isOpen_ball hχ).mono ?_
    rw [finrank_euclideanSpace_fin]
  have hwK : ∀ᵐ x, x ∉ tsupport c → c x * u x = 0 :=
    Eventually.of_forall fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  obtain ⟨f, hfc, hfae⟩ := heatEigD_exists_contDiff_ae_eq c.hasCompactSupport.isCompact m hw hwK
  refine ⟨f, hfc, ?_⟩
  filter_upwards [hfae] with y hy hyB
  rw [← hy, c.one_of_mem_closedBall (ball_subset_closedBall hyB), one_mul]

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- The chart function of the (a.e.-defined) representative of `G^{j+1} g`. -/
def heatEigDU (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (x₀ : M) (j : ℕ)
    (g : heatL2Zero hμ) : (𝔼 n) → ℝ :=
  (⇑((((heatGreenOp hn hμ) ^ (j + 1)) g : heatL2Zero hμ) : Lp ℝ 2 μ)) ∘
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm

theorem heatEigD_chartΩ_subset (x₀ : M) :
    chartΩ (n := n) x₀ (univ : Set M) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := inter_subset_left

/-- `g ↦ heatEigDU g` is linear (a.e. on a ball inside the chart). -/
theorem heatEigD_lin (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (x₀ : M) (j : ℕ)
    {y₀ : 𝔼 n} {s : ℝ} (hB : ball y₀ s ⊆ chartΩ (n := n) x₀ (univ : Set M))
    (g h : heatL2Zero hμ) (c : ℝ) :
    ∀ᵐ y, y ∈ ball y₀ s → heatEigDU hn hμ x₀ j (g + c • h) y =
      heatEigDU hn hμ x₀ j g y + c * heatEigDU hn hμ x₀ j h y := by
  set A : heatL2Zero hμ →L[ℝ] heatL2Zero hμ := (heatGreenOp hn hμ) ^ (j + 1) with hA
  set a : Lp ℝ 2 μ := ((A g : heatL2Zero hμ) : Lp ℝ 2 μ) with ha
  set b : Lp ℝ 2 μ := ((A h : heatL2Zero hμ) : Lp ℝ 2 μ) with hb
  have hT : ∀ᵐ z ∂μ, (⇑((A (g + c • h) : heatL2Zero hμ) : Lp ℝ 2 μ)) z = a z + c * b z := by
    rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
    filter_upwards [Lp.coeFn_add a (c • b), Lp.coeFn_smul c b] with z h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  filter_upwards [heatGReg_ae_chart hμ x₀ hT] with y hy hyB
  exact hy (heatEigD_chartΩ_subset x₀ (hB hyB))

/-- Subsequence a.e. convergence of the chart representatives. -/
theorem heatEigD_conv (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (x₀ : M) (j : ℕ)
    {y₀ : 𝔼 n} {s : ℝ} (hB : ball y₀ s ⊆ chartΩ (n := n) x₀ (univ : Set M))
    (g : ℕ → heatL2Zero hμ) (x : heatL2Zero hμ) (hg : Tendsto g atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y, y ∈ ball y₀ s →
      Tendsto (fun k ↦ heatEigDU hn hμ x₀ j (g (φ k)) y) atTop
        (𝓝 (heatEigDU hn hμ x₀ j x y)) := by
  set A : heatL2Zero hμ →L[ℝ] heatL2Zero hμ := (heatGreenOp hn hμ) ^ (j + 1) with hA
  have h1 : Tendsto (fun k ↦ ((A (g k) : heatL2Zero hμ) : Lp ℝ 2 μ)) atTop
      (𝓝 ((A x : heatL2Zero hμ) : Lp ℝ 2 μ)) :=
    (continuous_subtype_val.tendsto _).comp ((A.continuous.tendsto x).comp hg)
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1
  have h3 : TendstoInMeasure μ (fun k ↦ ⇑((A (g k) : heatL2Zero hμ) : Lp ℝ 2 μ)) atTop
      ⇑((A x : heatL2Zero hμ) : Lp ℝ 2 μ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h2
  obtain ⟨ns, hns, hae⟩ := h3.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [heatGReg_ae_chart hμ x₀ hae] with y hy hyB
  exact hy (heatEigD_chartΩ_subset x₀ (hB hyB))

/-- Existence of `C^m` chart representatives of `G^{n+1+m+1} g`. -/
theorem heatEigD_rep (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (x₀ : M) {y₀ : 𝔼 n} {ε : ℝ}
    (hball : ball y₀ ε ⊆ chartΩ (n := n) x₀ (univ : Set M)) {s t s1 : ℝ} (hs : 0 < s)
    (hst : s < t) (hts : t < s1) (hs1 : s1 < ε) (m : ℕ) (g : heatL2Zero hμ) :
    ∃ f, heatEigDRep (heatEigDU hn hμ x₀ (n + 1 + m)) y₀ s m g f := by
  have h := heatEig_iter_regular hn hμ (n + 1 + m) g x₀ y₀ ε
    (⇑((((heatGreenOp hn hμ) ^ (n + 1 + m + 1)) g : heatL2Zero hμ) : Lp ℝ 2 μ))
    Filter.EventuallyEq.rfl hball s1 (by linarith) hs1
  have h' := h.mono (show n + 1 + m ≤ 2 * (n + 1 + m) by omega)
  obtain ⟨f, hf, hae⟩ := heatEigD_chart_rep hs hst hts m h'
  exact ⟨f, hf, hae⟩

/-- **Polynomial bounds for chart derivatives of eigenfunctions.** On every closed ball
`closedBall y₀ ρ` with `ball y₀ ε` inside the chart target (`ρ < ε`) and for every order `m`,
there is `C ≥ 0` such that every eigenfunction (`G b = ν b`, `ν > 0`, `‖b‖ = 1`, continuous
representative `φ`) satisfies `‖D^m (φ ∘ Ψ⁻¹) y‖ ≤ C (1 + ν⁻¹)^{n+m+2}` on the ball. -/
theorem heatEigD_bound (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (x₀ : M) (y₀ : 𝔼 n) {ε : ℝ}
    (hball : ball y₀ ε ⊆ chartΩ (n := n) x₀ (univ : Set M)) {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ < ε)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : heatL2Zero hμ) (ν : ℝ), 0 < ν → heatGreenOp hn hμ b = ν • b →
      ‖b‖ = 1 → ∀ φ : M → ℝ, Continuous φ → φ =ᵐ[μ] ⇑((b : heatL2Zero hμ) : Lp ℝ 2 μ) →
      ∀ y ∈ closedBall y₀ ρ,
        ‖iteratedFDeriv ℝ m (φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y‖ ≤
          C * (1 + ν⁻¹) ^ (n + m + 2) := by
  have := heatGreen_completeZero hμ
  set δ := (ε - ρ) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set s := ρ + δ with hs
  set t := ρ + 2 * δ with ht
  set s1 := ρ + 3 * δ with hs1
  have h1 : 0 < s := by linarith
  have h2 : s < t := by linarith
  have h3 : t < s1 := by linarith
  have h4 : s1 < ε := by linarith
  have hB : ball y₀ s ⊆ chartΩ (n := n) x₀ (univ : Set M) :=
    (ball_subset_ball (by linarith)).trans hball
  have hrs : ρ < s := by linarith
  obtain ⟨C₀, hC0, hC⟩ := heatEigD_abstract (heatEigDU hn hμ x₀ (n + 1 + m)) y₀ hρ hrs
    (fun g h c ↦ heatEigD_lin hn hμ x₀ _ hB g h c)
    (fun g x hg ↦ heatEigD_conv hn hμ x₀ _ hB g x hg) m
    (fun g ↦ heatEigD_rep hn hμ x₀ hball h1 h2 h3 h4 m g)
  refine ⟨C₀, hC0, fun b ν hν heig hb φ hφc hφ y hy ↦ ?_⟩
  set j := n + 1 + m with hj
  obtain ⟨fb, hfb⟩ := heatEigD_rep hn hμ x₀ hball h1 h2 h3 h4 m b
  have hfbb := hC b fb hfb y hy
  have hνp : ν ^ (j + 1) ≠ 0 := (pow_pos hν _).ne'
  have hT : ∀ᵐ z ∂μ, (⇑((((heatGreenOp hn hμ) ^ (j + 1)) b : heatL2Zero hμ) : Lp ℝ 2 μ)) z =
      ν ^ (j + 1) * φ z := by
    rw [heatEig_pow_eigen hn hμ heig, Submodule.coe_smul]
    filter_upwards [Lp.coeFn_smul (ν ^ (j + 1)) ((b : heatL2Zero hμ) : Lp ℝ 2 μ), hφ] with z h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hae : ∀ᵐ w, w ∈ ball y₀ s → fb w = ν ^ (j + 1) * (φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) w := by
    filter_upwards [hfb.2, heatGReg_ae_chart hμ x₀ hT] with w h1 h2 hw
    rw [h1 hw]
    exact h2 (heatEigD_chartΩ_subset x₀ (hB hw))
  have hcont1 : ContinuousOn (φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) (ball y₀ s) :=
    hφc.comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono
      fun w hw ↦ heatEigD_chartΩ_subset x₀ (hB hw))
  have hcont2 : ContinuousOn (((ν ^ (j + 1))⁻¹) • fb) (ball y₀ s) :=
    (hfb.1.const_smul ((ν ^ (j + 1))⁻¹)).continuous.continuousOn
  have hae2 : ∀ᵐ w, w ∈ ball y₀ s → (φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) w =
      (((ν ^ (j + 1))⁻¹) • fb) w := by
    filter_upwards [hae] with w hw hws
    rw [Pi.smul_apply, smul_eq_mul, hw hws, ← mul_assoc, inv_mul_cancel₀ hνp, one_mul]
  have hjet := heatEigD_jet_eq hcont1 hcont2 hae2 (closedBall_subset_ball hrs hy) m
  rw [hjet, iteratedFDeriv_const_smul_apply hfb.1.contDiffAt, norm_smul]
  have hc : ‖(ν ^ (j + 1))⁻¹‖ ≤ (1 + ν⁻¹) ^ (j + 1) := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos (pow_pos hν _), ← inv_pow]
    exact pow_le_pow_left₀ (inv_pos.2 hν).le (by linarith) _
  have hexp : n + m + 2 = j + 1 := by rw [hj]; ring
  rw [hexp]
  calc ‖(ν ^ (j + 1))⁻¹‖ * ‖iteratedFDeriv ℝ m fb y‖ ≤
      (1 + ν⁻¹) ^ (j + 1) * (C₀ * ‖b‖) := by gcongr
    _ = C₀ * (1 + ν⁻¹) ^ (j + 1) := by rw [hb]; ring

end RicciGeometry
