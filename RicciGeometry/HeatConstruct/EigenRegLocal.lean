module

public import RicciGeometry.HeatConstruct.GreenRegMain
public import RicciGeometry.HeatConstruct.L2Basic
public import RicciGeometry.HeatConstruct.EigenRegFourier
public import RicciGeometry.HeatConstruct.EigenRegGlue

/-!
# Continuity of `G^{n+1} g` on a closed manifold (heat-kernel construction)

* `heatEig_iter_regular`: for `g ∈ L²₀`, the chart representative of `G^{j+1} g` is in `H^{2j}` on
  every ball compactly inside a chart target (iterating `heatGReg_gain`).
* `heatEig_exists_continuous`: `G^{n+1} g` has a continuous representative on `M`
  (finite-order Sobolev embedding in each chart, then gluing).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- Iterated two-derivative gain in a chart ball. -/
theorem heatEig_iter_regular (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    ∀ (j : ℕ) (g : heatL2Zero hμ) (x₀ : M) (y₀ : 𝔼 n) (ε : ℝ) (U : M → ℝ),
      U =ᵐ[μ] ⇑((((heatGreenOp hn hμ) ^ (j + 1)) g : heatL2Zero hμ) : Lp ℝ 2 μ) →
      ball y₀ ε ⊆ chartΩ (n := n) x₀ (univ : Set M) → ∀ ρ : ℝ, 0 < ρ → ρ < ε →
      MemWLoc (ball y₀ ρ) 2 (2 * j) (U ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) := by
  intro j
  induction j with
  | zero =>
    intro g x₀ y₀ ε U hU hball ρ hρ hρε
    obtain ⟨Gc, hGc⟩ := heatGReg_chart_weak_grad hn hμ g x₀
    obtain ⟨-, hu2, -, -⟩ := hGc (⇑(g : Lp ℝ 2 μ)) U Filter.EventuallyEq.rfl
      (by simpa [pow_one] using hU)
    have hρB : ball y₀ ρ ⊆ ball y₀ ε := ball_subset_ball hρε.le
    exact fun K hK hc ↦ hu2 K (hK.trans (hρB.trans hball)) hc
  | succ j ih =>
    intro g x₀ y₀ ε U hU hball ρ hρ hρε
    set f : heatL2Zero hμ := ((heatGreenOp hn hμ) ^ (j + 1)) g with hf
    have hU' : U =ᵐ[μ] ⇑(((heatGreenOp hn hμ f : heatL2Zero hμ)) : Lp ℝ 2 μ) := by
      have : ((heatGreenOp hn hμ) ^ (j + 1 + 1)) g = heatGreenOp hn hμ f := by
        rw [pow_succ' (heatGreenOp hn hμ) (j + 1)]; rfl
      rwa [this] at hU
    have hσ : ρ < (ρ + ε) / 2 := by linarith
    have hσε : (ρ + ε) / 2 < ε := by linarith
    have hk := ih g x₀ y₀ ε (⇑(f : Lp ℝ 2 μ)) Filter.EventuallyEq.rfl hball ((ρ + ε) / 2)
      (by linarith) hσε
    have hball' : ball y₀ ((ρ + ε) / 2) ⊆ chartΩ (n := n) x₀ (univ : Set M) :=
      (ball_subset_ball hσε.le).trans hball
    have := heatGReg_gain hn hμ f x₀ (⇑(f : Lp ℝ 2 μ)) U Filter.EventuallyEq.rfl hU' hball' hk
      hρ hσ
    simpa [mul_add, two_mul, add_comm, add_left_comm, add_assoc] using this

/-- Local continuous representative of `G^{n+1} g` near each point. -/
theorem heatEig_local (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (g : heatL2Zero hμ)
    (U : M → ℝ) (hU : U =ᵐ[μ] ⇑((((heatGreenOp hn hμ) ^ (n + 1)) g : heatL2Zero hμ) : Lp ℝ 2 μ))
    (x₀ : M) : ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ F : M → ℝ, ContinuousOn F W ∧
      ∀ᵐ z ∂μ, z ∈ W → F z = U z := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  set y := φ x₀ with hy
  have hΩo : IsOpen (chartΩ (n := n) x₀ (univ : Set M)) := isOpen_chartΩ x₀ isOpen_univ
  have hyΩ : y ∈ chartΩ (n := n) x₀ (univ : Set M) :=
    ⟨mem_extChartAt_target x₀, by simp [hφ, hy]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩo y hyΩ
  have hreg := heatEig_iter_regular hn hμ n g x₀ y ε U hU hball (ε / 2) (by positivity)
    (by linarith)
  set u : (𝔼 n) → ℝ := U ∘ φ.symm with hu
  let c : ContDiffBump y := ⟨ε / 8, ε / 4, by positivity, by linarith⟩
  have hχ : IsTestFunctionOn (ball y (ε / 2)) c := ⟨c.contDiff, c.hasCompactSupport, by
    rw [c.tsupport_eq]
    exact closedBall_subset_ball (by simp [c]; linarith)⟩
  have hreg1 : MemWLoc (ball y (ε / 2)) 1 (2 * n) u := hreg.mono_exponent one_le_two
  have hw : MemWLoc univ 1 (Module.finrank ℝ (𝔼 n) + 1) (fun x ↦ c x * u x) := by
    have := hreg1.mul_testFunction isOpen_ball hχ
    refine this.mono ?_
    rw [finrank_euclideanSpace_fin]
    omega
  have hwK : ∀ᵐ x, x ∉ tsupport c → c x * u x = 0 :=
    Eventually.of_forall fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  obtain ⟨f, hfc, hfae⟩ := heatEig_exists_continuous_ae_eq c.hasCompactSupport.isCompact
    hw hwK
  have hW : IsOpen (φ.source ∩ φ ⁻¹' ball y (ε / 8)) :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) isOpen_ball
  refine ⟨φ.source ∩ φ ⁻¹' ball y (ε / 8), hW, ⟨mem_extChartAt_source x₀, ?_⟩, f ∘ φ,
    hfc.comp_continuousOn ((continuousOn_extChartAt x₀).mono inter_subset_left), ?_⟩
  · show y ∈ ball y (ε / 8)
    exact mem_ball_self (by positivity)
  · have hch : ∀ᵐ y', y' ∈ φ.target → (φ.symm y' ∈ φ.source ∩ φ ⁻¹' ball y (ε / 8) →
        f (φ (φ.symm y')) = U (φ.symm y')) := by
      filter_upwards [hfae] with y' hy' hyT hyW
      rw [φ.right_inv hyT]
      have hyb : y' ∈ ball y (ε / 8) := by
        have := hyW.2
        rwa [mem_preimage, φ.right_inv hyT] at this
      rw [← hy', c.one_of_mem_closedBall (ball_subset_closedBall (by simpa [c] using hyb)),
        one_mul]
      rfl
    filter_upwards [ae_source_of_ae_chart hμ x₀ (P := fun z ↦ z ∈ φ.source ∩ φ ⁻¹' ball y (ε / 8) →
      f (φ z) = U z) hch] with z hz hzW
    exact hz hzW.1 hzW

/-- **Continuity of `G^{n+1}`.** For every `g ∈ L²₀` the function `G^{n+1} g ∈ L²₀` has a continuous
representative on the closed manifold `M`. -/
theorem heatEig_exists_continuous (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (g : heatL2Zero hμ) :
    ∃ h : C(M, ℝ), ⇑h =ᵐ[μ] ⇑((((heatGreenOp hn hμ) ^ (n + 1)) g : heatL2Zero hμ) : Lp ℝ 2 μ) := by
  have := heatL2_isOpenPosMeasure hμ
  exact heatEig_glue (μ := μ) _ fun x ↦ heatEig_local hn hμ g _ Filter.EventuallyEq.rfl x

end RicciGeometry
