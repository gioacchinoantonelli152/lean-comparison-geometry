module

public import RicciGeometry.HeatConstruct.EigenRegSmooth

/-!
# Smoothness of eigenfunctions (heat-kernel construction)

A continuous function on `M` all of whose chart representatives lie in `H^k_loc` on balls, for all
`k`, is `C^∞`; hence the continuous eigenfunctions `heatEigFun` are smooth.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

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

/-- A continuous function whose chart representatives are in `H^k_loc` of chart balls for every
`k` is smooth. -/
theorem heatEigS_contMDiff_of_chart (u : M → ℝ) (hu : Continuous u)
    (h : ∀ (x₀ : M) (y₀ : 𝔼 n) (ε : ℝ), ball y₀ ε ⊆ chartΩ (n := n) x₀ (univ : Set M) →
      ∀ ρ : ℝ, 0 < ρ → ρ < ε → ∀ k : ℕ,
        MemWLoc (ball y₀ ρ) 2 k (u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u := by
  intro x₀
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  set y := φ x₀ with hy
  have hΩo : IsOpen (chartΩ (n := n) x₀ (univ : Set M)) := isOpen_chartΩ x₀ isOpen_univ
  have hyΩ : y ∈ chartΩ (n := n) x₀ (univ : Set M) :=
    ⟨mem_extChartAt_target x₀, by simp [hφ, hy]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩo y hyΩ
  have hmem := h x₀ y ε hball (ε / 2) (by positivity) (by linarith)
  obtain ⟨ũ, hũ, hae⟩ := exists_contDiffOn_ae_eq_of_memWLoc_two
    (isOpen_ball (x := y) (ε := ε / 2)) hmem
  have hsub : ball y (ε / 2) ⊆ φ.target := fun z hz ↦
    (hball (ball_subset_ball (by linarith) hz)).1
  have hcont : ContinuousOn (u ∘ φ.symm) (ball y (ε / 2)) :=
    hu.comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono hsub)
  have heq : EqOn (u ∘ φ.symm) ũ (ball y (ε / 2)) := by
    have hae' : (u ∘ φ.symm) =ᵐ[volume.restrict (ball y (ε / 2))] ũ := by
      rw [EventuallyEq, ae_restrict_iff' isOpen_ball.measurableSet]
      filter_upwards [hae] with z hz hzb
      exact (hz hzb).symm
    exact Measure.eqOn_open_of_ae_eq hae' isOpen_ball hcont hũ.continuousOn
  have hcd : ContDiffAt ℝ ∞ (u ∘ φ.symm) y := by
    have h1 : ContDiffAt ℝ ∞ ũ y := hũ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (show (0:ℝ) < ε / 2 by positivity)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show (0:ℝ) < ε / 2 by positivity))] with z hz using heq hz
  rw [contMDiffAt_iff]
  refine ⟨hu.continuousAt, ?_⟩
  simpa [hφ, hy] using hcd.contDiffWithinAt

/-- **Smoothness of the eigenfunctions.** -/
theorem heatEigFun_contMDiff {ι : Type*} (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (i : ι) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (heatEigFun hn hμ b ν i) := by
  refine heatEigS_contMDiff_of_chart _ (heatEigFun hn hμ b ν i).continuous
    fun x₀ y₀ ε hball ρ hρ hρε k ↦ ?_
  refine heatEig_eigen_regular hn hμ (b := b i) (ν := ν i) (hν i).ne' (heig i) _ ?_ x₀ y₀ ε hball
    hρ hρε k
  exact ((heatL2ToL2_ae hμ (heatEigFun hn hμ b ν i)).symm).trans
    (by rw [heatEigFun_toL2 hn hμ b ν hν heig i])

end RicciGeometry
