module

public import RicciGeometry.HeatConstruct.GreenRegSeq
public import RicciGeometry.HeatConstruct.GreenRegChart
public import RicciGeometry.HeatConstruct.GreenRegEuclid

/-!
# Chart regularity of the Green operator on `L²₀`

Fix a closed connected Riemannian manifold `M`, `n ≥ 1`, the Riemannian volume `μ`, a chart
`x₀`, and write `Ψ = (extChartAt x₀).symm`, `Ω = chartΩ x₀ univ` (the chart target).

* `heatGReg_chart_weak_grad`: for `f ∈ L²₀`, the chart representative `U ∘ Ψ` of
  `G f` (`U` any function `μ`-a.e. equal to `heatGreenOp f`) has a weak gradient `Gc` in `L²_loc(Ω)`
  (independent of the representatives) and satisfies the weak equation
  `∫ ⟨A ∇u, ∇ψ⟩ = ∫ (F ∘ Ψ) √det g ψ` for every test function `ψ` on `Ω`, where `F` is any
  representative of `f`.
* `heatGReg_gain`: if `F ∘ Ψ ∈ H^k_loc(B(y₀, ε))` for a ball `B(y₀, ε) ⊆ Ω`, then
  `U ∘ Ψ ∈ H^{k+2}_loc(B(y₀, ρ))` for every `ρ < ε`.  The statement is directly iterable: apply it
  next to `f' = G f` with `F' = U`.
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

/-- `L²_loc` is stable under a.e. modification on the open set. -/
theorem heatGReg_memLpLoc_congr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : Set V} {u u' : V → ℝ}
    (hu : MemLpLoc Ω 2 u) (hae : ∀ᵐ x, x ∈ Ω → u' x = u x) : MemLpLoc Ω 2 u' := by
  intro K hKΩ hK
  refine (hu K hKΩ hK).ae_eq ?_
  refine (ae_restrict_iff' hK.measurableSet).2 ?_
  filter_upwards [hae] with x hx hxK using (hx (hKΩ hxK)).symm

/-- **Target 1.** The Green operator on `L²₀`, in a chart: weak gradient and weak equation. -/
theorem heatGReg_chart_weak_grad (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (f : heatL2Zero hμ) (x₀ : M) :
    ∃ Gc : (𝔼 n) → (𝔼 n), ∀ F U : M → ℝ, F =ᵐ[μ] ⇑(f : Lp ℝ 2 μ) →
      U =ᵐ[μ] ⇑((heatGreenOp hn hμ f : heatL2Zero hμ) : Lp ℝ 2 μ) →
      HasWeakGradOn (chartΩ (n := n) x₀ (univ : Set M))
          (U ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) Gc ∧
        MemLpLoc (chartΩ (n := n) x₀ (univ : Set M)) 2
          (U ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) ∧
        MemLpLoc (chartΩ (n := n) x₀ (univ : Set M)) 2 Gc ∧
        ∀ ψ, IsTestFunctionOn (chartΩ (n := n) x₀ (univ : Set M)) ψ →
          ∫ y, ⟪chartA x₀ y (Gc y), gradient ψ y⟫ =
            ∫ y, F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) * √(chartGram x₀ y).det * ψ y := by
  obtain ⟨φ, C, hC, hseq, hlim⟩ := heatGReg_exists_seq hn hμ f
  set Fm : M → ℝ := ⇑(f : Lp ℝ 2 μ) with hFmdef
  have hFm : Measurable Fm := (Lp.stronglyMeasurable (f : Lp ℝ 2 μ)).measurable
  have hD := hseq Fm Filter.EventuallyEq.rfl
  obtain ⟨hG, hu, hG2, heq⟩ := hD.heatGReg_chart_weak hμ hFm.neg hC x₀
  refine ⟨chartGradLim x₀ φ, fun F U hF hU ↦ ?_⟩
  have hΩo : IsOpen (chartΩ (n := n) x₀ (univ : Set M)) := isOpen_chartΩ x₀ isOpen_univ
  have hΩT : chartΩ (n := n) x₀ (univ : Set M) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    inter_subset_left
  have hUae := heatGReg_ae_chart hμ x₀ (P := fun z ↦ U z = limFn φ z)
    (by filter_upwards [hU, hlim] with z h1 h2; rw [h1, ← h2])
  have hUΩ : ∀ᵐ y, y ∈ chartΩ (n := n) x₀ (univ : Set M) →
      (U ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y = (limFn φ ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y := by
    filter_upwards [hUae] with y hy hyΩ using hy (hΩT hyΩ)
  refine ⟨fun v ↦ (hG v).congr_ae hΩo hUΩ (Eventually.of_forall fun _ _ ↦ rfl),
    heatGReg_memLpLoc_congr hu hUΩ, hG2, fun ψ hψ ↦ ?_⟩
  rw [heq ψ hψ, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [heatGReg_ae_chart hμ x₀ (P := fun z ↦ F z = Fm z) hF] with y hy
  by_cases hyT : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target
  · rw [hy hyT]
    simp only [Pi.neg_apply]
    ring
  · have : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hyT (hΩT (hψ.2.2 h))
    simp [this]

/-- **Target 2: two-derivative gain in a chart ball.**  If the chart representative of `f ∈ L²₀`
is in `H^k` on a ball `B(y₀, ε)` inside the chart target, then the chart representative of `G f`
is in `H^{k+2}` on every smaller concentric ball. -/
theorem heatGReg_gain (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (f : heatL2Zero hμ) (x₀ : M) (F U : M → ℝ) (hF : F =ᵐ[μ] ⇑(f : Lp ℝ 2 μ))
    (hU : U =ᵐ[μ] ⇑((heatGreenOp hn hμ f : heatL2Zero hμ) : Lp ℝ 2 μ)) {k : ℕ}
    {y₀ : 𝔼 n} {ε : ℝ} (hball : ball y₀ ε ⊆ chartΩ (n := n) x₀ (univ : Set M))
    (hk : MemWLoc (ball y₀ ε) 2 k (F ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm))
    {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ < ε) :
    MemWLoc (ball y₀ ρ) 2 (k + 2) (U ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) := by
  obtain ⟨Gc, hGc⟩ := heatGReg_chart_weak_grad hn hμ f x₀
  obtain ⟨hGrad, hu2, hG2, heq⟩ := hGc F U hF hU
  have hBT : ball y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hball.trans inter_subset_left
  have hBo : IsOpen (ball y₀ ε) := isOpen_ball
  have hA : ContDiffOn ℝ ∞ (chartA x₀) (ball y₀ ε) := (contDiffOn_chartA x₀).mono hBT
  have hell : ∀ K ⊆ ball y₀ ε, IsCompact K →
      ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪chartA x₀ x ξ, ξ⟫ :=
    fun K hK hc ↦ exists_elliptic_chartA x₀ hc (hK.trans hBT)
  have hsq : ContDiffOn ℝ ∞ (fun y ↦ √(chartGram (n := n) x₀ y).det) (ball y₀ ε) :=
    (contDiffOn_sqrt_det_chartGram (n := n) (M := M) x₀).mono hBT
  have hh : MemWLoc (ball y₀ ε) 2 k
      (fun y ↦ -1 * (√(chartGram (n := n) x₀ y).det *
        (F ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) y)) :=
    (hk.mul_contDiffOn hBo hsq).const_mul hBo (-1)
  have hG2B : MemLpLoc (ball y₀ ε) 2 Gc := fun K hK hc ↦ hG2 K (hK.trans hball) hc
  have hgrad : HasWeakGradOn (ball y₀ ε) (U ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) Gc :=
    fun v ↦ (hGrad v).mono hball
  have huB : MemLpLoc (ball y₀ ε) 2 (U ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) :=
    fun K hK hc ↦ hu2 K (hK.trans hball) hc
  have heqB : ∀ ψ, IsTestFunctionOn (ball y₀ ε) ψ →
      ∫ x, ⟪chartA x₀ x (Gc x), gradient ψ x⟫ = -∫ x, (-1 * (√(chartGram (n := n) x₀ x).det *
        (F ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) x)) * ψ x := by
    intro ψ hψ
    rw [heq ψ (hψ.mono hball)]
    have e : (fun x ↦ (-1 * (√(chartGram (n := n) x₀ x).det *
        (F ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) x)) * ψ x) =
        fun x ↦ -(F ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm x) * √(chartGram x₀ x).det * ψ x) :=
      funext fun x ↦ by simp only [Function.comp]; ring
    rw [e, integral_neg, neg_neg]
  have hmain := fun e' ↦ heatGReg_euclid_gain (A := chartA x₀) hA hell hgrad huB hG2B hh heqB
    hρ hρε e'
  have hρB : ball y₀ ρ ⊆ ball y₀ ε := ball_subset_ball hρε.le
  exact ⟨fun K hK hc ↦ huB K (hK.trans hρB) hc, fun v ↦
    ⟨fun x ↦ ⟪Gc x, v⟫, (hGrad v).mono (hρB.trans hball), hmain v⟩⟩

end RicciGeometry
