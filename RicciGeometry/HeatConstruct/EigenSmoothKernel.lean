module

public import RicciGeometry.HeatConstruct.EigenSmoothEq
public import RicciGeometry.HeatConstruct.KernelSeries

/-!
# Parseval and the kernel data (heat-kernel construction)

Parseval for continuous `ψ`: `∫ψ² = (∫ψ)²/vol + ∑ (∫ψ φ_i)²`, from the Hilbert basis of `L²₀` applied
to `ψ - avg ψ`; and the packaged interface `heatEigS_kernelData : HeatKerEigenData`.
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
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M} {ι : Type*}

/-- **Parseval for continuous functions** against the eigenfunctions. -/
theorem heatEigS_parseval (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (ψ : M → ℝ) (hψ : Continuous ψ) :
    Summable (fun i => (∫ x, ψ x * heatEigFun hn hμ b ν i x ∂μ) ^ 2) ∧
    ∫ x, ψ x ^ 2 ∂μ = (∫ x, ψ x ∂μ) ^ 2 / μ.real univ +
      ∑' i, (∫ x, ψ x * heatEigFun hn hμ b ν i x ∂μ) ^ 2 := by
  have hfin := heatL2_isFiniteMeasure hμ
  have : Nonempty M := ConnectedSpace.toNonempty
  set V : ℝ := μ.real univ with hV
  have hVpos : 0 < V := heatGreen_volume_pos hμ
  set c : ℝ := (∫ x, ψ x ∂μ) / V with hc
  have hcV : c * V = ∫ x, ψ x ∂μ := by rw [hc]; field_simp
  set ψc : C(M, ℝ) := ⟨fun x ↦ ψ x - c, hψ.sub continuous_const⟩ with hψc
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f μ := fun f hf ↦ heatGreen_integrable hμ hf
  have hψ0 : ∫ x, ψc x ∂μ = 0 := by
    show ∫ x, (ψ x - c) ∂μ = 0
    rw [integral_sub (hint ψ hψ) (integrable_const c), integral_const, smul_eq_mul, mul_comm,
      hcV, sub_self]
  set g : heatL2Zero hμ := heatGreenMem hμ hψ0 with hg
  have hgL : ((g : heatL2Zero hμ) : Lp ℝ 2 μ) = heatL2ToL2 hμ ψc := rfl
  have hinner : ∀ i, ⟪g, b i⟫ = ∫ x, ψ x * heatEigFun hn hμ b ν i x ∂μ := by
    intro i
    have h1 : ⟪g, b i⟫ = ⟪((g : heatL2Zero hμ) : Lp ℝ 2 μ), ((b i : heatL2Zero hμ) : Lp ℝ 2 μ)⟫ :=
      rfl
    rw [h1, hgL, ← heatEigFun_toL2 hn hμ b ν hν heig i, heatL2_inner_toL2]
    have hφ0 := heatEigFun_integral_zero hn hμ b ν hν heig i
    have hφc := (heatEigFun hn hμ b ν i).continuous
    show ∫ x, (ψ x - c) * heatEigFun hn hμ b ν i x ∂μ = _
    simp_rw [sub_mul]
    have i1 : Integrable (fun x ↦ ψ x * heatEigFun hn hμ b ν i x) μ := hint _ (hψ.mul hφc)
    have i2 : Integrable (fun x ↦ c * heatEigFun hn hμ b ν i x) μ :=
      hint _ (continuous_const.mul hφc)
    rw [integral_sub i1 i2, integral_const_mul, hφ0, mul_zero, sub_zero]
  have hnorm : ⟪g, g⟫ = ∫ x, ψ x ^ 2 ∂μ - (∫ x, ψ x ∂μ) ^ 2 / V := by
    have h1 : ⟪g, g⟫ = ⟪((g : heatL2Zero hμ) : Lp ℝ 2 μ), ((g : heatL2Zero hμ) : Lp ℝ 2 μ)⟫ :=
      rfl
    rw [h1, hgL, heatL2_inner_toL2]
    show ∫ x, (ψ x - c) * (ψ x - c) ∂μ = _
    have e : (fun x ↦ (ψ x - c) * (ψ x - c)) = fun x ↦ (ψ x ^ 2 - (2 * c) * ψ x) + c ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x ↦ ψ x ^ 2) μ := hint _ (hψ.pow 2)
    have i2 : Integrable (fun x ↦ (2 * c) * ψ x) μ := (hint ψ hψ).const_mul (2 * c)
    have i3 : Integrable (fun x ↦ ψ x ^ 2 - (2 * c) * ψ x) μ := i1.sub i2
    rw [e, integral_add i3 (integrable_const _), integral_sub i1 i2,
      integral_const_mul, integral_const, smul_eq_mul]
    have : (∫ x, ψ x ∂μ) ^ 2 / V = c * (∫ x, ψ x ∂μ) := by rw [hc]; field_simp
    rw [this]
    have h2 : V * c ^ 2 = c * (∫ x, ψ x ∂μ) := by rw [← hcV]; ring
    rw [← hV, h2]
    ring
  have hsum := b.summable_inner_mul_inner g g
  have htsum := b.tsum_inner_mul_inner g g
  have e : (fun i ↦ ⟪g, b i⟫ * ⟪b i, g⟫) =
      fun i ↦ (∫ x, ψ x * heatEigFun hn hμ b ν i x ∂μ) ^ 2 := by
    funext i
    rw [real_inner_comm g (b i), hinner i, sq]
  rw [e] at hsum htsum
  refine ⟨hsum, ?_⟩
  rw [htsum, hnorm]
  ring

/-- **The kernel data**: the eigenfunctions `φ_i = heatEigFun` with eigenvalues `λ_i = 1/ν_i`
satisfy the interface `HeatKerEigenData` of the kernel series. -/
theorem heatEigS_kernelData [Countable ι] (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) :
    haveI := heatL2_isFiniteMeasure hμ
    HeatKerEigenData μ (fun i ↦ ⇑(heatEigFun hn hμ b ν i)) (fun i ↦ (ν i)⁻¹) := by
  have := heatL2_isFiniteMeasure hμ
  have : Nonempty M := ConnectedSpace.toNonempty
  refine ⟨fun i ↦ (heatEigFun hn hμ b ν i).continuous, heatEigFun_integral_zero hn hμ b ν hν heig,
    heatEigFun_orthonormal hn hμ b ν hν heig, fun i ↦ inv_pos.2 (hν i),
    fun ψ hψ ↦ heatEigS_parseval hn hμ b ν hν heig ψ hψ, ?_, ?_⟩
  · obtain ⟨C, hC, hS⟩ := heatEig_countSup hn hμ b ν hν
    exact ⟨C, n + 1, hC, hS⟩
  · have := heatL2_isOpenPosMeasure hμ
    exact isOpen_univ.measure_pos μ univ_nonempty

end RicciGeometry
