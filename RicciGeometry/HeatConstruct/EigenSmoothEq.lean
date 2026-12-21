module

public import RicciGeometry.HeatConstruct.EigenSmooth

/-!
# Eigenfunction equation (heat-kernel construction)

For the continuous eigenfunctions `φ_i = heatEigFun`: mean zero, orthonormal in `L²(μ)`, and
`Δ φ_i = -(ν_i)⁻¹ φ_i` pointwise (`rlap`).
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

/-- Mean zero of the eigenfunctions. -/
theorem heatEigFun_integral_zero (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (i : ι) :
    ∫ x, heatEigFun hn hμ b ν i x ∂μ = 0 := by
  have h := (mem_heatL2Zero hμ).1 (b i).2
  rw [← h]
  refine integral_congr_ae ?_
  have h2 : heatL2ToL2 hμ (heatEigFun hn hμ b ν i) = ((b i : heatL2Zero hμ) : Lp ℝ 2 μ) :=
    heatEigFun_toL2 hn hμ b ν hν heig i
  filter_upwards [heatL2ToL2_ae hμ (heatEigFun hn hμ b ν i)] with x hx
  rw [← hx, h2]

open scoped Classical in
/-- Orthonormality of the eigenfunctions in `L²(μ)`. -/
theorem heatEigFun_orthonormal (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (i k : ι) :
    ∫ x, heatEigFun hn hμ b ν i x * heatEigFun hn hμ b ν k x ∂μ = if i = k then 1 else 0 := by
  rw [← heatL2_inner_toL2 hμ, heatEigFun_toL2 hn hμ b ν hν heig i,
    heatEigFun_toL2 hn hμ b ν hν heig k]
  have := orthonormal_iff_ite.1 b.orthonormal i k
  rw [← this]
  rfl

/-- The `G`-image of an eigenfunction, as a function: `G φ_i = ν_i φ_i`. -/
theorem heatEigFun_green (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (i : ι) :
    heatGreenFn hn hμ (heatEigFun hn hμ b ν i) = fun x ↦ ν i * heatEigFun hn hμ b ν i x := by
  have hs := heatEigFun_contMDiff hn hμ b ν hν heig i
  have hm := heatEigFun_integral_zero hn hμ b ν hν heig i
  have hL := heatEigFun_toL2 hn hμ b ν hν heig i
  set f : heatGreenSub hμ := ⟨heatEigFun hn hμ b ν i, hs, hm⟩ with hf
  have hemb : heatGreenEmb hμ f = b i := Subtype.ext (by rw [heatGreenEmb_coe]; exact hL)
  have h1 := heatGreenOp_toL2 hn hμ f
  rw [hemb, heig i, Submodule.coe_smul, ← hL, ← map_smul] at h1
  have h2 := heatL2ToL2_injective hμ h1.symm
  funext x
  refine (congrArg (fun g : C(M, ℝ) ↦ g x) h2).trans ?_
  simp

/-- **The eigen-equation**: `Δ φ_i = -(ν_i)⁻¹ φ_i` pointwise. -/
theorem heatEigFun_rlap (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (i : ι) (x : M) :
    rlap (𝔼 n) (heatEigFun hn hμ b ν i) x = -(ν i)⁻¹ * heatEigFun hn hμ b ν i x := by
  have hs := heatEigFun_contMDiff hn hμ b ν hν heig i
  have hm := heatEigFun_integral_zero hn hμ b ν hν heig i
  have h1 := (heatGreenFn_spec hn hμ hs hm).2.1 x
  rw [heatEigFun_green hn hμ b ν hν heig i] at h1
  have e : (fun x ↦ ν i * heatEigFun hn hμ b ν i x) = ν i • ⇑(heatEigFun hn hμ b ν i) := rfl
  rw [e, heatGreen_rlap_smul _ hs] at h1
  have := (hν i).ne'
  field_simp
  linarith

end RicciGeometry
