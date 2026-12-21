module

public import RicciGeometry.HeatConstruct.SpectralCompact
public import RicciGeometry.HeatConstruct.SpectralInj
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Eigenbasis of the Green operator on `L²₀(M)` (heat-kernel construction)

`G = heatGreenOp` is compact (`heatGreenOp_isCompactOperator`), symmetric and injective on `L²₀`.
By the spectral theorem for compact self-adjoint operators, the eigenspaces `E_ν` (`ν ≠ 0`) are
finite-dimensional, mutually orthogonal, and span a dense subspace (the eigenspace of `0` is
trivial by injectivity).  Choosing orthonormal bases of each `E_ν` gives:

* `heatSpec_eigenvalue_pos`: eigenvalues of `G` are positive;
* `heatSpec_exists_hilbertBasis`: a Hilbert basis `b` of `L²₀` with `G (b i) = ν i • b i`,
  `0 < ν i`, and finitely many `i` for each value of `ν`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric Module
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- The eigenspace of `G` for the eigenvalue `ν`. -/
def heatSpecEig (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (ν : ℝ) : Submodule ℝ (heatL2Zero hμ) :=
  Module.End.eigenspace (heatGreenOp hn hμ : heatL2Zero hμ →ₗ[ℝ] heatL2Zero hμ) ν

theorem mem_heatSpecEig (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {ν : ℝ} {x : heatL2Zero hμ} :
    x ∈ heatSpecEig hn hμ ν ↔ heatGreenOp hn hμ x = ν • x :=
  Module.End.mem_eigenspace_iff

/-- The eigenspaces of `G` for nonzero eigenvalues are finite-dimensional. -/
theorem heatSpec_finiteDimensional (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {ν : ℝ}
    (hν : ν ≠ 0) : FiniteDimensional ℝ (heatSpecEig hn hμ ν) := by
  have := heatGreen_completeZero hμ
  exact ContinuousLinearMap.finite_dimensional_eigenspace (heatGreenOp_isCompactOperator hn hμ) ν hν

/-- The eigenspace of `G` for `0` is trivial. -/
theorem heatSpecEig_zero (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    heatSpecEig hn hμ 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_heatSpecEig, zero_smul] at hx
  rw [Submodule.mem_bot]
  exact heatGreenOp_ker hn hμ hx

/-- A nonzero eigenvalue of `G` is positive. -/
theorem heatSpec_eigenvalue_pos (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {ν : ℝ}
    {x : heatL2Zero hμ} (hx : x ∈ heatSpecEig hn hμ ν) (hx0 : x ≠ 0) : 0 < ν := by
  have h := heatGreenOp_nonneg hn hμ x
  rw [(mem_heatSpecEig hn hμ).1 hx] at h
  have e : ⟪ν • x, x⟫ = ν * ‖x‖ ^ 2 :=
    (real_inner_smul_left x x ν).trans (by rw [real_inner_self_eq_norm_sq])
  rw [e] at h
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have hν : 0 ≤ ν := by
    exact (mul_nonneg_iff_of_pos_right hpos).1 h
  rcases hν.lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    apply hx0
    have := heatSpecEig_zero hn hμ
    rw [← h1] at hx
    rw [this] at hx
    exact (Submodule.mem_bot ℝ).1 hx

/-- The family of orthonormal bases of the eigenspaces `E_ν`, `ν ≠ 0`. -/
def heatSpecBasisFam (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (ν : {ν : ℝ // ν ≠ 0}) :
    OrthonormalBasis (Fin (finrank ℝ (heatSpecEig hn hμ ν.1))) ℝ (heatSpecEig hn hμ ν.1) :=
  haveI := heatSpec_finiteDimensional hn hμ ν.2
  stdOrthonormalBasis ℝ (heatSpecEig hn hμ ν.1)

/-- The index type of the eigenbasis. -/
abbrev HeatSpecIndex (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) : Type :=
  Σ ν : {ν : ℝ // ν ≠ 0}, Fin (finrank ℝ (heatSpecEig hn hμ ν.1))

/-- The eigenvectors. -/
def heatSpecVec (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (i : HeatSpecIndex hn hμ) :
    heatL2Zero hμ :=
  (heatSpecBasisFam hn hμ i.1 i.2 : heatSpecEig hn hμ i.1.1)

theorem heatSpecVec_orthonormal (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    Orthonormal ℝ (heatSpecVec hn hμ) := by
  have hV : OrthogonalFamily ℝ (fun ν : {ν : ℝ // ν ≠ 0} ↦ heatSpecEig hn hμ ν.1)
      fun ν ↦ (heatSpecEig hn hμ ν.1).subtypeₗᵢ :=
    (LinearMap.IsSymmetric.orthogonalFamily_eigenspaces
      (heatGreenOp_isSymmetric hn hμ)).comp (f := fun ν : {ν : ℝ // ν ≠ 0} ↦ ν.1)
      Subtype.coe_injective
  exact hV.orthonormal_sigma_orthonormal
    (v_family := fun ν j ↦ heatSpecBasisFam hn hμ ν j)
    (fun ν ↦ (heatSpecBasisFam hn hμ ν).orthonormal)

theorem heatSpecVec_eigen (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (i : HeatSpecIndex hn hμ) :
    heatGreenOp hn hμ (heatSpecVec hn hμ i) = i.1.1 • heatSpecVec hn hμ i :=
  (mem_heatSpecEig hn hμ).1 (heatSpecBasisFam hn hμ i.1 i.2).2

theorem heatSpecEig_le_span (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    (⨆ ν, heatSpecEig hn hμ ν) ≤ Submodule.span ℝ (Set.range (heatSpecVec hn hμ)) := by
  refine iSup_le fun ν ↦ ?_
  by_cases h0 : ν = 0
  · subst h0; rw [heatSpecEig_zero]; exact bot_le
  intro y hy
  have := heatSpec_finiteDimensional hn hμ h0
  set b := heatSpecBasisFam hn hμ ⟨ν, h0⟩ with hb
  have h := b.sum_repr' (⟨y, hy⟩ : heatSpecEig hn hμ ν)
  have h2 : y = ∑ j, ⟪b j, (⟨y, hy⟩ : heatSpecEig hn hμ ν)⟫ • (b j : heatL2Zero hμ) := by
    have := congrArg (fun z : heatSpecEig hn hμ ν ↦ (z : heatL2Zero hμ)) h
    simpa using this.symm
  rw [h2]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨⟨ν, h0⟩, j⟩, rfl⟩

theorem heatSpecVec_span (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    (Submodule.span ℝ (Set.range (heatSpecVec hn hμ)))ᗮ = ⊥ := by
  have h1 : (⨆ ν, heatSpecEig hn hμ ν)ᗮ = ⊥ := by
    have := heatGreen_completeZero hμ
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (heatGreenOp_isCompactOperator hn hμ) (heatGreenOp_isSymmetric hn hμ)
  rw [eq_bot_iff, ← h1]
  exact Submodule.orthogonal_le (heatSpecEig_le_span hn hμ)

/-- **Eigenbasis of the Green operator.** There is a Hilbert basis `b` of `L²₀(M)` consisting of
eigenvectors of `G` with positive eigenvalues `ν i`, each eigenvalue occurring finitely often. -/
theorem heatSpec_exists_hilbertBasis (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ),
      (∀ i, 0 < ν i) ∧ (∀ i, heatGreenOp hn hμ (b i) = ν i • b i) ∧
        ∀ c : ℝ, {i | ν i = c}.Finite := by
  have := heatGreen_completeZero hμ
  refine ⟨HeatSpecIndex hn hμ,
    HilbertBasis.mkOfOrthogonalEqBot (heatSpecVec_orthonormal hn hμ) (heatSpecVec_span hn hμ),
    fun i ↦ i.1.1, fun i ↦ ?_, fun i ↦ ?_, fun c ↦ ?_⟩
  · refine heatSpec_eigenvalue_pos hn hμ (x := heatSpecVec hn hμ i)
      ((mem_heatSpecEig hn hμ).2 (heatSpecVec_eigen hn hμ i)) ?_
    intro h0
    have := (heatSpecVec_orthonormal hn hμ).1 i
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact heatSpecVec_eigen hn hμ i
  · by_cases hc : c = 0
    · refine Set.finite_empty.subset ?_
      intro i hi
      exact i.1.2 (Eq.trans hi hc)
    · have hfin : Finite (Fin (finrank ℝ (heatSpecEig hn hμ c))) := inferInstance
      refine (Set.finite_range (fun j : Fin (finrank ℝ (heatSpecEig hn hμ c)) ↦
        (⟨⟨c, hc⟩, j⟩ : HeatSpecIndex hn hμ))).subset ?_
      rintro ⟨⟨a, ha⟩, j⟩ h
      simp only [mem_setOf_eq] at h
      subst h
      exact ⟨j, rfl⟩

end RicciGeometry
