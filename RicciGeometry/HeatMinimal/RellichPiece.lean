module

public import RicciGeometry.HeatMinimal.RellichAux
public import IntermediateCurvature.Analysis.ChengYauCalculus

/-!
# Chart pieces of a test function

For a chart cover `P : HmCover n M (closure U)` and a test function `ψ` on `U`, the piece
`hmLift (pt i) (chi i * ψ)` is a smooth Euclidean function supported in the fixed ball
`closedBall (ctr i) (rad i)`. Its Euclidean `L²` norm and energy are bounded in terms of the `H¹` norm
of `ψ` (`exists_hmPiece_bound`), and conversely the `L²(μ)` norm of `chi i * ψ` is bounded by that of
the piece (`exists_hmPiece_conv`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Finite diagonal extraction: a family of subsequence-stable properties indexed by a finite type
is simultaneously realised along one subsequence (as `harmFin_exists_subseq_forall`). -/
theorem hmExistsSubseqForall {ι : Type*} [Finite ι] (Q : ι → (ℕ → ℕ) → Prop)
    (hmono : ∀ i (f σ : ℕ → ℕ), Q i f → StrictMono σ → Q i (f ∘ σ))
    (hstep : ∀ i (f : ℕ → ℕ), StrictMono f → ∃ σ, StrictMono σ ∧ Q i (f ∘ σ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Q i φ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, Q i φ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, (strictMono_id : StrictMono (id : ℕ → ℕ)), by simp⟩
    | insert a s ha ih =>
      obtain ⟨φ, hφ, hQ⟩ := ih
      obtain ⟨σ, hσ, hQσ⟩ := hstep a φ hφ
      refine ⟨φ ∘ σ, hφ.comp hσ, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hQσ
      · exact hmono i φ σ (hQ i hi) hσ
  obtain ⟨φ, hφ, h⟩ := key Finset.univ
  exact ⟨φ, hφ, fun i ↦ h i (Finset.mem_univ i)⟩

/-- Norm of a combination `a • u + b • v` in a normed space. -/
theorem hm_norm_sq_comb {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b L : ℝ) (u v : V)
    (ha : a ^ 2 * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2) (hv : ‖v‖ ^ 2 ≤ L) :
    ‖a • u + b • v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * L * b ^ 2 := by
  have h1 : ‖a • u + b • v‖ ^ 2 ≤ (‖a • u‖ + ‖b • v‖) ^ 2 := by
    gcongr; exact norm_add_le _ _
  have h2 : (‖a • u‖ + ‖b • v‖) ^ 2 ≤ 2 * ‖a • u‖ ^ 2 + 2 * ‖b • v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a • u‖ - ‖b • v‖)]
  have h3 : ‖a • u‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h4 : ‖b • v‖ ^ 2 = b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h5 : b ^ 2 * ‖v‖ ^ 2 ≤ b ^ 2 * L := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  nlinarith

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {U : Set M}

theorem hm_integrable_sq (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun z ↦ f z ^ 2) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hc' : HasCompactSupport (fun z ↦ f z ^ 2) :=
    hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  exact (hf.continuous.pow 2).integrable_of_hasCompactSupport hc'

theorem hm_integrable_norm_rgrad_sq (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun z ↦ ‖rgrad (E := 𝔼 n) f z‖ ^ 2) μ :=
  (integrable_inner_rgrad hμ hf hf hc).congr
    (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)

theorem hmLift_sub (x₀ : M) (χ ψ ψ' : M → ℝ) (y : 𝔼 n) :
    hmLift (n := n) x₀ (fun z ↦ χ z * (ψ z - ψ' z)) y =
      hmLift (n := n) x₀ (fun z ↦ χ z * ψ z) y - hmLift (n := n) x₀ (fun z ↦ χ z * ψ' z) y := by
  unfold hmLift
  by_cases hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target
  · simp only [indicator_of_mem hy, mul_sub]
  · simp only [indicator_of_notMem hy, sub_zero]

section Piece

variable (P : HmCover n M (closure U)) (i : Fin P.N)

theorem hmPiece_suppIn (ψ : M → ℝ) :
    HmSuppIn (n := n) (P.pt i) (P.ctr i) (P.rad i) (fun z ↦ P.chi i z * ψ z) :=
  fun _ hz ↦ P.tsupport_chi i (subset_tsupport _ (left_ne_zero_of_mul hz))

theorem hmPiece_contMDiff {ψ : M → ℝ} (hψ : IsTestFnOn (𝔼 n) U ψ) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun z ↦ P.chi i z * ψ z) :=
  (P.contMDiff_chi i).mul hψ.1

theorem hmPiece_compact {ψ : M → ℝ} (hψ : IsTestFnOn (𝔼 n) U ψ) :
    HasCompactSupport (fun z ↦ P.chi i z * ψ z) :=
  hψ.2.1.mul_left (f := P.chi i)

theorem hmPiece_chi_compact : HasCompactSupport (P.chi i) := by
  have hK : IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm '' closedBall (P.ctr i) (P.rad i)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm (P.pt i)).mono (P.closedBall_subset i))
  exact hK.of_isClosed_subset (isClosed_tsupport _)
    ((P.tsupport_chi i).trans (image_mono ball_subset_closedBall))

/-- The `L²` norm and the energy of the chart piece are bounded in terms of the `H¹` norm. -/
theorem exists_hmPiece_bound (hμ : IsRiemannianVolume n M μ) (B : ℝ) :
    ∃ Bp : ℝ, ∀ ψ : M → ℝ, IsTestFnOn (𝔼 n) U ψ →
      ∫ z, ‖rgrad (E := 𝔼 n) ψ z‖ ^ 2 ∂μ + ∫ z, ψ z ^ 2 ∂μ ≤ B →
      ContDiff ℝ ∞ (hmLift (n := n) (P.pt i) (fun z ↦ P.chi i z * ψ z)) ∧
      ∫ y, hmLift (n := n) (P.pt i) (fun z ↦ P.chi i z * ψ z) y ^ 2 ≤ Bp ∧
      ∫ y, ‖fderiv ℝ (hmLift (n := n) (P.pt i) (fun z ↦ P.chi i z * ψ z)) y‖ ^ 2 ≤ Bp := by
  obtain ⟨C1, hC1, h1⟩ := exists_integral_hmLift_sq_le (μ := μ) hμ (P.closedBall_subset i)
  obtain ⟨C2, hC2, h2⟩ := exists_integral_fderiv_hmLift_sq_le (μ := μ) hμ (P.closedBall_subset i)
  have hχ := P.contMDiff_chi i
  have hQc : Continuous fun z ↦ ‖rgrad (E := 𝔼 n) (P.chi i) z‖ ^ 2 :=
    (continuous_inner_rgrad hχ hχ).congr fun z ↦ real_inner_self_eq_norm_sq _
  have hQs : HasCompactSupport fun z ↦ ‖rgrad (E := 𝔼 n) (P.chi i) z‖ ^ 2 :=
    HasCompactSupport.intro (hmPiece_chi_compact P i) fun z hz ↦ by
      rw [rgrad_eq_zero_of_notMem_tsupport hz]; simp
  obtain ⟨Lc, hLc⟩ := hQc.bddAbove_range_of_hasCompactSupport hQs
  set L : ℝ := max Lc 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  refine ⟨max (C1 * B) (C2 * (2 * B + 2 * L * B)), fun ψ hψ hB ↦ ?_⟩
  have hhh := hmPiece_suppIn P i ψ
  have hsm := hmPiece_contMDiff P i hψ
  have hcs := hmPiece_compact P i hψ
  have hA0 : 0 ≤ ∫ z, ‖rgrad (E := 𝔼 n) ψ z‖ ^ 2 ∂μ := integral_nonneg fun z ↦ by positivity
  have hB0 : 0 ≤ ∫ z, ψ z ^ 2 ∂μ := integral_nonneg fun z ↦ by positivity
  refine ⟨contDiff_hmLift (P.closedBall_subset i) hhh hsm, ?_, ?_⟩
  · have hpt : ∀ z, (P.chi i z * ψ z) ^ 2 ≤ ψ z ^ 2 := by
      intro z
      by_cases hz : ψ z = 0
      · simp [hz]
      · have hzU : z ∈ closure U := subset_closure (hψ.2.2 (subset_tsupport _ hz))
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (P.chi_nonneg i z) (P.hmChi_le_one i hzU))
    have hint : ∫ z, (P.chi i z * ψ z) ^ 2 ∂μ ≤ ∫ z, ψ z ^ 2 ∂μ :=
      integral_mono (hm_integrable_sq hμ hsm hcs) (hm_integrable_sq hμ hψ.1 hψ.2.1) hpt
    refine le_trans ?_ (le_max_left _ _)
    exact (h1 _ hhh hsm hcs).trans
      (mul_le_mul_of_nonneg_left (hint.trans (by linarith)) hC1)
  · have hpt : ∀ z, ‖rgrad (E := 𝔼 n) (fun z ↦ P.chi i z * ψ z) z‖ ^ 2 ≤
        2 * ‖rgrad (E := 𝔼 n) ψ z‖ ^ 2 + 2 * L * ψ z ^ 2 := by
      intro z
      rw [rgrad_mul (hχ.mdifferentiableAt (by simp)) (hψ.1.mdifferentiableAt (by simp))]
      refine hm_norm_sq_comb _ _ L _ _ ?_ ((hLc ⟨z, rfl⟩).trans (le_max_left _ _))
      by_cases hz : z ∈ tsupport ψ
      · exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (P.chi_nonneg i z) (P.hmChi_le_one i (subset_closure (hψ.2.2 hz))))
      · rw [rgrad_eq_zero_of_notMem_tsupport hz]; simp
    have hint1 := hm_integrable_norm_rgrad_sq hμ hψ.1 hψ.2.1
    have hint2 := hm_integrable_sq hμ hψ.1 hψ.2.1
    have hrhs : Integrable (fun z ↦ 2 * ‖rgrad (E := 𝔼 n) ψ z‖ ^ 2 + 2 * L * ψ z ^ 2) μ :=
      (hint1.const_mul 2).add (hint2.const_mul (2 * L))
    have hint : ∫ z, ‖rgrad (E := 𝔼 n) (fun z ↦ P.chi i z * ψ z) z‖ ^ 2 ∂μ ≤
        2 * ∫ z, ‖rgrad (E := 𝔼 n) ψ z‖ ^ 2 ∂μ + 2 * L * ∫ z, ψ z ^ 2 ∂μ := by
      have := integral_mono (hm_integrable_norm_rgrad_sq hμ hsm hcs) hrhs hpt
      rwa [integral_add (hint1.const_mul 2) (hint2.const_mul (2 * L)), integral_const_mul,
        integral_const_mul] at this
    refine le_trans ?_ (le_max_right _ _)
    refine (h2 _ hhh hsm hcs).trans (mul_le_mul_of_nonneg_left (hint.trans ?_) hC2)
    nlinarith [mul_le_mul_of_nonneg_left (show ∫ z, ψ z ^ 2 ∂μ ≤ B by linarith) hL0]

/-- The converse comparison for chart pieces. -/
theorem exists_hmPiece_conv (hμ : IsRiemannianVolume n M μ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ψ : M → ℝ, IsTestFnOn (𝔼 n) U ψ →
      ∫ z, (P.chi i z * ψ z) ^ 2 ∂μ ≤
        D * ∫ y, hmLift (n := n) (P.pt i) (fun z ↦ P.chi i z * ψ z) y ^ 2 := by
  obtain ⟨D, hD, h⟩ := exists_integral_sq_le_hmLift (μ := μ) hμ (P.closedBall_subset i)
  exact ⟨D, hD, fun ψ hψ ↦ h _ (hmPiece_suppIn P i ψ) (hmPiece_contMDiff P i hψ)⟩

end Piece

end RicciGeometry
