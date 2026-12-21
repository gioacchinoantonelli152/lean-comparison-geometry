module

public import RicciGeometry.HeatMinimal.RellichPiece
public import RicciGeometry.HeatMinimal.Energy
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Rellich compactness on precompact open sets

For an open `U` with `closure U` compact, on a σ-compact Riemannian manifold:

* `hmRellich`: test functions on `U` with `∫ |∇φ_k|² + ∫ φ_k² ≤ B` have a subsequence that is Cauchy
  in `L²(μ)` (a finite chart cover of `closure U`, the Euclidean Rellich lemma
  `RellichL2.exists_strictMono_integral_sq_cauchy` on each piece, a diagonal subsequence, and the
  volume formula in the chart to come back);
* `hmIota_isCompactOperator`: the inclusion `ι : H¹₀(U) → L²(U)` is a compact operator (density of
  the test functions in the completion);
* `hmRes_isCompactOperator`: so is the resolvent `G_U = ι ι†`.

Extra hypothesis: `[SigmaCompactSpace M]` (it holds
for connected `M`), needed for the smooth partition of unity on `closure U`.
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

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Rellich on a precompact open set.** -/
theorem hmRellich [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ) {U : Set M}
    (_hU : IsOpen U) (hUc : IsCompact (closure U)) {B : ℝ} (φ : ℕ → M → ℝ)
    (ht : ∀ k, IsTestFnOn (𝔼 n) U (φ k))
    (hB : ∀ k, ∫ x, ‖rgrad (E := 𝔼 n) (φ k) x‖ ^ 2 ∂μ + ∫ x, φ k x ^ 2 ∂μ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x, (φ (σ k) x - φ (σ l) x) ^ 2 ∂μ < ε := by
  classical
  obtain ⟨P⟩ := exists_hmCover (n := n) (M := M) hUc
  choose Bp hBp using fun i ↦ exists_hmPiece_bound (U := U) P i hμ B
  choose D hD0 hD using fun i ↦ exists_hmPiece_conv (U := U) P i hμ
  let Q : Fin P.N → (ℕ → ℕ) → Prop := fun i f ↦ ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
    ∫ y, (hmLift (n := n) (P.pt i) (fun z ↦ P.chi i z * φ (f k) z) y -
      hmLift (n := n) (P.pt i) (fun z ↦ P.chi i z * φ (f l) z) y) ^ 2 < ε
  have hmono : ∀ i (f σ : ℕ → ℕ), Q i f → StrictMono σ → Q i (f ∘ σ) := by
    intro i f σ hQ hσ ε hε
    obtain ⟨N, hN⟩ := hQ ε hε
    exact ⟨N, fun k hk l hl ↦ hN _ (hk.trans (hσ.id_le k)) _ (hl.trans (hσ.id_le l))⟩
  have hstep : ∀ i (f : ℕ → ℕ), StrictMono f → ∃ σ, StrictMono σ ∧ Q i (f ∘ σ) := by
    intro i f _
    have hb := fun k ↦ hBp i (φ (f k)) (ht _) (hB _)
    obtain ⟨σ, hσ, h⟩ := RellichL2.exists_strictMono_integral_sq_cauchy (n := n)
      (R := ‖P.ctr i‖ + P.rad i) (B := Bp i)
      (u := fun k ↦ hmLift (n := n) (P.pt i) (fun z ↦ P.chi i z * φ (f k) z))
      (fun k ↦ (hb k).1)
      (fun k x hx ↦ by
        refine hmLift_eq_zero (P.hmBall_subset i) (hmPiece_suppIn P i _) fun hxb ↦ hx ?_
        rw [mem_closedBall_zero_iff]
        have h1 : ‖x - P.ctr i‖ < P.rad i := by rwa [← dist_eq_norm, ← mem_ball]
        linarith [norm_le_norm_add_norm_sub' x (P.ctr i)])
      (fun k ↦ (hb k).2.1) (fun k ↦ (hb k).2.2)
    exact ⟨σ, hσ, h⟩
  obtain ⟨g, hg, hQ⟩ := hmExistsSubseqForall Q hmono hstep
  refine ⟨g, hg, fun ε hε ↦ ?_⟩
  set Dm : ℝ := ∑ i, D i with hDm
  have hDm0 : 0 ≤ Dm := Finset.sum_nonneg fun i _ ↦ hD0 i
  have hpos : (0 : ℝ) < P.N * Dm + 1 := by positivity
  set e : ℝ := ε / (P.N * Dm + 1) with he
  have he0 : 0 < e := by positivity
  choose Nn hNn using fun i ↦ hQ i e he0
  refine ⟨Finset.univ.sup Nn, fun k hk l hl ↦ ?_⟩
  have hk' : ∀ i, Nn i ≤ k := fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans hk
  have hl' : ∀ i, Nn i ≤ l := fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans hl
  have hwt : IsTestFnOn (𝔼 n) U (fun z ↦ φ (g k) z - φ (g l) z) :=
    (mTestSubmodule (𝔼 n) U).sub_mem (ht (g k)) (ht (g l))
  have hpt : ∀ z, (φ (g k) z - φ (g l) z) ^ 2 ≤
      (P.N : ℝ) * ∑ i, (P.chi i z * (φ (g k) z - φ (g l) z)) ^ 2 := by
    intro z
    by_cases hz : z ∈ closure U
    · have h1 : φ (g k) z - φ (g l) z = ∑ i, P.chi i z * (φ (g k) z - φ (g l) z) := by
        rw [← Finset.sum_mul, P.sum_chi z hz, one_mul]
      calc (φ (g k) z - φ (g l) z) ^ 2
          = (∑ i, P.chi i z * (φ (g k) z - φ (g l) z)) ^ 2 := by rw [← h1]
        _ ≤ _ := by
          have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin P.N)))
            (f := fun i ↦ P.chi i z * (φ (g k) z - φ (g l) z))
          simpa using this
    · have hz0 : ∀ m, φ m z = 0 := fun m ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hz (subset_closure ((ht m).2.2 h))
      rw [hz0, hz0]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero]
      exact le_refl _
  have hint_i : ∀ i, Integrable (fun z ↦ (P.chi i z * (φ (g k) z - φ (g l) z)) ^ 2) μ := fun i ↦
    hm_integrable_sq hμ (hmPiece_contMDiff P i hwt) (hmPiece_compact P i hwt)
  have hI : ∫ z, (φ (g k) z - φ (g l) z) ^ 2 ∂μ ≤
      (P.N : ℝ) * ∑ i, ∫ z, (P.chi i z * (φ (g k) z - φ (g l) z)) ^ 2 ∂μ := by
    have := integral_mono (hm_integrable_sq hμ hwt.1 hwt.2.1)
      ((integrable_finsetSum _ fun i _ ↦ hint_i i).const_mul (P.N : ℝ)) hpt
    rwa [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i] at this
  have hterm : ∀ i, ∫ z, (P.chi i z * (φ (g k) z - φ (g l) z)) ^ 2 ∂μ ≤ D i * e := by
    intro i
    refine (hD i _ hwt).trans (mul_le_mul_of_nonneg_left ?_ (hD0 i))
    have := hNn i k (hk' i) l (hl' i)
    simp only [hmLift_sub] at *
    exact this.le
  calc ∫ z, (φ (g k) z - φ (g l) z) ^ 2 ∂μ
      ≤ (P.N : ℝ) * ∑ i, D i * e := hI.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ hterm i) (Nat.cast_nonneg _))
    _ = (P.N * Dm * ε) / (P.N * Dm + 1) := by
        rw [← Finset.sum_mul, ← hDm, he]; ring
    _ < ε := by
        rw [div_lt_iff₀ hpos]
        nlinarith [mul_pos hε hpos]

/-! ### Compactness of `ι` and of the resolvent -/

variable {hμ : IsRiemannianVolume n M μ} {U : Set M}

/-- Rellich for elements of `HmTest hμ U` bounded in the `H¹` norm: a subsequence has `L²`-Cauchy
image. -/
theorem hmRellich_test [SigmaCompactSpace M] (hU : IsOpen U) (hUc : IsCompact (closure U))
    {b : ℝ} (x : ℕ → HmTest hμ U) (hx : ∀ k, ‖x k‖ ≤ b) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (fun k ↦ hmToL2 hμ U (x (σ k))) := by
  obtain ⟨σ, hσ, h⟩ := hmRellich hμ hU hUc (B := b ^ 2) (fun k ↦ (x k : M → ℝ))
    (fun k ↦ hmFn_isTest (x k)) (fun k ↦ by
      have h1 := hmTest_norm_sq (x k)
      have h2 : ∫ z, ‖rgrad (E := 𝔼 n) (x k : M → ℝ) z‖ ^ 2 ∂μ + ∫ z, (x k : M → ℝ) z ^ 2 ∂μ
          = ‖x k‖ ^ 2 := by
        rw [h1]
        unfold dirE
        congr 1
        · exact integral_congr_ae (Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq _).symm)
        · exact integral_congr_ae (Eventually.of_forall fun z ↦ sq _)
      rw [h2]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx k) 2)
  refine ⟨σ, hσ, Metric.cauchySeq_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := h (ε ^ 2) (by positivity)
  refine ⟨N, fun a ha c hc ↦ ?_⟩
  have h1 := hN a ha c hc
  have h2 : ‖hmToL2 hμ U (x (σ a) - x (σ c))‖ ^ 2 =
      ∫ z, ((x (σ a) : M → ℝ) z - (x (σ c) : M → ℝ) z) ^ 2 ∂μ := by
    rw [hmToL2_norm_sq, hmFn_sub]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sq])
  rw [dist_eq_norm, ← map_sub]
  have := abs_lt_of_sq_lt_sq (h2 ▸ h1) hε.le
  simpa [abs_of_nonneg (norm_nonneg _)] using this

/-- **The inclusion `ι : H¹₀(U) → L²(U)` is a compact operator** for precompact `U`. -/
theorem hmIota_isCompactOperator [SigmaCompactSpace M] (hU : IsOpen U)
    (hUc : IsCompact (closure U)) : IsCompactOperator (hmIota hμ hU) := by
  refine (isCompactOperator_iff_isCompact_closure_image_ball (hmIota hμ hU).toLinearMap
    zero_lt_one).2 ?_
  refine IsSeqCompact.isCompact fun y hy ↦ ?_
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  have h1 : ∀ k : ℕ, ∃ x : HmH10 hμ U, ‖x‖ < 1 ∧ dist (hmIota hμ hU x) (y k) < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (hy k) _ (hk k)
    exact ⟨x, by simpa using hx, by rwa [dist_comm]⟩
  choose x hx1 hx2 using h1
  have h2 : ∀ k : ℕ, ∃ φ : HmTest hμ U, dist (x k) (φ : HmH10 hμ U) < 1 / ((k : ℝ) + 1) := fun k ↦
    Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe) (x k) _ (hk k)
  choose φ hφ using h2
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k ↦ by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hφb : ∀ k, ‖φ k‖ ≤ 2 := fun k ↦ by
    rw [← UniformSpace.Completion.norm_coe]
    have h3 := norm_le_norm_add_norm_sub' (φ k : HmH10 hμ U) (x k)
    have h4 : ‖(φ k : HmH10 hμ U) - x k‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]; exact (hφ k).trans_le (hle k)
    linarith [hx1 k]
  obtain ⟨σ, hσ, hC⟩ := hmRellich_test hU hUc φ hφb
  have hd : ∀ k, ‖y (σ k) - hmToL2 hμ U (φ (σ k))‖ ≤ 2 * (1 / ((σ k : ℝ) + 1)) := fun k ↦ by
    rw [← hmIota_apply_coe hU]
    have h5 : ‖y (σ k) - hmIota hμ hU (φ (σ k) : HmH10 hμ U)‖ ≤
        ‖y (σ k) - hmIota hμ hU (x (σ k))‖ + ‖hmIota hμ hU (x (σ k) - (φ (σ k) : HmH10 hμ U))‖ := by
      rw [map_sub]
      calc _ = ‖(y (σ k) - hmIota hμ hU (x (σ k))) + (hmIota hμ hU (x (σ k)) -
              hmIota hμ hU (φ (σ k) : HmH10 hμ U))‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h6 := hmIota_norm_le hU (x (σ k) - (φ (σ k) : HmH10 hμ U))
    have h7 : ‖y (σ k) - hmIota hμ hU (x (σ k))‖ < 1 / ((σ k : ℝ) + 1) := by
      rw [← dist_eq_norm, dist_comm]; exact hx2 _
    have h8 : ‖x (σ k) - (φ (σ k) : HmH10 hμ U)‖ < 1 / ((σ k : ℝ) + 1) := by
      rw [← dist_eq_norm]; exact hφ _
    linarith
  have hT : Tendsto (fun k ↦ y (σ k) - hmToL2 hμ U (φ (σ k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm hd ?_
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hσ.tendsto_atTop).const_mul 2
    rw [mul_zero] at this
    exact this
  have hCy : CauchySeq (fun k ↦ y (σ k)) := by
    have e : (fun k ↦ y (σ k)) = (fun k ↦ hmToL2 hμ U (φ (σ k))) +
        (fun k ↦ y (σ k) - hmToL2 hμ U (φ (σ k))) := by
      funext k; simp
    rw [e]
    exact hC.add hT.cauchySeq
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hCy
  exact ⟨a, isClosed_closure.mem_of_tendsto ha (Eventually.of_forall fun k ↦ hy _), σ, hσ, ha⟩

/-- **The Dirichlet resolvent `G_U = ι ι†` is a compact operator** for precompact `U`. -/
theorem hmRes_isCompactOperator [SigmaCompactSpace M] (hU : IsOpen U)
    (hUc : IsCompact (closure U)) : IsCompactOperator (hmRes hμ hU) :=
  (hmIota_isCompactOperator hU hUc).comp_clm (hmIota hμ hU).adjoint

end RicciGeometry
