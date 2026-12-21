module

public import RicciGeometry.HodgeAnalysis.AtlasNormH1
public import RicciGeometry.Analysis.RellichL2

/-!
# Bounded sequences in `L² ∩ H¹` have `L²`-Cauchy subsequences (closed manifolds)

Let `P` be a chart-ball atlas on a closed manifold with
Riemannian volume `μ`.  If smooth `p`-forms `β k` satisfy `∫ |β k|² ≤ B` and `∫ |∇β k|² ≤ B`, then a
subsequence is `L²`-Cauchy (`harmFin_cauchy_subseq`).  The proof applies the Euclidean Rellich
theorem to each of the finitely many components `atlasComp P i I (β k)` (supported in the fixed
ball `closedBall 0 (‖ctr i‖ + rad i)`), extracts a common subsequence by a finite diagonal argument
and returns to forms by the lower `L²` bound of `exists_atlas_L2_equiv`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume)

/-- Finite diagonal extraction: a family of subsequence-stable properties indexed by a finite type
is simultaneously realised along one subsequence. -/
theorem harmFin_exists_subseq_forall {ι : Type*} [Finite ι] (Q : ι → (ℕ → ℕ) → Prop)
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

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

theorem atlasComp_sub (P : ChartPOU n M) {p : ℕ} (i : Fin P.N) (I : Set.powersetCard (Fin n) p)
    (a b : Form (𝔼 n) M p) (y : 𝔼 n) :
    atlasComp P i I (a - b) y = atlasComp P i I a y - atlasComp P i I b y := by
  unfold atlasComp
  by_cases hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target
  · simp only [indicator_of_mem hy, chartRep_sub, ContinuousAlternatingMap.sub_apply, mul_sub]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_notMem hy, sub_self]

/-- Rellich for one component of a sequence of smooth forms. -/
theorem harmFin_component_cauchy_aux (P : ChartPOU n M) {p : ℕ}
    (i : Fin P.N) (I : Set.powersetCard (Fin n) p) (β : ℕ → Form (𝔼 n) M p)
    (hsm : ∀ k, IsSmoothForm (β k)) {B : ℝ}
    (hl2 : ∀ k, ∫ y, atlasComp P i I (β k) y ^ 2 ≤ B)
    (hg : ∀ k, ∫ y, ‖fderiv ℝ (atlasComp P i I (β k)) y‖ ^ 2 ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ y, (atlasComp P i I (β (σ k)) y - atlasComp P i I (β (σ l)) y) ^ 2 < ε := by
  have hsupp : ∀ k y, y ∉ closedBall (0 : 𝔼 n) (‖P.ctr i‖ + P.rad i) →
      atlasComp P i I (β k) y = 0 := by
    intro k y hy
    refine atlasComp_eq_zero_of_notMem P i I (β k) fun hy' ↦ hy ?_
    rw [mem_closedBall, dist_zero_right]
    have := mem_closedBall_iff_norm.1 hy'
    calc ‖y‖ = ‖(y - P.ctr i) + P.ctr i‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - P.ctr i‖ + ‖P.ctr i‖ := norm_add_le _ _
      _ ≤ P.rad i + ‖P.ctr i‖ := by linarith
      _ = _ := add_comm _ _
  exact RellichL2.exists_strictMono_integral_sq_cauchy
    (u := fun k ↦ atlasComp P i I (β k))
    (fun k ↦ contDiff_atlasComp P i I (β k) (hsm k)) hsupp hl2 hg

/-- A single component is bounded in `L²` and `H¹` along a bounded sequence, and then has an
`L²`-Cauchy subsequence. -/
theorem harmFin_component_cauchy (hμ : IsRiemannianVolume n M μ) (P : ChartPOU n M) {p : ℕ}
    (i : Fin P.N) (I : Set.powersetCard (Fin n) p) {B : ℝ} (β : ℕ → Form (𝔼 n) M p)
    (hsm : ∀ k, IsSmoothForm (β k)) (h0 : ∀ k, ∫ z, formInner (β k z) (β k z) ∂μ ≤ B)
    (h1 : ∀ k, ∫ z, covNormSq (β k) z ∂μ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ y, (atlasComp P i I (β (σ k)) y - atlasComp P i I (β (σ l)) y) ^ 2 < ε := by
  obtain ⟨c, C, hc, hC, hL2⟩ := exists_atlas_L2_equiv P hμ p
  obtain ⟨C', hC'0, hH1⟩ := exists_atlas_H1_bound hμ P p
  have hnn : ∀ k, 0 ≤ ∫ z, formInner (β k z) (β k z) ∂μ := fun k ↦
    integral_nonneg fun z ↦ formInner_self_nonneg _
  have hnn' : ∀ k, 0 ≤ ∫ z, covNormSq (β k) z ∂μ := fun k ↦
    integral_nonneg fun z ↦ covNormSq_nonneg _ z
  have hB : 0 ≤ B := (hnn 0).trans (h0 0)
  refine harmFin_component_cauchy_aux P i I β hsm (B := max (C * B) (C' * (B + B))) ?_ ?_
  · intro k
    refine le_trans ?_ (le_max_left _ _)
    calc ∫ y, atlasComp P i I (β k) y ^ 2
        ≤ ∑ i : Fin P.N, ∑ I : Set.powersetCard (Fin n) p, ∫ y, (atlasComp P i I (β k) y) ^ 2 := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin P.N ↦
            ∑ I : Set.powersetCard (Fin n) p, ∫ y, (atlasComp P i I (β k) y) ^ 2)
            (fun j _ ↦ Finset.sum_nonneg fun J _ ↦ integral_nonneg fun y ↦ sq_nonneg _)
            (Finset.mem_univ i))
          exact Finset.single_le_sum (f := fun I : Set.powersetCard (Fin n) p ↦
            ∫ y, (atlasComp P i I (β k) y) ^ 2) (fun J _ ↦ integral_nonneg fun y ↦ sq_nonneg _)
            (Finset.mem_univ I)
      _ ≤ C * ∫ z, formInner (β k z) (β k z) ∂μ := (hL2 (β k) (hsm k)).2
      _ ≤ C * B := mul_le_mul_of_nonneg_left (h0 k) hC.le
  · intro k
    refine le_trans ?_ (le_max_right _ _)
    calc ∫ y, ‖fderiv ℝ (atlasComp P i I (β k)) y‖ ^ 2
        ≤ ∑ i : Fin P.N, ∑ I : Set.powersetCard (Fin n) p,
          ∫ y, ‖fderiv ℝ (atlasComp P i I (β k)) y‖ ^ 2 := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin P.N ↦
            ∑ I : Set.powersetCard (Fin n) p, ∫ y, ‖fderiv ℝ (atlasComp P i I (β k)) y‖ ^ 2)
            (fun j _ ↦ Finset.sum_nonneg fun J _ ↦ integral_nonneg fun y ↦ sq_nonneg _)
            (Finset.mem_univ i))
          exact Finset.single_le_sum (f := fun I : Set.powersetCard (Fin n) p ↦
            ∫ y, ‖fderiv ℝ (atlasComp P i I (β k)) y‖ ^ 2)
            (fun J _ ↦ integral_nonneg fun y ↦ sq_nonneg _) (Finset.mem_univ I)
      _ ≤ C' * (∫ z, covNormSq (β k) z ∂μ + ∫ z, formInner (β k z) (β k z) ∂μ) := hH1 _ (hsm k)
      _ ≤ C' * (B + B) := mul_le_mul_of_nonneg_left (add_le_add (h1 k) (h0 k)) hC'0

/-- **Rellich on a closed manifold.** A sequence of smooth `p`-forms bounded in `L²` and with
`∫ |∇β k|²` bounded has a subsequence that is Cauchy in `L²(M)`. -/
theorem harmFin_cauchy_subseq (hμ : IsRiemannianVolume n M μ) (P : ChartPOU n M) {p : ℕ} {B : ℝ}
    (β : ℕ → Form (𝔼 n) M p) (hsm : ∀ k, IsSmoothForm (β k))
    (h0 : ∀ k, ∫ z, formInner (β k z) (β k z) ∂μ ≤ B)
    (h1 : ∀ k, ∫ z, covNormSq (β k) z ∂μ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ z, formInner ((β (φ k) - β (φ l)) z) ((β (φ k) - β (φ l)) z) ∂μ < ε := by
  obtain ⟨c, C, hc, hC, hL2⟩ := exists_atlas_L2_equiv P hμ p
  classical
  let ι := Fin P.N × Set.powersetCard (Fin n) p
  let Q : ι → (ℕ → ℕ) → Prop := fun a f ↦ ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
    ∫ y, (atlasComp P a.1 a.2 (β (f k)) y - atlasComp P a.1 a.2 (β (f l)) y) ^ 2 < ε
  have hmono : ∀ a (f σ : ℕ → ℕ), Q a f → StrictMono σ → Q a (f ∘ σ) := by
    intro a f σ hQ hσ ε hε
    obtain ⟨N, hN⟩ := hQ ε hε
    exact ⟨N, fun k hk l hl ↦ hN _ (hk.trans (hσ.id_le k)) _ (hl.trans (hσ.id_le l))⟩
  have hstep : ∀ a (f : ℕ → ℕ), StrictMono f → ∃ σ, StrictMono σ ∧ Q a (f ∘ σ) := by
    intro a f hf
    obtain ⟨σ, hσ, h⟩ := harmFin_component_cauchy hμ P a.1 a.2 (β := fun k ↦ β (f k))
      (fun k ↦ hsm _) (fun k ↦ h0 _) (fun k ↦ h1 _)
    exact ⟨σ, hσ, h⟩
  obtain ⟨φ, hφ, hQ⟩ := harmFin_exists_subseq_forall Q hmono hstep
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  have hε' : 0 < c * ε / (m + 1) := by positivity
  choose N hN using fun a ↦ hQ a (c * ε / (m + 1)) hε'
  refine ⟨Finset.univ.sup N, fun k hk l hl ↦ ?_⟩
  have hk' : ∀ a, N a ≤ k := fun a ↦ (Finset.le_sup (Finset.mem_univ a)).trans hk
  have hl' : ∀ a, N a ≤ l := fun a ↦ (Finset.le_sup (Finset.mem_univ a)).trans hl
  have hdsm : IsSmoothForm (β (φ k) - β (φ l)) := (hsm _).sub (hsm _)
  have hlow := (hL2 _ hdsm).1
  have hsum : ∑ i : Fin P.N, ∑ I : Set.powersetCard (Fin n) p,
      ∫ y, (atlasComp P i I (β (φ k) - β (φ l)) y) ^ 2 ≤ m * (c * ε / (m + 1)) := by
    rw [← Fintype.sum_prod_type' (f := fun i I ↦
      ∫ y, (atlasComp P i I (β (φ k) - β (φ l)) y) ^ 2)]
    calc _ ≤ ∑ _a : ι, c * ε / (m + 1) := Finset.sum_le_sum fun a _ ↦ by
          simp only [atlasComp_sub]
          exact (hN a k (hk' a) l (hl' a)).le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : c * ∫ z, formInner ((β (φ k) - β (φ l)) z) ((β (φ k) - β (φ l)) z) ∂μ < c * ε := by
    refine lt_of_le_of_lt (hlow.trans hsum) ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hc hε, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  exact lt_of_mul_lt_mul_left this hc.le

end RicciGeometry
