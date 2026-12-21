module

public import RicciGeometry.HeatMinimal.KernelVectorBound

/-!
# Evaluation bounds for powers of the resolvent

`hmEval_bound`: for `h ∈ L²(U)` and `N ≥ N₀`, the function `G^N h` (`G = hmRes`) has, in a chart
ball with `closedBall y₀ ε ⊆ chartΩ x₀ U`, a `C^m` representative on `ball y₀ ρ` whose derivatives
up to order `m` are bounded on `closedBall y₀ ρ` by `C ‖h‖`, with `N₀` and `C` independent of
`U`, `N` and `h`.  (No eigendata is needed.)

The weak tuple is `t_j = (δ^j r)_0` where `r_k = G^{N-k} h` and `(δ r)_k = r_k - r_{k+1}`; then
`G (δ^j r)_{k+1} = (δ^j r)_k`, so `Δ t_j = t_{j+1}` weakly, and `‖t_j‖ ≤ 2^j ‖h‖`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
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
  {hμ : IsRiemannianVolume n M μ} {U : Set M}

/-- Iterated forward differences: `(δ^0 r)_k = r_k`, `(δ^{j+1} r)_k = (δ^j r)_k - (δ^j r)_{k+1}`. -/
def hmDiffSeq {α : Type*} [Sub α] (r : ℕ → α) : ℕ → ℕ → α
  | 0 => r
  | j + 1 => fun k ↦ hmDiffSeq r j k - hmDiffSeq r j (k + 1)

theorem hmDiffSeq_succ {α : Type*} [Sub α] (r : ℕ → α) (j k : ℕ) :
    hmDiffSeq r (j + 1) k = hmDiffSeq r j k - hmDiffSeq r j (k + 1) := rfl

/-- `r_k = G^{N-k} h`. -/
def hmResSeq (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) (N : ℕ) (h : HmL2 μ U) (k : ℕ) :
    HmL2 μ U :=
  ((hmRes hμ hU) ^ (N - k)) h

variable {hU : IsOpen U}

theorem hmRes_pow_norm_le (m : ℕ) (h : HmL2 μ U) : ‖((hmRes hμ hU) ^ m) h‖ ≤ ‖h‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    exact ((hmRes hμ hU).le_opNorm _).trans
      ((mul_le_mul (hmRes_norm_le_one hU) ih (norm_nonneg _) zero_le_one).trans (by simp))

theorem hmResSeq_norm_le (N : ℕ) (h : HmL2 μ U) (k : ℕ) : ‖hmResSeq hμ hU N h k‖ ≤ ‖h‖ :=
  hmRes_pow_norm_le _ _

theorem hmResSeq_rel (N : ℕ) (h : HmL2 μ U) {k : ℕ} (hk : k + 1 ≤ N) :
    hmRes hμ hU (hmResSeq hμ hU N h (k + 1)) = hmResSeq hμ hU N h k := by
  have e : N - k = (N - (k + 1)) + 1 := by omega
  simp only [hmResSeq]
  rw [e, pow_succ']
  rfl

theorem hmDiffSeq_rel {r : ℕ → HmL2 μ U} {N : ℕ}
    (hr : ∀ k, k + 1 ≤ N → hmRes hμ hU (r (k + 1)) = r k) :
    ∀ (j k : ℕ), k + j + 1 ≤ N → hmRes hμ hU (hmDiffSeq r j (k + 1)) = hmDiffSeq r j k := by
  intro j
  induction j with
  | zero => intro k hk; exact hr k (by omega)
  | succ j ih =>
    intro k hk
    rw [hmDiffSeq_succ, hmDiffSeq_succ, map_sub, ih k (by omega), ih (k + 1) (by omega)]

theorem hmDiffSeq_norm_le {r : ℕ → HmL2 μ U} {c : ℝ} (hr : ∀ k, ‖r k‖ ≤ c) :
    ∀ (j k : ℕ), ‖hmDiffSeq r j k‖ ≤ 2 ^ j * c := by
  intro j
  induction j with
  | zero =>
    intro k
    show ‖r k‖ ≤ 2 ^ 0 * c
    rw [pow_zero, one_mul]
    exact hr k
  | succ j ih =>
    intro k
    rw [hmDiffSeq_succ]
    calc ‖hmDiffSeq r j k - hmDiffSeq r j (k + 1)‖
        ≤ ‖hmDiffSeq r j k‖ + ‖hmDiffSeq r j (k + 1)‖ := norm_sub_le _ _
      _ ≤ 2 ^ j * c + 2 ^ j * c := add_le_add (ih k) (ih (k + 1))
      _ = 2 ^ (j + 1) * c := by ring

theorem hmDiffSeq_ae (r : ℕ → HmL2 μ U) :
    ∀ (j k : ℕ), (⇑(hmDiffSeq r j k) : M → ℝ) =ᵐ[μ.restrict U]
      hmDiffSeq (fun k ↦ (⇑(r k) : M → ℝ)) j k := by
  intro j
  induction j with
  | zero => intro k; exact EventuallyEq.rfl
  | succ j ih =>
    intro k
    rw [hmDiffSeq_succ, hmDiffSeq_succ]
    exact (Lp.coeFn_sub _ _).trans ((ih k).sub (ih (k + 1)))

/-- The tuple `(t_j)` built from `r_k = G^{N-k} h` is a weak tuple in every chart. -/
theorem hmEval_isWeak (hU : IsOpen U) (x₀ : M) (N : ℕ) (h : HmL2 μ U) (J : ℕ) (hJ : J + 2 ≤ N)
    {B : Set (𝔼 n)} (hB : B ⊆ chartΩ (n := n) x₀ U) :
    IsWeakTuple (chartA x₀) (fun y ↦ √(chartGram x₀ y).det) B J
      (fun j ↦ hmDiffSeq (fun k ↦ (⇑(hmResSeq hμ hU N h k) : M → ℝ)) j 0 ∘
        (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)
      (fun j ↦ hmChartGrad x₀ ((hmIota hμ hU).adjoint (hmDiffSeq (hmResSeq hμ hU N h) j 1))) := by
  set a := hmDiffSeq (hmResSeq hμ hU N h) with ha
  set A := hmDiffSeq (fun k ↦ (⇑(hmResSeq hμ hU N h k) : M → ℝ)) with hA
  have hrel : ∀ j k, k + j + 1 ≤ N → hmRes hμ hU (a j (k + 1)) = a j k :=
    hmDiffSeq_rel (fun k hk ↦ hmResSeq_rel N h hk)
  have hAa : ∀ j k, A j k =ᵐ[μ.restrict U] ⇑(a j k) := fun j k ↦
    (hmDiffSeq_ae (hmResSeq hμ hU N h) j k).symm
  -- every `a j k` with `k + j + 1 ≤ N` is `ι` of `ι† (a j (k+1))`
  have hspec : ∀ j k, k + j + 1 ≤ N →
      HasWeakGradOn (chartΩ (n := n) x₀ U) (A j k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm)
        (hmChartGrad x₀ ((hmIota hμ hU).adjoint (a j (k + 1)))) ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2 (A j k ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) := fun j k hk ↦ by
    have := hmChartGrad_spec hU x₀ ((hmIota hμ hU).adjoint (a j (k + 1))) (u := A j k)
      ((hAa j k).trans (by rw [← hrel j k hk]; rfl))
    exact ⟨this.1, this.2.1⟩
  refine ⟨fun j hj ↦ hm_hasWeakGradOn_mono (hspec j 0 (by omega)).1 hB, fun j hj ψ hψ ↦ ?_⟩
  have hψ' := hψ.mono hB
  have hres := hmChart_res_explicit hU x₀ (a j 1) (u := A j 0) (F := A j 1)
    ((hAa j 0).trans (by rw [← hrel j 0 (by omega)])) (hAa j 1) (hspec j 1 (by omega)).2 ψ hψ'
  refine hres.trans ?_
  congr 1

/-- **Tuple bound for the resolvent powers.** -/
theorem hmEval_tuple_bound (hμ : IsRiemannianVolume n M μ) (x₀ : M) {y₀ : 𝔼 n} {ε : ℝ}
    (hKT : closedBall y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set M) (hU : IsOpen U) (N : ℕ), J + 2 ≤ N →
      closedBall y₀ ε ⊆ chartΩ (n := n) x₀ U → ∀ h : HmL2 μ U,
      (∀ j ≤ J, MemLp (hmDiffSeq (fun k ↦ (⇑(hmResSeq hμ hU N h k) : M → ℝ)) j 0 ∘
          (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict (ball y₀ ε)) ∧
        MemLp (hmChartGrad x₀ ((hmIota hμ hU).adjoint (hmDiffSeq (hmResSeq hμ hU N h) j 1))) 2
          (volume.restrict (ball y₀ ε))) ∧
      ∑ j ∈ Finset.range (J + 1),
        ((eLpNorm (hmDiffSeq (fun k ↦ (⇑(hmResSeq hμ hU N h k) : M → ℝ)) j 0 ∘
            (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2 (volume.restrict (ball y₀ ε))).toReal +
          (eLpNorm (hmChartGrad x₀ ((hmIota hμ hU).adjoint (hmDiffSeq (hmResSeq hμ hU N h) j 1)))
            2 (volume.restrict (ball y₀ ε))).toReal)
        ≤ C * ‖h‖ := by
  have hK : IsCompact (closedBall y₀ ε) := isCompact_closedBall _ _
  obtain ⟨D, hD0, hD⟩ := hmChart_bound hμ x₀ hK hKT
  refine ⟨∑ j ∈ Finset.range (J + 1), 2 * (√D * 2 ^ j), Finset.sum_nonneg fun j _ ↦ by positivity,
    fun U hU N hJ hKΩ h ↦ ?_⟩
  set a := hmDiffSeq (hmResSeq hμ hU N h) with ha
  set A := hmDiffSeq (fun k ↦ (⇑(hmResSeq hμ hU N h k) : M → ℝ)) with hA
  have hrel : ∀ j k, k + j + 1 ≤ N → hmRes hμ hU (a j (k + 1)) = a j k :=
    hmDiffSeq_rel (fun k hk ↦ hmResSeq_rel N h hk)
  have hAa : ∀ j k, A j k =ᵐ[μ.restrict U] ⇑(a j k) := fun j k ↦
    (hmDiffSeq_ae (hmResSeq hμ hU N h) j k).symm
  have hnorm : ∀ j k, ‖a j k‖ ≤ 2 ^ j * ‖h‖ :=
    hmDiffSeq_norm_le (fun k ↦ hmResSeq_norm_le N h k)
  have hio : ∀ j ≤ J, hmIota hμ hU ((hmIota hμ hU).adjoint (a j 1)) = a j 0 := fun j hj ↦
    hrel j 0 (by omega)
  have hspec : ∀ j ≤ J, MemLpLoc (chartΩ (n := n) x₀ U) 2
        (A j 0 ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2
        (hmChartGrad x₀ ((hmIota hμ hU).adjoint (a j 1))) := fun j hj ↦ by
    have := hmChartGrad_spec hU x₀ ((hmIota hμ hU).adjoint (a j 1)) (u := A j 0)
      ((hAa j 0).trans (by rw [hio j hj]))
    exact ⟨this.2.1, this.2.2.1⟩
  have hwj : ∀ j ≤ J, ‖(hmIota hμ hU).adjoint (a j 1)‖ ≤ 2 ^ j * ‖h‖ := fun j hj ↦ by
    have h1 := hmRes_inner_self (hμ := hμ) hU (a j 1)
    rw [hrel j 0 (by omega)] at h1
    have h2 : ‖(hmIota hμ hU).adjoint (a j 1)‖ ^ 2 ≤ (2 ^ j * ‖h‖) ^ 2 := by
      rw [← h1]
      refine (real_inner_le_norm _ _).trans ?_
      rw [sq]
      exact mul_le_mul (hnorm j 0) ((hnorm j 1)) (norm_nonneg _) (by positivity)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
  have hmem : ∀ j ≤ J, MemLp (A j 0 ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2
        (volume.restrict (closedBall y₀ ε)) ∧
      MemLp (hmChartGrad x₀ ((hmIota hμ hU).adjoint (a j 1))) 2
        (volume.restrict (closedBall y₀ ε)) := fun j hj ↦
    ⟨(hspec j hj).1 _ hKΩ hK, (hspec j hj).2 _ hKΩ hK⟩
  have hterm : ∀ j ≤ J, (eLpNorm (A j 0 ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2
            (volume.restrict (ball y₀ ε))).toReal +
          (eLpNorm (hmChartGrad x₀ ((hmIota hμ hU).adjoint (a j 1))) 2
            (volume.restrict (ball y₀ ε))).toReal ≤ 2 * (√D * 2 ^ j) * ‖h‖ := fun j hj ↦ by
    have hb := hD U hU hKΩ ((hmIota hμ hU).adjoint (a j 1)) (A j 0)
      ((hAa j 0).trans (by rw [hio j hj]))
    have hX : D * ‖(hmIota hμ hU).adjoint (a j 1)‖ ^ 2 ≤ (√D * (2 ^ j * ‖h‖)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD0]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hwj j hj) 2) hD0
    have hsq : √(D * ‖(hmIota hμ hU).adjoint (a j 1)‖ ^ 2) ≤ √D * (2 ^ j * ‖h‖) := by
      rw [← Real.sqrt_sq (show 0 ≤ √D * (2 ^ j * ‖h‖) by positivity)]
      exact Real.sqrt_le_sqrt hX
    have h1 := hm_eLpNorm_sub_le (ball_subset_closedBall) (hmem j hj).1
      (X := D * ‖(hmIota hμ hU).adjoint (a j 1)‖ ^ 2)
      (by simpa only [Function.comp, Real.norm_eq_abs, sq_abs] using hb.2)
    have h2 := hm_eLpNorm_sub_le (ball_subset_closedBall) (hmem j hj).2
      (X := D * ‖(hmIota hμ hU).adjoint (a j 1)‖ ^ 2) hb.1
    nlinarith [h1, h2, hsq]
  refine ⟨fun j hj ↦ ⟨(hmem j hj).1.mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl),
    (hmem j hj).2.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)⟩, ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj ↦ hterm j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

/-- **Evaluation bound for powers of the resolvent (`hmEval_bound`).**  There are `N₀` and `C`,
independent of `U`, `N ≥ N₀` and `h`, such that `G^N h ∘ Ψ` has a `C^m` representative on
`ball y₀ ρ` with `‖D^i f‖ ≤ C ‖h‖` on `closedBall y₀ ρ` for `i ≤ m`. -/
theorem hmEval_bound (hμ : IsRiemannianVolume n M μ) (x₀ : M) {y₀ : 𝔼 n} {ε ρ : ℝ}
    (hρ : 0 < ρ) (hρε : ρ < ε) (hKT : closedBall y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (m : ℕ) :
    ∃ (N₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (U : Set M) (hU : IsOpen U),
      closedBall y₀ ε ⊆ chartΩ (n := n) x₀ U → ∀ N ≥ N₀, ∀ (h : HmL2 μ U) (v : M → ℝ),
      v =ᵐ[μ.restrict U] ⇑(((hmRes hμ hU) ^ N) h) →
      ∃ f : (𝔼 n) → ℝ, ContDiff ℝ m f ∧
        (∀ᵐ y, y ∈ ball y₀ ρ → f y = v ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) ∧
        ∀ i ≤ m, ∀ y ∈ closedBall y₀ ρ, ‖iteratedFDeriv ℝ i f y‖ ≤ C * ‖h‖ := by
  have hBT : ball y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := ball_subset_closedBall.trans hKT
  have hA : ContDiffOn ℝ ∞ (chartA x₀) (ball y₀ ε) := (contDiffOn_chartA x₀).mono hBT
  have hell : ∀ K ⊆ ball y₀ ε, IsCompact K →
      ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪chartA x₀ x ξ, ξ⟫ := fun K hK hc ↦
    exists_elliptic_chartA x₀ hc (hK.trans hBT)
  have ha : ContDiffOn ℝ ∞ (fun y ↦ √(chartGram x₀ y).det) (ball y₀ ε) :=
    (contDiffOn_sqrt_det_chartGram x₀).mono hBT
  obtain ⟨J, C₁, hJ⟩ := localTuple_estimate hA hell ha hρ hρε m
  obtain ⟨C₂, hC₂0, hC₂⟩ := hmEval_tuple_bound hμ x₀ hKT J
  refine ⟨J + 2, max C₁ 0 * C₂, mul_nonneg (le_max_right _ _) hC₂0,
    fun U hU hKΩ N hN h v hv ↦ ?_⟩
  have hBΩ : ball y₀ ε ⊆ chartΩ (n := n) x₀ U := ball_subset_closedBall.trans hKΩ
  obtain ⟨hL, hsum⟩ := hC₂ U hU N hN hKΩ h
  obtain ⟨f, hf, hae, hb⟩ := hJ _ _ (hmEval_isWeak hU x₀ N h J hN hBΩ) hL
  refine ⟨f, hf, ?_, fun i hi y hy ↦ ?_⟩
  · have hv' : v =ᵐ[μ.restrict U] ⇑(hmResSeq hμ hU N h 0) := by
      simpa [hmResSeq] using hv
    filter_upwards [hae, hm_ae_chart hμ hU x₀ hv'] with y h1 h2 hy
    rw [h1 hy, h2 (hBΩ (ball_subset_ball hρε.le hy))]
    rfl
  · refine (hb i hi y hy).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
      (Finset.sum_nonneg fun j _ ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (le_max_right _ _)

/-- Pointwise form of `hmEval_bound`: if the representative `v` is continuous in the chart ball,
then `|v ∘ Ψ| ≤ C ‖h‖` there. -/
theorem hmEval_bound_pointwise (hμ : IsRiemannianVolume n M μ) (x₀ : M) {y₀ : 𝔼 n} {ε ρ : ℝ}
    (hρ : 0 < ρ) (hρε : ρ < ε) (hKT : closedBall y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ (N₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (U : Set M) (hU : IsOpen U),
      closedBall y₀ ε ⊆ chartΩ (n := n) x₀ U → ∀ N ≥ N₀, ∀ (h : HmL2 μ U) (v : M → ℝ),
      v =ᵐ[μ.restrict U] ⇑(((hmRes hμ hU) ^ N) h) →
      ContinuousOn (fun y ↦ v ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (ball y₀ ρ) →
      ∀ y ∈ ball y₀ ρ, |v ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)| ≤ C * ‖h‖ := by
  obtain ⟨N₀, C, hC0, hC⟩ := hmEval_bound hμ x₀ hρ hρε hKT 0
  refine ⟨N₀, C, hC0, fun U hU hKΩ N hN h v hv hcont y hy ↦ ?_⟩
  obtain ⟨f, hf, hae, hb⟩ := hC U hU hKΩ N hN h v hv
  have heq : EqOn f (fun y ↦ v ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (ball y₀ ρ) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball
      hf.continuous.continuousOn hcont
    exact (ae_restrict_iff' measurableSet_ball).2 hae
  have h1 := hb 0 le_rfl y (ball_subset_closedBall hy)
  rw [norm_iteratedFDeriv_zero, heq hy, Real.norm_eq_abs] at h1
  exact h1

end RicciGeometry
