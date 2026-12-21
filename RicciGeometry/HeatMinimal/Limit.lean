module

public import RicciGeometry.HeatMinimal.Monotone
public import RicciGeometry.HeatMinimal.Exhaustion

/-!
# The minimal heat kernel as a limit of Dirichlet kernels

For an exhaustion `Ω` of `M` by connected precompact open sets with `closure (Ω k) ⊆ Ω (k + 1)`
(`IsHmExhaustion`, the conclusion of `exists_connected_exhaustion`), the Dirichlet kernels
`p_k = hmHeatKer hμ (Ω k)` increase in `k` (`hmHeatKer_exh_mono`, from `hmHeatKer_mono`) and are bounded
at each `(x, y, t)` (`hmHeatKer_exh_bddAbove`): by the domain-uniform chart bound
`hmHeatKer_chart_triple_bound` (with `m = 0`) at the chart balls of `x` and `y`, valid for every `k` such
that `Ω k` contains the two (compact) chart-ball preimages, and by monotonicity for the other `k`.

`minHeatKer hμ Ω x y t := ⨆ k, p_k(x, y, t)` is then the limit of `p_k(x, y, t)`
(`minHeatKer_tendsto`), lies above every `p_k` (`hmHeatKer_le_minHeatKer`), is nonnegative
(`minHeatKer_nonneg`) and symmetric (`minHeatKer_symm`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- An exhaustion by connected open sets with compact closures, `closure (Ω k) ⊆ Ω (k + 1)`, such that
every compact set lies in some `Ω k` (the conclusion of `exists_connected_exhaustion`). -/
def IsHmExhaustion {X : Type*} [TopologicalSpace X] (Ω : ℕ → Set X) : Prop :=
  (∀ k, IsOpen (Ω k) ∧ IsConnected (Ω k) ∧ IsCompact (closure (Ω k)) ∧
    closure (Ω k) ⊆ Ω (k + 1)) ∧ ∀ K, IsCompact K → ∃ k, K ⊆ Ω k

theorem IsHmExhaustion.monotone {X : Type*} [TopologicalSpace X] {Ω : ℕ → Set X}
    (hΩ : IsHmExhaustion Ω) : Monotone Ω :=
  monotone_nat_of_le_succ fun k ↦ subset_closure.trans (hΩ.1 k).2.2.2

theorem IsHmExhaustion.exists_mem {X : Type*} [TopologicalSpace X] {Ω : ℕ → Set X}
    (hΩ : IsHmExhaustion Ω) (x : X) : ∃ k, x ∈ Ω k := by
  obtain ⟨k, hk⟩ := hΩ.2 {x} isCompact_singleton
  exact ⟨k, hk rfl⟩

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [SigmaCompactSpace M]

/-- **The minimal heat kernel**: the supremum of the Dirichlet heat kernels of the `Ω k`. -/
def minHeatKer (hμ : IsRiemannianVolume n M μ) (Ω : ℕ → Set M) (x y : M) (t : ℝ) : ℝ :=
  ⨆ k, hmHeatKer hμ (Ω k) x y t

/-- **Symmetry** (field `symm` of `IsHeatKernel`). -/
theorem minHeatKer_symm (hμ : IsRiemannianVolume n M μ) (Ω : ℕ → Set M) :
    ∀ x y t, 0 < t → minHeatKer hμ Ω x y t = minHeatKer hμ Ω y x t := by
  intro x y t _
  unfold minHeatKer
  congr 1
  funext k
  exact hmHeatKer_symm hμ (Ω k) x y t

variable [ConnectedSpace M]

/-- The Dirichlet kernels of an exhaustion increase. -/
theorem hmHeatKer_exh_mono (hμ : IsRiemannianVolume n M μ) {Ω : ℕ → Set M}
    (hΩ : IsHmExhaustion Ω) (x y : M) (t : ℝ) :
    Monotone fun k ↦ hmHeatKer hμ (Ω k) x y t := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases ht : 0 < t
  · exact hmHeatKer_mono hμ (hΩ.1 k).1 (hΩ.1 k).2.2.1 (hΩ.1 (k + 1)).1 (hΩ.1 (k + 1)).2.2.1
      (hΩ.1 k).2.2.2 x y t ht
  · rw [hmHeatKer_eq_zero hμ (fun h ↦ ht h.2.2), hmHeatKer_eq_zero hμ (fun h ↦ ht h.2.2)]

/-- The preimage of a closed chart ball inside the chart target is compact. -/
theorem hm_isCompact_chart_preimage (x : M) {ε : ℝ}
    (hT : closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target) :
    IsCompact ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm '' closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) ε) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hT)

theorem hm_closedBall_subset_chartΩ (x : M) {ε : ℝ} {V : Set M}
    (hT : closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target)
    (hV : (extChartAt 𝓘(ℝ, 𝔼 n) x).symm '' closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) ε ⊆ V) :
    closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) ε ⊆ chartΩ (n := n) x V := by
  intro z hz
  unfold chartΩ
  exact ⟨hT hz, hV (mem_image_of_mem _ hz)⟩

/-- **The Dirichlet kernels of an exhaustion are bounded** at each `(x, y, t)`. -/
theorem hmHeatKer_exh_bddAbove (hμ : IsRiemannianVolume n M μ) {Ω : ℕ → Set M}
    (hΩ : IsHmExhaustion Ω) (x y : M) (t : ℝ) :
    BddAbove (range fun k ↦ hmHeatKer hμ (Ω k) x y t) := by
  by_cases ht : 0 < t
  swap
  · refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hmHeatKer_eq_zero hμ (fun h ↦ ht h.2.2)).le
  obtain ⟨ε₁, hε₁, h₁⟩ := hm_exists_ball (n := n) (U := (univ : Set M)) isOpen_univ (mem_univ x)
  obtain ⟨ε₂, hε₂, h₂⟩ := hm_exists_ball (n := n) (U := (univ : Set M)) isOpen_univ (mem_univ y)
  have hT₁ : closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) ε₁ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target :=
    h₁.trans inter_subset_left
  have hT₂ : closedBall (extChartAt 𝓘(ℝ, 𝔼 n) y y) ε₂ ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) y).target :=
    h₂.trans inter_subset_left
  obtain ⟨C, hC⟩ := hmHeatKer_chart_triple_bound hμ x y (half_pos hε₁) (half_lt_self hε₁)
    (half_pos hε₂) (half_lt_self hε₂) hT₁ hT₂ ht 0
  obtain ⟨k₀, hk₀⟩ := hΩ.2 _ ((hm_isCompact_chart_preimage x hT₁).union
    (hm_isCompact_chart_preimage y hT₂))
  refine ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine (hmHeatKer_exh_mono hμ hΩ x y t (le_max_left k k₀)).trans ?_
  have hj := hk₀.trans (hΩ.monotone (le_max_right k k₀))
  have hq : ((extChartAt 𝓘(ℝ, 𝔼 n) x x, extChartAt 𝓘(ℝ, 𝔼 n) y y), t) ∈
      (closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x x) (ε₁ / 2) ×ˢ
        closedBall (extChartAt 𝓘(ℝ, 𝔼 n) y y) (ε₂ / 2)) ×ˢ Ici t :=
    ⟨⟨mem_closedBall_self (half_pos hε₁).le, mem_closedBall_self (half_pos hε₂).le⟩,
      self_mem_Ici⟩
  have hb := hC (Ω (max k k₀)) (hΩ.1 _).1 (hΩ.1 _).2.2.1
    (hm_closedBall_subset_chartΩ x hT₁ (subset_union_left.trans hj))
    (hm_closedBall_subset_chartΩ y hT₂ (subset_union_right.trans hj)) _ hq
  simp only [norm_iteratedFDeriv_zero, extChartAt_to_inv, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

/-- `p_k(x, y, t) → minHeatKer(x, y, t)`. -/
theorem minHeatKer_tendsto (hμ : IsRiemannianVolume n M μ) {Ω : ℕ → Set M}
    (hΩ : IsHmExhaustion Ω) (x y : M) (t : ℝ) :
    Tendsto (fun k ↦ hmHeatKer hμ (Ω k) x y t) atTop (𝓝 (minHeatKer hμ Ω x y t)) :=
  tendsto_atTop_ciSup (hmHeatKer_exh_mono hμ hΩ x y t) (hmHeatKer_exh_bddAbove hμ hΩ x y t)

/-- `p_k ≤ minHeatKer`. -/
theorem hmHeatKer_le_minHeatKer (hμ : IsRiemannianVolume n M μ) {Ω : ℕ → Set M}
    (hΩ : IsHmExhaustion Ω) (k : ℕ) (x y : M) (t : ℝ) :
    hmHeatKer hμ (Ω k) x y t ≤ minHeatKer hμ Ω x y t :=
  le_ciSup (hmHeatKer_exh_bddAbove hμ hΩ x y t) k

/-- **Nonnegativity.** -/
theorem minHeatKer_nonneg (hμ : IsRiemannianVolume n M μ) {Ω : ℕ → Set M}
    (hΩ : IsHmExhaustion Ω) : ∀ x y t, 0 ≤ minHeatKer hμ Ω x y t := fun x y t ↦
  (hmHeatKer_nonneg hμ (hΩ.1 0).1 (hΩ.1 0).2.2.1 x y t).trans
    (hmHeatKer_le_minHeatKer hμ hΩ 0 x y t)

end RicciGeometry
