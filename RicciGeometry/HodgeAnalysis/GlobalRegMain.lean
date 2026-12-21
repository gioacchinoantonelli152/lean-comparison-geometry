module

public import RicciGeometry.HodgeAnalysis.GlobalRegNorm
public import RicciGeometry.HodgeAnalysis.GlobalRegPOU

/-!
# From chart-local regularity to `HodgeRegularity`

* `HodgeRegData`: the hypotheses of `HodgeRegularity` on `(γ_k, ζ)`;
* `LocalRegConclusion n μ` (theorem-shaped hypothesis):
  for every `HodgeRegData` and every `x₀` there are a radius `r` and functions `ũ_K`, smooth on the
  open chart ball, with `∫_ball (b_K^k - ũ_K)² → 0` for the frame components `b_K^k = chartComp x₀ K (γ k)`;
* `gr_exists_glue`: under the local conclusion at every point, the pieces glue (partition of unity
  `χ_i`, test forms `∑_K (χ_i ∘ Ψ_i) ũ^i_K e^K`) to a smooth form `γlim` with `γ_k → γlim` in `L²(M)`;
* `hodgeRegularity_of_local`: `LocalRegConclusion n μ → HodgeRegularity n μ`.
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

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- The hypotheses of `HodgeRegularity` on a sequence `γ_k` and a form `ζ`. -/
def HodgeRegData (μ : Measure M) {q : ℕ} (γ : ℕ → Form (𝔼 n) M q) (ζ : Form (𝔼 n) M q) : Prop :=
  (∀ k, IsSmoothForm (γ k)) ∧ IsSmoothForm ζ ∧
    (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x, formInner ((γ k - γ l) x) ((γ k - γ l) x) ∂μ < ε) ∧
    (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, hodgeDirichlet μ q (γ k - γ l) < ε) ∧
    (∀ φ : Form (𝔼 n) M q, IsSmoothForm φ →
      Tendsto (fun k ↦ solveDirichlet μ q (γ k) φ - ∫ x, formInner (ζ x) (φ x) ∂μ) atTop
        (𝓝 0))

variable (n) in
/-- **Chart-local regularity** (theorem-shaped hypothesis, conditional).  For `HodgeRegData` and every
`x₀`: on a small chart ball (with closure inside the chart target) the frame components
`b_K^k = chartComp x₀ K (γ k)` converge in `L²(ball)` to functions `ũ_K` that are smooth on the open
ball. -/
def LocalRegConclusion (μ : Measure M) : Prop :=
  ∀ (q : ℕ) (γ : ℕ → Form (𝔼 n) M q) (ζ : Form (𝔼 n) M q), HodgeRegData μ γ ζ →
    ∀ x₀ : M, ∃ r : ℝ, 0 < r ∧
      closedBall (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∧
      ∃ ũ : Set.powersetCard (Fin n) q → (𝔼 n) → ℝ,
        (∀ K, ContDiffOn ℝ ∞ (ũ K) (ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r)) ∧
        ∀ K, (∀ k, IntegrableOn (fun y ↦ (chartComp x₀ K (γ k) y - ũ K y) ^ 2)
            (ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r)) ∧
          Tendsto (fun k ↦ ∫ y in ball (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x₀) r,
            (chartComp x₀ K (γ k) y - ũ K y) ^ 2) atTop (𝓝 0)

/-- The chart-local conclusion on the ball of radius `R` about `x`, for functions `ũ`. -/
def GRBall {q : ℕ} (x : M) (γ : ℕ → Form (𝔼 n) M q) (R : ℝ)
    (ũ : Set.powersetCard (Fin n) q → (𝔼 n) → ℝ) : Prop :=
  ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) R ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x).target ∧
    (∀ K, ContDiffOn ℝ ∞ (ũ K) (ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) R)) ∧
    ∀ K, (∀ k, IntegrableOn (fun y ↦ (chartComp x K (γ k) y - ũ K y) ^ 2)
        (ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) R)) ∧
      Tendsto (fun k ↦ ∫ y in ball (extChartAt 𝓘(ℝ, 𝔼 n) x x) R,
        (chartComp x K (γ k) y - ũ K y) ^ 2) atTop (𝓝 0)

/-- **Gluing.**  If every point has a chart ball on which the frame components of `γ_k` converge in
`L²` to smooth functions, there is a smooth form `γlim` with `∫_M |γ_k - γlim|² → 0`. -/
theorem gr_exists_glue [CompactSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {q : ℕ}
    {γ : ℕ → Form (𝔼 n) M q} (hγ : ∀ k, IsSmoothForm (γ k))
    (hloc : ∀ x : M, ∃ R : ℝ, 0 < R ∧ ∃ ũ, GRBall x γ R ũ) :
    ∃ γlim : Form (𝔼 n) M q, IsSmoothForm γlim ∧
      Tendsto (fun k ↦ ∫ x, formInner ((γ k - γlim) x) ((γ k - γlim) x) ∂μ) atTop (𝓝 0) := by
  obtain ⟨P, hctr, hP⟩ := exists_chartPOU_of (n := n) (M := M)
    (fun x r ↦ ∃ ũ, GRBall x γ (2 * r) ũ) fun x ↦ by
      obtain ⟨R, hR, ũ, hu⟩ := hloc x
      refine ⟨R / 2, by positivity, ?_, ũ, ?_⟩
      · rw [show 2 * (R / 2) = R by ring]; exact hu.1
      · rw [show 2 * (R / 2) = R by ring]; exact hu
  choose u hu using hP
  have hB : ∀ i, ball (P.ctr i) (2 * P.rad i) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).target := by
    intro i; rw [hctr i]; exact (hu i).1
  have hu1 : ∀ i K, ContDiffOn ℝ ∞ (u i K) (ball (P.ctr i) (2 * P.rad i)) := by
    intro i K; rw [hctr i]; exact (hu i).2.1 K
  have hint : ∀ i K k, IntegrableOn (fun y ↦ (chartComp (P.pt i) K (γ k) y - u i K y) ^ 2)
      (ball (P.ctr i) (2 * P.rad i)) := by
    intro i K k; rw [hctr i]; exact ((hu i).2.2 K).1 k
  have htend : ∀ i K, Tendsto (fun k ↦ ∫ y in ball (P.ctr i) (2 * P.rad i),
      (chartComp (P.pt i) K (γ k) y - u i K y) ^ 2) atTop (𝓝 0) := by
    intro i K; rw [hctr i]; exact ((hu i).2.2 K).2
  set γlim : Form (𝔼 n) M q := fun z ↦ ∑ i, grTest P i (u i) z with hγlim
  have hlim : IsSmoothForm γlim :=
    isSmoothForm_sum_fun _ _ fun i _ ↦ isSmoothForm_grTest P i (u i) (hB i) (hu1 i)
  have hw : ∀ k i, IsSmoothForm (grW P i (u i) (γ k)) := fun k i ↦
    isSmoothForm_grW P i (u i) (hγ k) (hB i) (hu1 i)
  choose C hC0 hC using fun i ↦ gr_piece_le (μ := μ) P i (u i) hμ (hB i)
  refine ⟨γlim, hlim, ?_⟩
  have hid : ∀ k z, (γ k - γlim) z = ∑ i, grW P i (u i) (γ k) z := by
    intro k z
    simp only [grW, Pi.sub_apply, Finset.sum_sub_distrib, ← Finset.sum_smul, P.sum_chi z,
      one_smul, hγlim]
  have hbound : ∀ k, ∫ x, formInner ((γ k - γlim) x) ((γ k - γlim) x) ∂μ ≤
      (P.N : ℝ) * ∑ i, C i * ∑ K : Set.powersetCard (Fin n) q,
        ∫ y in ball (P.ctr i) (2 * P.rad i), (chartComp (P.pt i) K (γ k) y - u i K y) ^ 2 := by
    intro k
    have hpt : ∀ z, formInner ((γ k - γlim) z) ((γ k - γlim) z) ≤
        (P.N : ℝ) * ∑ i, formInner (grW P i (u i) (γ k) z) (grW P i (u i) (γ k) z) := fun z ↦ by
      rw [hid k z]
      exact gr_formInner_sum_sq_le P.N _
    have hi : ∀ i, Integrable (fun z ↦ formInner (grW P i (u i) (γ k) z)
        (grW P i (u i) (γ k) z)) μ := fun i ↦
      integrable_formInner_closed hμ (hw k i) (hw k i)
    calc ∫ x, formInner ((γ k - γlim) x) ((γ k - γlim) x) ∂μ
        ≤ ∫ z, (P.N : ℝ) * ∑ i, formInner (grW P i (u i) (γ k) z) (grW P i (u i) (γ k) z) ∂μ :=
          integral_mono (integrable_formInner_closed hμ ((hγ k).sub hlim) ((hγ k).sub hlim))
            ((integrable_finsetSum _ fun i _ ↦ hi i).const_mul _) hpt
      _ = (P.N : ℝ) * ∑ i, ∫ z, formInner (grW P i (u i) (γ k) z)
            (grW P i (u i) (γ k) z) ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hi i]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
          exact hC i _ (hγ k) (hu1 i) (hint i · k)
  have hE : ∀ i, Tendsto (fun k ↦ C i * ∑ K : Set.powersetCard (Fin n) q,
      ∫ y in ball (P.ctr i) (2 * P.rad i), (chartComp (P.pt i) K (γ k) y - u i K y) ^ 2)
      atTop (𝓝 0) := fun i ↦ by
    simpa using (tendsto_finsetSum _ fun K _ ↦ htend i K).const_mul (C i)
  have hS : Tendsto (fun k ↦ ∑ i, C i * ∑ K : Set.powersetCard (Fin n) q,
      ∫ y in ball (P.ctr i) (2 * P.rad i), (chartComp (P.pt i) K (γ k) y - u i K y) ^ 2)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun i _ ↦ hE i
  exact squeeze_zero (fun k ↦ integral_nonneg fun z ↦ formInner_self_nonneg _) hbound
    (by simpa using hS.const_mul (P.N : ℝ))

/-- **`HodgeRegularity` from chart-local regularity.** -/
theorem hodgeRegularity_of_local [CompactSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (hLoc : LocalRegConclusion n μ) : HodgeRegularity n μ := by
  intro q γ ζ hγ hζ hL2 hD hweak
  have hdata : HodgeRegData μ γ ζ := ⟨hγ, hζ, hL2, hD, hweak⟩
  have hloc : ∀ x : M, ∃ R : ℝ, 0 < R ∧ ∃ ũ, GRBall x γ R ũ := fun x ↦ by
    obtain ⟨r, hr, hrT, ũ, hu1, hu2⟩ := hLoc q γ ζ hdata x
    exact ⟨r, hr, ũ, ball_subset_closedBall.trans hrT, hu1, hu2⟩
  obtain ⟨γlim, hs, hconv⟩ := gr_exists_glue hμ hγ hloc
  exact ⟨γlim, hs, hconv, fun φ hφ ↦ gr_weak_of_tendsto hμ q hγ hs hconv hweak φ hφ⟩

end RicciGeometry
