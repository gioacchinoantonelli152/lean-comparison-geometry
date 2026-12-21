module

public import RicciGeometry.Comparison.CollapsedRicciLimit
public import RicciGeometry.Comparison.ComponentReduction
public import RicciGeometry.Analysis.SobolevPoincare
public import RicciGeometry.Cone.AnnulusSup

/-!
# Corollary 16.21(b): the reduction from `¬(∗)` and the `dimH` bridge

* `measure_eball_ne_top_all`, `notesVolume_eball_toReal_pos`: balls of a complete Riemannian
  manifold (not necessarily connected) have positive finite volume, so `toReal` is not junk;
* `isCollapsedRicciLimit_of_not_hv`: `¬(∗)` along the sequence gives a subsequence with
  `Vol(B_1(p_{i_m})) → 0` and the same limit, i.e. a collapsed Ricci limit (`n ≥ 1`);
* `false_of_not_hv_of_eq_zero`: for `n = 0` the hypothesis `¬(∗)` is contradictory;
* `dimH_univ_le_of_hausdorffMeasure_eq_zero`: `μH[s] X = 0` for all `s > m` gives `dim_H X ≤ m`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanCCLA (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

section Balls

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Balls of a complete Riemannian manifold have finite volume (`M` not necessarily connected). -/
theorem measure_eball_ne_top_all {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    (t : ℝ) : μ (eball p (ENNReal.ofReal t)) ≠ ⊤ := by
  have h := measure_eball_lt_top_of_connected
    (M := componentOpens (𝔼 n) p) (isRiemannianVolume_comap (componentOpens (𝔼 n) p) hμ)
    ⟨p, mem_componentOpens _ p⟩ t
  rwa [comap_eball_component _ 𝓘(ℝ, 𝔼 n)] at h

/-- The ball volumes `Vol(B_1(p))` of the Riemannian volume are positive reals. -/
theorem notesVolume_eball_toReal_pos (p : M) :
    0 < (notesVolume n M (eball p (ENNReal.ofReal 1))).toReal :=
  ENNReal.toReal_pos (measure_eball_pos isRiemannianVolume_notesVolume p one_pos).ne'
    (measure_eball_ne_top_all isRiemannianVolume_notesVolume p 1)

end Balls

section Subsequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- Pointed convergence passes to a subsequence (same realization). -/
theorem pointedGHConverges_comp_strictMono {p : ∀ i, M i} {X : Type w} [MetricSpace X]
    [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) :
    PointedGHConverges (X := fun i ↦ PointedComponent n (p (ψ i)))
      (fun i ↦ PointedComponent.base n (p (ψ i))) x := by
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hΨi, hΨ, hclause⟩ := hconv
  refine ⟨Z, inferInstance, hc, hs, fun i ↦ Ψi (ψ i), Ψ, fun i ↦ hΨi (ψ i), hΨ,
    fun ε hε R hR ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hclause ε hε R hR
  exact ⟨i₀, fun i hi ↦ hi₀ (ψ i) (hi.trans (hψ.id_le i))⟩

/-- **Subsequence extraction.** If `inf_i a_i = 0` for positive `a_i`, some subsequence tends to
`0`. -/
theorem exists_strictMono_tendsto_zero_of_not_exists {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hv : ¬ ∃ v > 0, ∀ i, v ≤ a i) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (a ∘ ψ) atTop (𝓝 0) := by
  have hfin : ∀ N : ℕ, ∃ v > 0, ∀ i < N, v ≤ a i := by
    intro N
    induction N with
    | zero => exact ⟨1, one_pos, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨v, hv0, hvN⟩ := ih
      refine ⟨min v (a N), lt_min hv0 (ha N), fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact (min_le_left _ _).trans (hvN i h)
      · exact min_le_right _ _
  have hfreq : ∀ m : ℕ, ∃ᶠ k in atTop, a k < 1 / ((m : ℝ) + 1) := by
    intro m
    refine Filter.frequently_atTop.2 fun N ↦ ?_
    by_contra hcon
    push_neg at hcon
    obtain ⟨v, hv0, hvN⟩ := hfin N
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    refine hv ⟨min v (1 / ((m : ℝ) + 1)), lt_min hv0 hm, fun i ↦ ?_⟩
    rcases lt_or_ge i N with h | h
    · exact (min_le_left _ _).trans (hvN i h)
    · exact (min_le_right _ _).trans (hcon i h)
  obtain ⟨ψ, hψ, hψa⟩ := Filter.extraction_forall_of_frequently hfreq
  refine ⟨ψ, hψ, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun m ↦ (ha _).le) (fun m ↦ (hψa m).le)

variable {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}

/-- **`¬(∗)` gives a collapsed Ricci limit** (`n ≥ 1`): if `Vol(B_1(p_i))` is not bounded below
by a positive constant, a subsequence has volumes tending to `0` and still converges to `(X, x)`.
The volumes are positive and finite (`notesVolume_eball_toReal_pos`). -/
theorem isCollapsedRicciLimit_of_not_hv (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ¬ ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) :
    IsCollapsedRicciLimit.{u, w} n X x := by
  obtain ⟨ψ, hψ, hlim⟩ := exists_strictMono_tendsto_zero_of_not_exists
    (a := fun i ↦ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    (fun i ↦ notesVolume_eball_toReal_pos (p i)) hv
  exact ⟨fun i ↦ M (ψ i), fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ hRic _, fun i ↦ p (ψ i), hlim,
    pointedGHConverges_comp_strictMono hconv hψ⟩

/-- **`n = 0`**: `Vol(B_1(p_i)) = 1`, so `¬(∗)` is contradictory. -/
theorem false_of_not_hv_of_eq_zero (hn : n = 0) (p : ∀ i, M i)
    (hv : ¬ ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal) :
    False := by
  subst hn
  refine hv ⟨1, one_pos, fun i ↦ le_of_eq ?_⟩
  have hball : eball (p i) (ENNReal.ofReal 1) = {p i} := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rw [mem_eball] at hz
      have hne : edist z (p i) ≠ ⊤ := ne_top_of_lt hz
      exact (eq_of_edist_ne_top_of_dim_zero hne)
    · rw [mem_singleton_iff] at hz
      rw [hz]
      exact mem_eball_self (by norm_num)
  have h0 : notesVolume 0 (M i) = μH[0] := by
    show (hausdorffMeasureNotes ((0 : ℕ) : ℝ) : Measure (M i)) = _
    rw [Nat.cast_zero]
    exact hausdorffMeasureNotes_zero
  rw [hball, h0, Measure.hausdorffMeasure_zero_singleton]
  simp

end Subsequence

section DimH

variable {X : Type w} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **From vanishing Hausdorff measures to `dim_H`.** If `μH[s] X = 0` for every `s > m`, then
`dim_H X ≤ m`. -/
theorem dimH_univ_le_of_hausdorffMeasure_eq_zero {m : ℕ}
    (h : ∀ s : ℝ, (m : ℝ) < s → μH[s] (univ : Set X) = 0) : dimH (univ : Set X) ≤ (m : ℝ≥0∞) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hs : (m : ℝ) < ((m + ε : ℝ≥0) : ℝ) := by
    have : (0 : ℝ) < ε := hε
    push_cast
    linarith
  have h1 : μH[((m + ε : ℝ≥0) : ℝ)] (univ : Set X) ≠ ⊤ := by
    rw [h _ hs]; exact ENNReal.zero_ne_top
  refine (dimH_le_of_hausdorffMeasure_ne_top (d := m + ε) h1).trans (le_of_eq ?_)
  push_cast
  rfl

/-- The version of `dimH_univ_le_of_hausdorffMeasure_eq_zero` for `m = n - 1`, `1 ≤ n`
(natural subtraction in the conclusion, as in `corollary_16_21_collapsed`). -/
theorem dimH_univ_le_pred_of_hausdorffMeasure_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s : ℝ, (n : ℝ) - 1 < s → μH[s] (univ : Set X) = 0) :
    dimH (univ : Set X) ≤ ((n - 1 : ℕ) : ℝ≥0∞) :=
  dimH_univ_le_of_hausdorffMeasure_eq_zero fun s hs ↦ h s (by rwa [Nat.cast_pred hn] at hs)

end DimH

end RicciGeometry
