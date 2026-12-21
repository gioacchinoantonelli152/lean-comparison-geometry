module

public import RicciGeometry.BV.RelativeIsoperimetricAux
public import RicciGeometry.Analysis.SobolevPoincareBallLoc

/-!
# The limit lemma on a ball (proof of Theorem 15.1)

`tendsto_lintegral_eball`: if `‖F k - g‖ ≤ 1` and `∫_K ‖F k - g‖ → 0` for every compact
`K ⊆ B_R(p)`, then `∫_{B_R(p)} ‖F k - g‖ → 0` (`B_R(p)` has finite measure, and the compact balls
`B̄_{R - R/(j+1)}(p)` exhaust it up to measure `0`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

theorem tendsto_lintegral_eball [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {F : ℕ → M → ℝ} {g : M → ℝ}
    (hb : ∀ k x, ‖F k x - g x‖ ≤ 1)
    (h : ∀ K ⊆ eball p (ENNReal.ofReal R), IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖F k x - g x‖ₑ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x in eball p (ENNReal.ofReal R), ‖F k x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
  set B := eball p (ENNReal.ofReal R) with hB
  set a : ℕ → ℝ := fun j ↦ R - R / ((j : ℝ) + 1) with ha
  have hpos : ∀ j : ℕ, 0 < R / ((j : ℝ) + 1) := fun j ↦ by positivity
  have ha_lt : ∀ j, a j < R := fun j ↦ by simp only [ha]; linarith [hpos j]
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ by
    simp only [ha]
    have : R / ((j : ℝ) + 1) ≤ R := div_le_self hR.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    linarith
  have ha_tend : Tendsto a atTop (𝓝 R) := by
    have h1 : Tendsto (fun j : ℕ ↦ R * (1 / ((j : ℝ) + 1))) atTop (𝓝 (R * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R
    have h2 := (tendsto_const_nhds (x := R)).sub h1
    simp only [mul_zero, sub_zero] at h2
    refine h2.congr fun j ↦ ?_
    simp only [ha, mul_one_div]
  have ha_mono : Monotone a := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    simp only [ha]
    have : R / (((j + 1 : ℕ) : ℝ) + 1) ≤ R / ((j : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left hR.le (by positivity)
      push_cast; linarith
    linarith
  set S : ℕ → Set M := fun j ↦ eball p (ENNReal.ofReal (a j)) with hS
  set T : ℕ → Set M := fun j ↦ B \ S j with hT
  have hμB : μ B ≠ ⊤ := measure_eball_lt_top_of_connected hμ p R
  have hTanti : Antitone T := fun i j hij ↦ by
    refine sdiff_subset_sdiff_right ?_
    exact eball_subset_eball (ENNReal.ofReal_le_ofReal (ha_mono hij))
  have hTm : ∀ j, MeasurableSet (T j) := fun j ↦ isOpen_eball.measurableSet.diff
    isOpen_eball.measurableSet
  have hI : ⋂ j, T j = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    rw [mem_iInter] at hx
    have hxB : x ∈ B := (hx 0).1
    have hxe : edist x p < ENNReal.ofReal R := mem_eball.1 hxB
    obtain ⟨j, hj⟩ := ((ENNReal.tendsto_ofReal ha_tend).eventually (lt_mem_nhds hxe)).exists
    exact (hx j).2 (mem_eball.2 hj)
  have hTt : Tendsto (fun j ↦ μ (T j)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ) (s := T) (fun j ↦ (hTm j).nullMeasurableSet)
      hTanti ⟨0, ne_top_of_le_ne_top hμB (measure_mono sdiff_subset)⟩
    rw [hI, measure_empty] at this
    exact this
  have hb' : ∀ k x, ‖F k x - g x‖ₑ ≤ 1 := fun k x ↦ by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (hb k x)).trans (by simp)
  have hle : ∀ k (s : Set M), ∫⁻ x in s, ‖F k x - g x‖ₑ ∂μ ≤ μ s := fun k s ↦ by
    calc ∫⁻ x in s, ‖F k x - g x‖ₑ ∂μ ≤ ∫⁻ x in s, 1 ∂μ := lintegral_mono fun x ↦ hb' k x
      _ = μ s := by simp
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨j, hj⟩ := (hTt.eventually (ge_mem_nhds hε2)).exists
  have hKsub : closedEBall p (ENNReal.ofReal (a j)) ⊆ B := fun x hx ↦
    lt_of_le_of_lt (mem_closedEBall.1 hx) ((ENNReal.ofReal_lt_ofReal_iff hR).2 (ha_lt j))
  have hKc : IsCompact (closedEBall p (ENNReal.ofReal (a j))) :=
    isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  filter_upwards [(h _ hKsub hKc).eventually (ge_mem_nhds hε2)] with k hk
  calc ∫⁻ x in B, ‖F k x - g x‖ₑ ∂μ
      ≤ ∫⁻ x in closedEBall p (ENNReal.ofReal (a j)) ∪ T j, ‖F k x - g x‖ₑ ∂μ := by
        refine lintegral_mono_set fun x hx ↦ ?_
        by_cases hxS : x ∈ S j
        · exact Or.inl (eball_subset_closedEBall hxS)
        · exact Or.inr ⟨hx, hxS⟩
    _ ≤ ∫⁻ x in closedEBall p (ENNReal.ofReal (a j)), ‖F k x - g x‖ₑ ∂μ +
        ∫⁻ x in T j, ‖F k x - g x‖ₑ ∂μ := lintegral_union_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hk ((hle k _).trans hj)
    _ = ε := ENNReal.add_halves ε

end RicciGeometry
