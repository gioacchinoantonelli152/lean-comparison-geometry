module

public import RicciGeometry.HeatMinimal.KernelVectorTuple

/-!
# Domain-uniform interior bounds for `P_s g`

* `hmTuple_bound`: on a closed chart ball `closedBall y₀ ε ⊆ chartΩ x₀ U`, the weak tuple of
  `KernelVectorTuple` has `L²(B)` entries with total norm at most `C(J, s, x₀, y₀, ε) ‖g‖`, `C`
  independent of `U` and of the eigendata (from `hmChart_bound`);
* `hmSG_localBound`: combining with `localTuple_estimate`, for `0 < ρ < ε` and every `m`, the
  function `P_s g ∘ Ψ` has a `C^m` representative `f` on `ball y₀ ρ` with
  `‖D^i f‖ ≤ C ‖g‖` on `closedBall y₀ ρ`, `C` independent of `U`.

Note: the bound is stated on a ball `closedBall y₀ ε ⊆ chartΩ x₀ U`
(interior regularity needs room inside the domain; a bound for every `U ⊇ K` with `K` merely compact
in `chartΩ x₀ U` cannot hold uniformly), and `K = closedBall y₀ ρ` with `ρ < ε`.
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

/-- `L²(B)` norm on a ball is bounded through an energy bound on a larger set. -/
theorem hm_eLpNorm_sub_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : (𝔼 n) → F} {B K : Set (𝔼 n)} (hBK : B ⊆ K) (hK : MemLp f 2 (volume.restrict K))
    {X : ℝ} (h : ∫ y in K, ‖f y‖ ^ 2 ≤ X) :
    (eLpNorm f 2 (volume.restrict B)).toReal ≤ √X := by
  have hB : MemLp f 2 (volume.restrict B) := hK.mono_measure (Measure.restrict_mono hBK le_rfl)
  have h1 : (eLpNorm f 2 (volume.restrict B)).toReal ^ 2 ≤ X := by
    rw [hm_eLpNorm_toReal_sq hB]
    refine le_trans ?_ h
    have hi : Integrable (fun y ↦ ‖f y‖ ^ 2) (volume.restrict K) := by
      have := hK.integrable_norm_pow (p := 2) (by norm_num)
      simpa using this
    exact setIntegral_mono_set hi (Eventually.of_forall fun y ↦ by positivity)
      (Eventually.of_forall hBK)
  exact Real.le_sqrt_of_sq_le h1

/-- **Tuple bound.** -/
theorem hmTuple_bound (hμ : IsRiemannianVolume n M μ) (x₀ : M) {y₀ : 𝔼 n} {ε : ℝ}
    (hKT : closedBall y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (J : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set M) (hU : IsOpen U) (E : HmEig hμ hU),
      closedBall y₀ ε ⊆ chartΩ (n := n) x₀ U → ∀ g : HmL2 μ U,
      (∀ j ≤ J, MemLp (⇑(E.u s j g) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2
          (volume.restrict (ball y₀ ε)) ∧
        MemLp (hmChartGrad x₀ (E.w hU s j g)) 2 (volume.restrict (ball y₀ ε))) ∧
      ∑ j ∈ Finset.range (J + 1),
        ((eLpNorm (⇑(E.u s j g) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2
            (volume.restrict (ball y₀ ε))).toReal +
          (eLpNorm (hmChartGrad x₀ (E.w hU s j g)) 2 (volume.restrict (ball y₀ ε))).toReal)
        ≤ C * ‖g‖ := by
  have hK : IsCompact (closedBall y₀ ε) := isCompact_closedBall _ _
  obtain ⟨D, hD0, hD⟩ := hmChart_bound hμ x₀ hK hKT
  set W : ℕ → ℝ := fun j ↦ √((j.factorial * (s⁻¹) ^ j) *
    ((j.factorial * (s⁻¹) ^ j) + ((j + 1).factorial * (s⁻¹) ^ (j + 1)))) with hW
  refine ⟨∑ j ∈ Finset.range (J + 1), 2 * (√D * W j), Finset.sum_nonneg fun j _ ↦ by positivity,
    fun U hU E hKΩ g ↦ ?_⟩
  have hspec : ∀ j, MemLpLoc (chartΩ (n := n) x₀ U) 2
        (⇑(E.u s j g) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) ∧
      MemLpLoc (chartΩ (n := n) x₀ U) 2 (hmChartGrad x₀ (E.w hU s j g)) := fun j ↦ by
    have := hmChartGrad_spec hU x₀ (E.w hU s j g) (u := ⇑(E.u s j g))
      (by rw [E.iota_w hs])
    exact ⟨this.2.1, this.2.2.1⟩
  have hwj : ∀ j, ‖E.w hU s j g‖ ≤ W j * ‖g‖ := fun j ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    refine (E.norm_w_sq_le hs j g).trans (le_of_eq ?_)
    rw [mul_pow, hW, Real.sq_sqrt (by positivity)]
  have hmem : ∀ j, MemLp (⇑(E.u s j g) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2
        (volume.restrict (closedBall y₀ ε)) ∧
      MemLp (hmChartGrad x₀ (E.w hU s j g)) 2 (volume.restrict (closedBall y₀ ε)) := fun j ↦
    ⟨(hspec j).1 _ hKΩ hK, (hspec j).2 _ hKΩ hK⟩
  have hterm : ∀ j, (eLpNorm (⇑(E.u s j g) ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm) 2
            (volume.restrict (ball y₀ ε))).toReal +
          (eLpNorm (hmChartGrad x₀ (E.w hU s j g)) 2 (volume.restrict (ball y₀ ε))).toReal
        ≤ 2 * (√D * W j) * ‖g‖ := fun j ↦ by
    have hb := hD U hU hKΩ (E.w hU s j g) (⇑(E.u s j g)) (by rw [E.iota_w hs])
    have hX : D * ‖E.w hU s j g‖ ^ 2 ≤ (√D * (W j * ‖g‖)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD0]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hwj j) 2) hD0
    have hsq : √(D * ‖E.w hU s j g‖ ^ 2) ≤ √D * (W j * ‖g‖) := by
      rw [← Real.sqrt_sq (show 0 ≤ √D * (W j * ‖g‖) by positivity)]
      exact Real.sqrt_le_sqrt hX
    have h1 := hm_eLpNorm_sub_le (ball_subset_closedBall) (hmem j).1 (X := D * ‖E.w hU s j g‖ ^ 2)
      (by simpa only [Function.comp, Real.norm_eq_abs, sq_abs] using hb.2)
    have h2 := hm_eLpNorm_sub_le (ball_subset_closedBall) (hmem j).2 (X := D * ‖E.w hU s j g‖ ^ 2)
      hb.1
    nlinarith [h1, h2, hsq]
  refine ⟨fun j _ ↦ ⟨(hmem j).1.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl),
    (hmem j).2.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)⟩, ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ hterm j

/-- **Domain-uniform local `C^m` bound for `P_s g`.**  On a closed chart ball inside `chartΩ x₀ U`,
`P_s g ∘ Ψ` has a `C^m` representative on the concentric smaller ball `ball y₀ ρ`, with all
derivatives up to order `m` bounded on `closedBall y₀ ρ` by `C ‖g‖`, where `C` depends only on the
chart, the balls, `s` and `m` (not on `U`, on the eigendata, or on `g`). -/
theorem hmSG_localBound (hμ : IsRiemannianVolume n M μ) (x₀ : M) {y₀ : 𝔼 n} {ε ρ : ℝ}
    (hρ : 0 < ρ) (hρε : ρ < ε) (hKT : closedBall y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set M) (hU : IsOpen U) (E : HmEig hμ hU),
      closedBall y₀ ε ⊆ chartΩ (n := n) x₀ U → ∀ (g : HmL2 μ U) (v : M → ℝ),
      v =ᵐ[μ.restrict U] ⇑(hmSG E.b E.hl s g) →
      ∃ f : (𝔼 n) → ℝ, ContDiff ℝ m f ∧
        (∀ᵐ y, y ∈ ball y₀ ρ → f y = v ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) ∧
        ∀ i ≤ m, ∀ y ∈ closedBall y₀ ρ, ‖iteratedFDeriv ℝ i f y‖ ≤ C * ‖g‖ := by
  have hBT : ball y₀ ε ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    ball_subset_closedBall.trans hKT
  have hA : ContDiffOn ℝ ∞ (chartA x₀) (ball y₀ ε) := (contDiffOn_chartA x₀).mono hBT
  have hell : ∀ K ⊆ ball y₀ ε, IsCompact K →
      ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪chartA x₀ x ξ, ξ⟫ := fun K hK hc ↦
    exists_elliptic_chartA x₀ hc (hK.trans hBT)
  have ha : ContDiffOn ℝ ∞ (fun y ↦ √(chartGram x₀ y).det) (ball y₀ ε) :=
    (contDiffOn_sqrt_det_chartGram x₀).mono hBT
  obtain ⟨J, C₁, hJ⟩ := localTuple_estimate hA hell ha hρ hρε m
  obtain ⟨C₂, hC₂0, hC₂⟩ := hmTuple_bound hμ x₀ hKT J hs
  refine ⟨max C₁ 0 * C₂, mul_nonneg (le_max_right _ _) hC₂0, fun U hU E hKΩ g v hv ↦ ?_⟩
  have hBΩ : ball y₀ ε ⊆ chartΩ (n := n) x₀ U := ball_subset_closedBall.trans hKΩ
  obtain ⟨hL, hsum⟩ := hC₂ U hU E hKΩ g
  obtain ⟨f, hf, hae, hb⟩ := hJ _ _ (hmTuple_isWeak E x₀ hs g J hBΩ) hL
  refine ⟨f, hf, ?_, fun i hi y hy ↦ ?_⟩
  · have hv' : v =ᵐ[μ.restrict U] ⇑(E.u s 0 g) := by
      rw [hmSG_eq_hmSGd E.b E.hl hs] at hv
      exact hv
    filter_upwards [hae, hm_ae_chart hμ hU x₀ hv'] with y h1 h2 hy
    rw [h1 hy, h2 (hBΩ (ball_subset_ball hρε.le hy))]
    rfl
  · refine (hb i hi y hy).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
      (Finset.sum_nonneg fun j _ ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (le_max_right _ _)

end RicciGeometry
