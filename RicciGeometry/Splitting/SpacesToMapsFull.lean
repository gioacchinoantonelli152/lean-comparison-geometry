module

public import RicciGeometry.Splitting.SpacesToMaps
public import RicciGeometry.Splitting.GradientBound
public import RicciGeometry.Splitting.SplittingMapRank
public import RicciGeometry.Comparison.ComponentReduction

/-!
# Theorem 16.17 (full conclusion), CONDITIONAL on a mean-value inequality

Lecture notes, Theorem 16.17 (p. 100), with the notes' hypotheses (as in
`splitting_map_of_splitting_space_of_gradientBound`) and
the notes' full conclusion `IsSplittingMap n μ k ε 1 p u` (Definition 16.14, including clause (ii)
`|∇u_i| ≤ 1 + ε`), **CONDITIONAL** on `MeanValueSubsolInput Cmv` (the mean-value inequality for
nonnegative subsolutions, `RicciGeometry.Splitting.GradientBound`), through Remark 16.15.

Proof: the scale lemma `exists_map_of_pghEDist_lt` at `r = 1` (accuracy `ε'`) gives `u` harmonic
on `B_4(p)`, `|∇u_i| ≤ CP22 n` and clauses (iii), (iv) on `B_2(p)`; Remark 16.15 at scale `2`
(`gradient_bound_of_meanValueSubsolInput`, `C = CP22 n`) gives `|∇u_i| ≤ 1 + ε` on `B_1(p)`;
(iii), (iv) pass from `B_2(p)` to `B_1(p)` with the doubling constant `D = doublingConst n (-1) 1`
(`ε' ≤ ε / D`). For `n = 0` and `k ≥ 1` the hypothesis is impossible (rank lemma).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Theorem 16.17, CONDITIONAL on `MeanValueSubsolInput`** (lecture notes, p. 100): for every
`n` and `ε > 0` there is `δ > 0` such that, for every complete Riemannian `n`-manifold (not
necessarily connected) with `Ric ≥ -(n-1)δ`, every `k`, `p`, and every complete length space `Z`
with `d_pGH((B_{δ⁻¹}(p), p), (B_{δ⁻¹}((z, 0ᵏ)), (z, 0ᵏ))) < δ`, there is a `(k, ε)`-splitting
map on `B_1(p)`. -/
theorem splitting_map_of_splitting_space_of_meanValueSubsolInput {Cmv : ℕ → ℝ}
    (hmv : MeanValueSubsolInput.{u} Cmv) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ (k : ℕ) (p : M) (Z : Type v) [MetricSpace Z], CompleteSpace Z → IsLengthSpace Z →
        ∀ z : Z,
          pghEDist (EBall p δ⁻¹) (EBall (WithLp.toLp 2 (z, (0 : 𝔼 k))) δ⁻¹)
            (EBall.center p (inv_pos.2 hδ)) (EBall.center _ (inv_pos.2 hδ)) <
              ENNReal.ofReal δ →
          ∃ u : Fin k → M → ℝ, IsSplittingMap n μ k ε 1 p u := by
  set D : ℝ := doublingConst n (-1) 1 with hDdef
  have hD : 0 < D := doublingConst_pos _ _ _
  obtain ⟨ε₀, hε₀, hrem⟩ := gradient_bound_of_meanValueSubsolInput hmv n (CP22 n) hε
  set ε' : ℝ := min (min ε₀ (ε / D)) (1 / 2) with hε'def
  have hε' : 0 < ε' := lt_min (lt_min hε₀ (div_pos hε hD)) (by norm_num)
  have hε'0 : ε' ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε'D : ε' ≤ ε / D := (min_le_left _ _).trans (min_le_right _ _)
  have hε'2 : ε' ≤ 1 / 2 := min_le_right _ _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set δ : ℝ := min (spacesToMapsDelta n ε') (min (ε' / (4 * ((n : ℝ) + 1))) 1) with hδdef
  have hδ : 0 < δ := lt_min (spacesToMapsDelta_pos n hε') (lt_min (by positivity) one_pos)
  have hδ1 : δ ≤ ε' / (4 * ((n : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ hRic k p Z _ _ hZl z h
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := exists_map_of_pghEDist_lt n hε' hδ (min_le_left _ _)
    (r := 1) (by norm_num) le_rfl M μ hμ hRic k p Z hZl z h
  have e2 : (2 : ℝ) * 1 = 2 := by norm_num
  have e4 : (4 : ℝ) * 1 = 4 := by norm_num
  rw [e2] at h3 h4 h5
  rw [e4] at h1 h2
  have hB24 : eball p (ENNReal.ofReal 2) ⊆ eball p (ENNReal.ofReal 4) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  have hB12 : eball p (ENNReal.ofReal 1) ⊆ eball p (ENNReal.ofReal 2) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  -- Remark 16.15 at scale `2`
  have hRic2 : RicciGE n M (-(ε' / 2 ^ 2)) := by
    have hle : -(ε' / 2 ^ 2) ≤ -(((n : ℝ) - 1) * δ) := by
      have h4n : 0 < 4 * ((n : ℝ) + 1) := by positivity
      have : δ * (4 * ((n : ℝ) + 1)) ≤ ε' := (le_div_iff₀ h4n).1 hδ1
      nlinarith
    exact fun x e w ↦ le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hRic x e w)
  have hgrad := hrem ε' hε' hε'0 M μ hμ 2 two_pos hRic2 k p u (fun i ↦ (h1 i).mono hB24)
    (fun i y hy ↦ h2 i y (hB24 hy)) h4 h5 h3
  have e22 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [e22] at hgrad
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: no `(k, ε')`-splitting map with `k ≥ 1` (rank lemma)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨u, isSplittingMap_zero u⟩
    · exfalso
      have hsm : IsSplittingMap 0 μ k ε' 2 p u :=
        ⟨fun i ↦ (h1 i).mono hB24, fun i y hy ↦ h2 i y (hB24 hy), fun i y _ ↦ by
          have hv : (rgrad (E := 𝔼 0) (u i) y : 𝔼 0) = 0 := PiLp.ext fun j ↦ j.elim0
          have h0 : ‖rgrad (E := 𝔼 0) (u i) y‖ = 0 := by rw [norm_eq_zero]; exact hv
          rw [h0]; linarith, h4, h5⟩
      exact not_isSplittingMap_of_lt_of_isRiemannianVolume hμ hk (by norm_num; linarith)
        two_pos p u hsm
  -- doubling `Vol(B_2) ≤ D Vol(B_1)`
  have hRic1 : RicciGE n M (((n : ℝ) - 1) * (-1)) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : ((n : ℝ) - 1) * (-1) ≤ -(((n : ℝ) - 1) * δ) := by nlinarith
    exact fun x e w ↦ le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hRic x e w)
  have hdbl : μ (eball p (ENNReal.ofReal 2)) ≤ ENNReal.ofReal D * μ (eball p (ENNReal.ofReal 1)) := by
    have := measure_eball_two_mul_le hn (k := -1) (by norm_num) hRic1 hμ p (r := 1) (R := 1)
      one_pos le_rfl
    rwa [e2] at this
  have hmass : ENNReal.ofReal ε' * μ (eball p (ENNReal.ofReal 2)) ≤
      ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal 1)) := by
    calc ENNReal.ofReal ε' * μ (eball p (ENNReal.ofReal 2))
        ≤ ENNReal.ofReal ε' * (ENNReal.ofReal D * μ (eball p (ENNReal.ofReal 1))) := by gcongr
      _ = ENNReal.ofReal (ε' * D) * μ (eball p (ENNReal.ofReal 1)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hε'.le]
      _ ≤ ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal 1)) := by
          gcongr
          exact (le_div_iff₀ hD).1 hε'D
  refine ⟨u, fun i ↦ (h1 i).mono (hB12.trans hB24), fun i y hy ↦ h2 i y (hB24 (hB12 hy)),
    fun i y hy ↦ hgrad i y hy, fun i j ↦ ?_, fun i ↦ ?_⟩
  · exact (lintegral_mono_set hB12).trans ((h4 i j).trans hmass)
  · refine le_trans ?_ ((h5 i).trans hmass)
    gcongr ?_ * ?_
    · exact ENNReal.ofReal_le_ofReal (by norm_num)
    · exact lintegral_mono_set hB12

end RicciGeometry
