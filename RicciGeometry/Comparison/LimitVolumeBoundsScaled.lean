module

public import RicciGeometry.Comparison.Corollary1619Scale
public import RicciGeometry.Cone.RescaleManifold

/-!
# Volume ratio close to `ω_n` at every small scale, under `Ric ≥ −1`

`exists_scaled_volume_close`: the scaled form of `exists_volume_ratio_close`
(`Comparison/Corollary1619Scale.lean`) for manifolds with `Ric ≥ −1`: there are constants
`R₀, s, δ₀, Λ₁ > 0` (depending on `m, η`) such that for every scale `l ∈ (0, Λ₁]` and every `z`
with `d_pGH((B_{l s R₀}(z), z), (B_{l s R₀}(0), 0)) < l s δ₀`, one has
`|r⁻ⁿ Vol(B_r(z)) − ω_n| ≤ η` for all `0 < r ≤ l s/4` (`n = m + 1`).
Proof: rescale by `l⁻¹` (then `Ric ≥ −l² ≥ −Λ`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem exists_scaled_volume_close (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℝ, ∃ hR₀ : 0 < R₀, ∃ s : ℝ, ∃ hs : 0 < s, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Λ₁ : ℝ, 0 < Λ₁ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [MeasurableSpace M]
        [BorelSpace M] (μ : Measure M), IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-1) →
        ∀ l : ℝ, ∀ hl : 0 < l, l ≤ Λ₁ → ∀ z : M,
          pghEDist (EBall z (l * (s * R₀))) (EBall (0 : 𝔼 (m + 1)) (l * (s * R₀)))
            (EBall.center z (mul_pos hl (mul_pos hs hR₀)))
            (EBall.center 0 (mul_pos hl (mul_pos hs hR₀))) < ENNReal.ofReal (l * (s * δ₀)) →
          ∀ r : ℝ, 0 < r → r ≤ l * (s / 4) →
            |r⁻¹ ^ (m + 1) * ballVolume μ z r - unitBallVolume ((m + 1 : ℕ) : ℝ)| ≤ η := by
  obtain ⟨R₀, hR₀, s, hs, hs1, hsR, δ₀, hδ₀, Λ, hΛ, H⟩ := exists_volume_ratio_close.{u} m hη
  refine ⟨R₀, hR₀, s, hs, δ₀, hδ₀, min 1 Λ, lt_min one_pos hΛ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hμ hRic l hl hlΛ z hz r hr hrl
  have : Fact (0 < l⁻¹) := ⟨inv_pos.2 hl⟩
  have hl1 : l ≤ 1 := hlΛ.trans (min_le_left _ _)
  have hlΛ' : l ≤ Λ := hlΛ.trans (min_le_right _ _)
  have hl2 : l ^ 2 ≤ Λ := by nlinarith
  have hRic' : RicciGE (m + 1) (Rescale l⁻¹ M) (-(l ^ 2)) := by
    have h := (ricciGE_rescale_iff (n := m + 1) (c := l⁻¹) (-1)).2 hRic
    rwa [show (-1 : ℝ) / l⁻¹ ^ 2 = -(l ^ 2) by rw [inv_pow]; field_simp] at h
  have hz' : pghEDist (EBall (toRescale l⁻¹ z) (s * R₀)) (EBall (0 : 𝔼 (m + 1)) (s * R₀))
      (EBall.center _ (mul_pos hs hR₀)) (EBall.center 0 (mul_pos hs hR₀)) <
        ENNReal.ofReal (s * δ₀) := by
    rw [pghEDist_eball_toRescale (m + 1) z hl (mul_pos hs hR₀)]
    have hinv : (ENNReal.ofReal l⁻¹) ≠ 0 := by simpa using hl
    have := (ENNReal.mul_lt_mul_iff_right hinv ENNReal.ofReal_ne_top).2 hz
    refine this.trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hl.le)]
    congr 1
    field_simp
  have hρ : 0 < r / l := div_pos hr hl
  have hρs : r / l ≤ s / 4 := by rw [div_le_iff₀ hl]; linarith
  have h := H (Rescale l⁻¹ M) (rescaleMeasure (m + 1) l⁻¹ μ) (isRiemannianVolume_rescale hμ)
    (l ^ 2) (sq_nonneg l) hl2 hRic' (toRescale l⁻¹ z) hz' (r / l) hρ hρs
  rw [rescale_ballVolume hl, mul_div_cancel₀ _ hl.ne'] at h
  have e : (r / l)⁻¹ * l⁻¹ = r⁻¹ := by field_simp
  rw [← mul_assoc, ← mul_pow, e] at h
  exact h

end RicciGeometry
