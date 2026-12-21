module

public import RicciGeometry.Cone.Prop188Wide

/-!
# Proposition 18.8 on the wide annulus: the explicit-constant form

`wide_conical_bounds_connected` bundles the proof of Proposition 18.8 rerun on `{ε/8 < d_p < 12}`
(`RicciGeometry/Cone/Prop188Wide.lean`): on a complete connected `M^{m+1}` with (#0), (#1) and
(#2′) there is `h`, smooth on `{ε/8 < d_p < 12}` with `Δh = 2n`, such that
(a) `∫_{B_{5/2} ∖ B_ε} |∇²h − 2g| ≤ w188Hess`, (b) `∫_S ||∇h|² − 4h| ≤ w188B` on every measurable
`S ⊆ {ε/4 ≤ d_p ≤ 10}`, the gradient bound `|∇h| ≤ w188G` on `{ε/4 ≤ d_p ≤ 10}`, and the `L¹`
bound `∫_{B_{3/2} ∖ B_{3ε/4}} |h − d_p²| ≤ w188Γ` (the input of Lemma 18.9). All bounds tend to
`0` with `δ` (`w188_zero`, `continuous_w188*`). This is the "radius-2 version" of Proposition 18.8
used for Lemma 18.10 (segments between points of `B_1(p)` stay in `B_2(p)`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

theorem gcKappa_le_one (n : ℕ) : gcKappa n ≤ 1 := by
  unfold gcKappa
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem w188V_pos (m : ℕ) : 0 < w188V m := volModel_pos (by omega) (by norm_num) (by norm_num)

theorem w188Hess_nonneg (m : ℕ) (ν ε C δ : ℝ) : 0 ≤ w188Hess m ν ε C δ := by
  unfold w188Hess
  have := w188V_pos m
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) zero_le_two

theorem w188B_nonneg (m : ℕ) {ν ε C δ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hδ : 0 ≤ δ) :
    0 ≤ w188B m ν ε C δ := by
  have hV := w188V_pos m
  have hc : 0 < p188c m ν ε := by
    unfold p188c
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := ε / 8)
      (by positivity)
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := 2) (by norm_num)
    positivity
  have hs := segConst_pos m (-δ * 12 ^ 2)
  have hG := w188G_nonneg m hε
  have hL : 0 ≤ w188L m ε C δ := by
    unfold w188L
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) zero_le_two
  have hΓ : 0 ≤ w188Γ m ν ε C δ := by
    unfold w188Γ
    refine add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs.le (by norm_num))
      (by linarith)) (div_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (by linarith)) zero_le_two)) hc.le) (mul_nonneg hδ hV.le)
  unfold w188B
  exact add_nonneg (mul_nonneg (by linarith) hL) (mul_nonneg (by norm_num) hΓ)

/-- **Proposition 18.8 on the wide annulus, explicit-constant form** (connected `M`, `n = m + 1`). -/
theorem wide_conical_bounds_connected (m : ℕ) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (m : ℝ) * δ * (5 / 2) ^ 2 ≤ gcKappa (m + 1) → (m : ℝ) * (m * δ) * 12 ^ 2 ≤ 1 →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel (m + 1) (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel (m + 1) (-δ) 16 < δ →
        ∃ h : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p (ε / 8) 12) ∧
          (∀ y ∈ openAnnulus p (ε / 8) 12, rlap (𝔼 (m + 1)) h y = 2 * ((m + 1 : ℕ) : ℝ)) ∧
          (∀ y, ε / 4 ≤ distFn p y → distFn p y ≤ 10 →
            ‖rgrad (E := 𝔼 (m + 1)) h y‖ ≤ w188G m ε) ∧
          ∫⁻ y in annulus p ε (5 / 2), hessConeErrE (𝔼 (m + 1)) h y ∂μ ≤
            ENNReal.ofReal (w188Hess m ν ε C δ) ∧
          (∀ S ⊆ {y | ε / 4 ≤ distFn p y ∧ distFn p y ≤ 10}, MeasurableSet S →
            ∫⁻ y in S, ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) h y‖ ^ 2 - 4 * h y| ∂μ ≤
              ENNReal.ofReal (w188B m ν ε C δ)) ∧
          ∫⁻ y in annulus p (3 * ε / 4) (3 / 2), ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ ≤
            ENNReal.ofReal (w188Γ m ν ε C δ) := by
  obtain ⟨C, hC0, h35⟩ := eq_thirtyfive_twelve.{u} m
  refine ⟨C, hC0, ?_⟩
  intro δ hδ hδ1 hκg hκ12 M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 h2'
  have h2 := pinching_twelve_of_pinching hδ (by linarith) hRic hμ p h2'
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  obtain ⟨h, hh, hΔ, hhA, i1, hL1, iD, hΓ⟩ := wide_step1 hμ hν hε hε2 hC0 hδ hδ1 hκ12 hRic p
    hν1 hL fun s hs hsb ↦ h35 δ hδ hδ1 M μ hμ hRic p L hL h2 s hs hsb
  have hmδ : (m : ℝ) * δ ≤ 1 := by
    have := gcKappa_le_one (m + 1)
    have h0 : 0 ≤ (m : ℝ) * δ := by positivity
    nlinarith
  have hGb := wide_grad hε hε2 hδ hmδ hRic p hh hΔ hhA
  have hbS := wide_b_set hμ hε p hh hGb i1 hL1 iD hΓ
  have haA := wide_a hμ hε hε2 hδ hδ1 hκg hRic p hh hΔ hGb hbS
  refine ⟨h, hh, hΔ, hGb, haA, fun S hS hSm ↦ ?_, ?_⟩
  · obtain ⟨iS, bS⟩ := hbS S hS hSm
    rw [← ofReal_integral_eq_lintegral_ofReal iS (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal bS
  · have hA' : annulus p (3 * ε / 4) (3 / 2) ⊆ openAnnulus p (ε / 8) 12 := fun y hy ↦ by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
      exact ⟨by linarith, by linarith⟩
    calc ∫⁻ y in annulus p (3 * ε / 4) (3 / 2), ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ
        ≤ ∫⁻ y in openAnnulus p (ε / 8) 12, ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ :=
          lintegral_mono_set hA'
      _ = ENNReal.ofReal (∫ y in openAnnulus p (ε / 8) 12, |h y - distFn p y ^ 2| ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal iD (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hΓ

end RicciGeometry
