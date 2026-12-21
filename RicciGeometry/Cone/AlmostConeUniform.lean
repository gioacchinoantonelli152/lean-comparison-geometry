module

public import RicciGeometry.Cone.Lemma1810
public import RicciGeometry.Cone.Colding

/-!
# Uniform versions of (35), Proposition 18.8, Lemma 18.10 and (37)

Convention: Theorems 18.1 and 18.7 are kept as printed, and the
**uniform version** given by the notes' proof — curvature `Ric ≥ −(n − 1)δ′` with `δ′ ∈ [0, δ]`,
model `V(n, −δ′, ·)` in the pinching, threshold `δ` — is added as a supplement (used for 18.6).
The proof of the notes (pp. 122–132) uses the pinching hypothesis only through (35), so the
lemmas of Lecture 18 hold under the uniform hypotheses

* (#0′) `Ric ≥ −(n − 1)δ′`, `0 ≤ δ′ ≤ δ`;
* (#2u) `|B_8(p)|/V(n, −δ′, 8) − |B_16(p)|/V(n, −δ′, 16) < δ` (the printed (#2) of 18.7 with
  the model `−δ′`);

with the same `Ψ(δ | n, ν, ε)`. At `δ′ = δ`, (#2u) is (#2) of Theorem 18.7, which is implied by
(#2′) for `δ ≤ 8` (`pinching_eight_of_pinching`). The hypotheses are monotone in `δ` (for fixed
`δ′`), which the limit argument of §18.6 needs.

The proofs below rerun the proofs of `eq_thirtyfive_twelve`, `wide_conical_bounds_connected`,
`lemma_18_10_connected` (and, in `AlmostConeColding.lean`, `colding_37_connected`) with the
uniform pinching (the curvature bound `δ′ ≤ δ` is fed to the unchanged intermediate steps as
`Ric ≥ −(n − 1)δ`).

* `ricciGE_uniform_mono`, `pinching_twelve_uniform`, `abs_volModel_sub_modelArea_le_uniform` —
  helpers;
* `eq_thirtyfive_uniform` — (35) up to radius `12` under the uniform pinching;
* `wide_conical_bounds_uniform` — Proposition 18.8 on the wide annulus, uniform version;
* `lemma_18_10_uniform_connected`, **`lemma_18_10_uniform`** — Lemma 18.10, uniform version.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanUniform (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

section General

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `Ric ≥ −(n − 1)δ′` implies `Ric ≥ −(n − 1)δ` for `δ′ ≤ δ`. -/
theorem ricciGE_uniform_mono {δ' δ : ℝ} (hRic : RicciGE n M (-(((n : ℝ) - 1) * δ')))
    (hδ : δ' ≤ δ) : RicciGE n M (-(((n : ℝ) - 1) * δ)) := by
  intro z e v
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0
    subst hv
    simp
  · have h1 : -(((n : ℝ) - 1) * δ) ≤ -(((n : ℝ) - 1) * δ') := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (hRic z e v)

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- The uniform (#2u) implies the uniform pinching between the radii `12` and `16`
(Bishop–Gromov with the model `−δ′`). -/
theorem pinching_twelve_uniform [CompleteSpace M] {δ' δ : ℝ} (hδ : 0 < δ) (hδ' : 0 ≤ δ')
    (hRic : RicciGE n M (-(((n : ℝ) - 1) * δ'))) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (p : M)
    (h2 : ballVolume μ p 8 / volModel n (-δ') 8 - ballVolume μ p 16 / volModel n (-δ') 16 < δ) :
    ballVolume μ p 12 / volModel n (-δ') 12 - ballVolume μ p 16 / volModel n (-δ') 16 < δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ r, volModel 0 (-δ') r = 0 := fun r ↦ by simp [volModel, sphereArea]
    simp only [h0, div_zero, sub_zero]
    exact hδ
  · have hRic' : RicciGE n M (((n : ℝ) - 1) * (-δ')) := by rw [mul_neg]; exact hRic
    have := ballVolume_div_volModel_antitone hn (by linarith) hRic' hμ p (r := 8) (s := 12)
      (by norm_num) (by norm_num)
    linarith

end General

/-- The model bound `|n V(s) − s S(s)| ≤ C₁ δ` for the model `−δ′`, `0 ≤ δ′ ≤ δ ≤ 1`,
`0 < s ≤ 12`. -/
theorem abs_volModel_sub_modelArea_le_uniform (m : ℕ) {δ' δ s : ℝ} (hδ' : 0 ≤ δ') (hδ'δ : δ' ≤ δ)
    (hδ1 : δ ≤ 1) (hs : 0 < s) (hs12 : s ≤ 12) :
    |((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ') s - s * modelArea (m + 1) (-δ') s| ≤
      sphereArea (m + 1) * 12 ^ (m + 1) * (72 * m * Real.exp (72 * m)) * δ := by
  have hC : 0 ≤ sphereArea (m + 1) * 12 ^ (m + 1) * (72 * m * Real.exp (72 * m)) :=
    mul_nonneg (mul_nonneg (sphereArea_pos (Nat.add_one_pos m)).le (by positivity))
      (by positivity)
  rcases hδ'.eq_or_lt with h0 | hpos
  · subst h0
    have e : ((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-0) s - s * modelArea (m + 1) (-0) s = 0 := by
      rw [neg_zero, volModel_zero_curv (Nat.add_one_pos m), modelArea, sn_zero_curv,
        Nat.add_sub_cancel]
      have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [e, abs_zero]
    exact mul_nonneg hC (by linarith)
  · exact (abs_volModel_sub_modelArea_le_twelve m hpos (hδ'δ.trans hδ1) hs hs12).trans
      (mul_le_mul_of_nonneg_left hδ'δ hC)

/-- **(35), uniform version, up to radius 12**: the proof of `eq_thirtyfive_twelve` with the
model `−δ′` (`0 ≤ δ′ ≤ δ ≤ 1`): `|n |B_s(p)| − s P(s)| ≤ C δ` for `0 < s ≤ 12`. -/
theorem eq_thirtyfive_uniform (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ' δ : ℝ, 0 ≤ δ' → δ' ≤ δ → δ ≤ 1 →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ')) →
        ∀ (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))), IsOrthonormalCoord p L →
        ballVolume μ p 12 / volModel (m + 1) (-δ') 12 -
          ballVolume μ p 16 / volModel (m + 1) (-δ') 16 < δ →
        ∀ s : ℝ, 0 < s → s ≤ 12 →
          |((m + 1 : ℕ) : ℝ) * ballVolume μ p s - s * (polarPerimeter p L s).toReal| ≤ C * δ := by
  have hA0 : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.add_one_pos m)
  set A := sphereArea (m + 1) with hA
  set V0 := volModel (m + 1) 0 with hV0
  set c16 := Real.cosh 16 ^ m with hc16
  set D0 := V0 16 - V0 12 with hD0
  have hD0pos : 0 < D0 := by
    rw [hD0, hV0, volModel_zero_curv (Nat.add_one_pos m), volModel_zero_curv (Nat.add_one_pos m),
      ← sub_div]
    apply div_pos _ (by positivity)
    rw [← mul_sub]
    exact mul_pos hA0 (sub_pos.2 (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)))
  set K := (c16 * V0 16) ^ 2 / D0 with hK
  set C₁ := A * 12 ^ (m + 1) * (72 * m * Real.exp (72 * m)) with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (mul_nonneg hA0.le (by positivity)) (by positivity)
  have hK0 : 0 ≤ K := div_nonneg (sq_nonneg _) hD0pos.le
  refine ⟨((m + 1 : ℕ) : ℝ) * K + C₁, add_nonneg (mul_nonneg (Nat.cast_nonneg _) hK0) hC₁0, ?_⟩
  intro δ' δ hδ' hδ'δ hδ1 M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p L hL h2 s hs hs8
  have hκ : -δ' ≤ 0 := by linarith
  have hδ0 : 0 ≤ δ := hδ'.trans hδ'δ
  have hR := ricciGE_mul_neg_of_pinching hRic
  have hn1 : 0 < m + 1 := Nat.add_one_pos m
  set V := volModel (m + 1) (-δ') with hV
  have hV8 : 0 < V 12 := volModel_pos hn1 hκ (by norm_num)
  have hV16 : 0 < V 16 := volModel_pos hn1 hκ (by norm_num)
  have hV16le : V 16 ≤ c16 * V0 16 := by
    have h := volModel_le_mul_volModel_zero (n := m + 1) hκ (r := 16) (by norm_num)
      (L := 16 ^ 2) (by nlinarith)
    rwa [Real.sqrt_sq (by norm_num), Nat.add_sub_cancel] at h
  have hD : D0 ≤ V 16 - V 12 := by
    rw [hD0, hV0, hV, ← integral_modelArea, ← integral_modelArea]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_modelArea _ _).intervalIntegrable _ _)
      ((continuous_modelArea _ _).intervalIntegrable _ _) fun t ht ↦ ?_
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    simp only [modelArea, sn_zero_curv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 (self_le_sn hκ ht0) _) hA0.le
  have hV8le : V 12 ≤ V 16 := by
    have := volModel_sub_nonneg (m + 1) hκ (by norm_num : (0 : ℝ) ≤ 12)
      (by norm_num : (12 : ℝ) ≤ 16)
    linarith
  have hKb : V 12 * V 16 ≤ K * (V 16 - V 12) := by
    have hKD : K * D0 = (c16 * V0 16) ^ 2 := div_mul_cancel₀ _ hD0pos.ne'
    have h1 : K * D0 ≤ K * (V 16 - V 12) := mul_le_mul_of_nonneg_left hD hK0
    have h2 : V 16 ^ 2 ≤ (c16 * V0 16) ^ 2 := pow_le_pow_left₀ hV16.le hV16le 2
    have h3 : V 12 * V 16 ≤ V 16 * V 16 := mul_le_mul_of_nonneg_right hV8le hV16.le
    linarith
  have hDpos : 0 < V 16 - V 12 := hD0pos.trans_le hD
  exact thirtyfive_core (Nat.cast_nonneg _) (modelArea_pos hn1 hκ hs)
    (modelArea_pos hn1 hκ (by norm_num)) (volModel_pos hn1 hκ hs).le hV8 hV16 hδ0 hDpos
    ENNReal.toReal_nonneg (perimeter_le_modelArea_real hκ hR hL hs)
    (perimeter_mul_le_real hκ hR hL hs hs8)
    (by simpa [volModel_zero_radius, ballVolume_zero] using
      perimeter_mul_volModel_le hμ hκ hR hL hs le_rfl hs.le le_rfl)
    (perimeter_mul_volModel_le hμ hκ hR hL (r := 12) (by norm_num) hs.le hs8 le_rfl)
    (volModel_mul_le_perimeter hμ hκ hR hL (r := 12) (by norm_num) le_rfl
      (by norm_num : (12 : ℝ) ≤ 16))
    h2 hKb (abs_volModel_sub_modelArea_le_uniform m hδ' hδ'δ hδ1 hs hs8)


/-- **Proposition 18.8 on the wide annulus, uniform version** (connected `M`, `n = m + 1`). -/
theorem wide_conical_bounds_uniform (m : ℕ) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (m : ℝ) * δ * (5 / 2) ^ 2 ≤ gcKappa (m + 1) → (m : ℝ) * (m * δ) * 12 ^ 2 ≤ 1 →
      ∀ δ' : ℝ, 0 ≤ δ' → δ' ≤ δ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ')) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal 8))).toReal / volModel (m + 1) (-δ') 8 -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel (m + 1) (-δ') 16 < δ →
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
  obtain ⟨C, hC0, h35⟩ := eq_thirtyfive_uniform.{u} m
  refine ⟨C, hC0, ?_⟩
  intro δ hδ hδ1 hκg hκ12 δ' hδ'0 hδ'δ M _ _ _ _ _ _ _ _ _ _ μ hμ hRic' p hν1 h2u
  have hRic := ricciGE_uniform_mono hRic' hδ'δ
  have h2 := pinching_twelve_uniform hδ hδ'0 hRic' hμ p h2u
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  obtain ⟨h, hh, hΔ, hhA, i1, hL1, iD, hΓ⟩ := wide_step1 hμ hν hε hε2 hC0 hδ hδ1 hκ12 hRic p
    hν1 hL fun s hs hsb ↦ h35 δ' δ hδ'0 hδ'δ hδ1 M μ hμ hRic' p L hL h2 s hs hsb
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

/-- **Lemma 18.10 on a connected manifold, uniform version** (`n = m + 1`). -/
theorem lemma_18_10_uniform_connected (m : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ δ' : ℝ, 0 ≤ δ' → δ' ≤ δ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ')) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal 8))).toReal / volModel (m + 1) (-δ') 8 -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel (m + 1) (-δ') 16 < δ →
        ∀ x ∈ annulus p ε 1, ∀ z₁ ∈ annulus p ε 1, ∀ z₂ ∈ annulus p ε 1,
          |(edist p z₂).toReal - ((edist p z₁).toReal + (edist z₁ z₂).toReal)| < δ →
          |((edist x z₁).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₁ p).toReal ^ 2) /
              (2 * (edist z₁ p).toReal * (edist x p).toReal) -
            ((edist x z₂).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₂ p).toReal ^ 2) /
              (2 * (edist z₂ p).toReal * (edist x p).toReal)| ≤ τ := by
  -- parameters
  set ε' : ℝ := min ε (1 / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'4 : ε' ≤ 1 / 4 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨ηc₀, hηc₀, hcone₀⟩ := cone_algebra hε'0 (by linarith) hτ
  set ηc : ℝ := min ηc₀ 1 with hηcdef
  have hηc : 0 < ηc := lt_min hηc₀ one_pos
  have hηc1 : ηc ≤ 1 := min_le_right _ _
  have hcone : ConeAlgebraBound ε' τ ηc := hcone₀.mono (min_le_left _ _)
  set η : ℝ := min (ε' / 32) (ηc / 32) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η ≤ ε' / 32 := min_le_left _ _
  have hηc' : 32 * η ≤ ηc := by have := min_le_right (ε' / 32) (ηc / 32); linarith
  set ρ : ℝ := min (ε' / 8) (ηc / 64) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρε : ρ ≤ ε' / 8 := min_le_left _ _
  have hρc : ρ ≤ ηc / 64 := min_le_right _ _
  have hρ2 : ρ < 1 / 2 := by linarith
  set θ : ℝ := min (ρ ^ 2) (min (η / 16) (min (ε' * η) ((ηc / 64) ^ 2))) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hθρ : θ ≤ ρ ^ 2 := min_le_left _ _
  have hθη : θ < η / 8 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith)
  have hθεη : θ ≤ ε' * η := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθc2 : θ ≤ (ηc / 64) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set κ : ℝ := (ηc / 64) ^ 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκdef]; nlinarith
  have hsqθ : √θ ≤ ηc / 64 := by
    calc √θ ≤ √((ηc / 64) ^ 2) := Real.sqrt_le_sqrt hθc2
      _ = ηc / 64 := Real.sqrt_sq (by positivity)
  have hsqκ : √κ ≤ ηc / 64 := by rw [hκdef, Real.sqrt_sq (by positivity)]
  have hθc : θ ≤ ηc := hθc2.trans (by nlinarith)
  have hκc : 5 * κ + 2 * (8 * ρ + 2 * θ + 2 * √θ + 2 * √κ) ≤ ηc := by
    have h1 : κ ≤ ηc / 64 := by rw [hκdef]; nlinarith
    have h2 : θ ≤ ηc / 64 := hθc2.trans (by nlinarith)
    linarith
  set c₀ : ℝ := ν * volModel (m + 1) (-1) (η / 2) / volModel (m + 1) (-1) 2 with hc₀def
  have hc₀ : 0 < c₀ := by
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := η / 2)
      (by positivity)
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := 2) (by norm_num)
    positivity
  set V₁ : ℝ := volModel (m + 1) (-1) 1 with hV₁def
  have hV₁ : 0 < V₁ := volModel_pos (by omega) (by norm_num) (by norm_num)
  set T₀ : ℝ := 1 / (16 * ρ ^ 2) with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  obtain ⟨C, -, hB⟩ := wide_conical_bounds_uniform.{u} m hν hρ hρ2
  have hG0 := w188G_nonneg m hρ
  set Cd : ℝ := w188G m ρ + 2 * (3 / 2) with hCd
  have hCd0 : 0 < Cd := by rw [hCd]; linarith
  obtain ⟨τ', hτ', h189⟩ := lemma_18_9_of_ricciGE_pointwise.{u} (m + 1) hν hρ hρ2 (div_pos hθ hCd0)
  obtain ⟨-, -, hΓ0, hB0, -, hH0⟩ := w188_zero m ν ρ C
  have hsc : Continuous fun δ : ℝ ↦ segConst m (-δ * 1 ^ 2) := by unfold segConst; fun_prop
  have t1 : ∀ᶠ δ in 𝓝 (0 : ℝ), T₀ * (segConst m (-δ * 1 ^ 2) * 1 * (2 * V₁) *
      w188Hess m ν ρ C δ) < κ * c₀ / 3 * c₀ := by
    have hc : Continuous fun δ : ℝ ↦ T₀ * (segConst m (-δ * 1 ^ 2) * 1 * (2 * V₁) *
        w188Hess m ν ρ C δ) := by
      have := continuous_w188Hess m ν ρ C
      fun_prop
    exact (hc.tendsto' 0 0 (by simp [hH0])).eventually (gt_mem_nhds (by positivity))
  have t2 : ∀ᶠ δ in 𝓝 (0 : ℝ), T₀ * w188B m ν ρ C δ < κ * c₀ / 3 :=
    ((continuous_const.mul (continuous_w188B m ν ρ C)).tendsto' 0 0 (by simp [hB0])).eventually
      (gt_mem_nhds (by positivity))
  have t3 : ∀ᶠ δ in 𝓝 (0 : ℝ), w188Γ m ν ρ C δ < Cd * τ' :=
    ((continuous_w188Γ m ν ρ C).tendsto' 0 0 hΓ0).eventually (gt_mem_nhds (mul_pos hCd0 hτ'))
  have t4 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < η :=
    (continuous_id.tendsto' 0 0 rfl).eventually (gt_mem_nhds hη)
  have hgk0 : 0 < gcKappa (m + 1) := by unfold gcKappa; positivity
  have t5 : ∀ᶠ δ in 𝓝 (0 : ℝ), (m : ℝ) * δ * (5 / 2) ^ 2 < gcKappa (m + 1) :=
    ((by fun_prop : Continuous fun δ : ℝ ↦ (m : ℝ) * δ * (5 / 2) ^ 2).tendsto' 0 0
      (by simp)).eventually (gt_mem_nhds hgk0)
  have t6 : ∀ᶠ δ in 𝓝 (0 : ℝ), (m : ℝ) * (m * δ) * 12 ^ 2 < 1 :=
    ((by fun_prop : Continuous fun δ : ℝ ↦ (m : ℝ) * (m * δ) * 12 ^ 2).tendsto' 0 0
      (by simp)).eventually (gt_mem_nhds one_pos)
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.1
    (t1.and (t2.and (t3.and (t4.and (t5.and t6)))))
  refine ⟨r' / 2, by positivity,
    fun δ hδ hδr δ' hδ'0 hδ'δ M _ _ _ _ _ _ _ _ _ _ μ hμ hRic' p hν1 h2u ↦ ?_⟩
  have hRic := ricciGE_uniform_mono hRic' hδ'δ
  have hd : dist δ 0 < r' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hball hd
  have hδ1 : δ ≤ 1 := by linarith
  -- the conical function on the wide annulus
  obtain ⟨h, hh, hΔ, hGb, hHess, hbS, hγA⟩ :=
    hB δ hδ hδ1 k5.le k6.le δ' hδ'0 hδ'δ M μ hμ hRic' p hν1 h2u
  -- (d) via Lemma 18.9 with threshold `θ`
  have hdh : ∀ y ∈ annulus p ρ 1, |h y - distFn p y ^ 2| ≤ θ := by
    have hA'U : annulus p (3 * ρ / 4) (3 / 2) ⊆ openAnnulus p (ρ / 4) 4 := fun y hy ↦ by
      obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
      exact ⟨by linarith, by linarith⟩
    have hUΩ : openAnnulus p (ρ / 4) 4 ⊆ openAnnulus p (ρ / 8) 12 := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hprem := conical_pointwise_premise (n := m + 1) (isOpen_openAnnulus p (ρ / 4) 4)
      hA'U ((hh.mono hUΩ).of_le (by simp)) hG0
      (fun y hy ↦ hGb y hy.1.le (by linarith [hy.2])) p (R := 3 / 2)
      (fun y hy ↦ (mem_annulus_iff_distFn.1 hy).2.le) hCd0
    have hint : ∫⁻ y in annulus p (3 * ρ / 4) (3 / 2),
        ENNReal.ofReal |(h y - distFn p y ^ 2) / Cd| ∂μ ≤ ENNReal.ofReal τ' := by
      have e : ∀ y, ENNReal.ofReal |(h y - distFn p y ^ 2) / Cd| =
          ENNReal.ofReal Cd⁻¹ * ENNReal.ofReal |h y - distFn p y ^ 2| := fun y ↦ by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hCd0.le), abs_div, abs_of_pos hCd0,
          div_eq_inv_mul]
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal Cd⁻¹ * ∫⁻ y in annulus p (3 * ρ / 4) (3 / 2),
            ENNReal.ofReal |h y - distFn p y ^ 2| ∂μ
          ≤ ENNReal.ofReal Cd⁻¹ * ENNReal.ofReal (w188Γ m ν ρ C δ) := by gcongr
        _ = ENNReal.ofReal (Cd⁻¹ * w188Γ m ν ρ C δ) :=
            (ENNReal.ofReal_mul (inv_nonneg.2 hCd0.le)).symm
        _ ≤ ENNReal.ofReal τ' := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_mul_le_iff₀ hCd0]; exact k3.le
    intro y hy
    have key := h189 δ hδ hδ1 M μ hμ hRic p hν1
      (fun y ↦ (h y - distFn p y ^ 2) / Cd) hprem hint y hy
    simp only [abs_div, abs_of_pos hCd0] at key
    rwa [div_le_div_iff_of_pos_right hCd0] at key
  have hKm : MeasurableSet (trajRegion p ρ η) := (isClosed_trajRegion p ρ η).measurableSet
  have hbS' := hbS _ (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hKm
  intro x hx z₁ hz₁ z₂ hz₂ hal
  have hsub : annulus p ε 1 ⊆ annulus p ε' 1 := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_annulus_iff_distFn.1 hy
    exact mem_annulus_iff_distFn.2 ⟨by linarith, h2⟩
  exact lemma_1810_step hμ hδ hδ1 hRic hν hν1 hε'0 hε'4 hcone hη hηε hηc' k4.le hρ hρε hθ hθρ
    hθη hθεη hθc hκ hκ1 hκc (w188B_nonneg m (C := C) hν hρ hδ.le) k1 k2 hh hΔ hHess hbS' hdh
    x (hsub hx) z₁ (hsub hz₁) z₂ (hsub hz₂) hal

/-- **Lemma 18.10, uniform version**: for every `n`, `ν > 0`, `ε > 0`, `τ > 0` there
is `δ₀ > 0` such that for every `δ ∈ (0, δ₀]`, `δ′ ∈ [0, δ]`, every complete Riemannian
`n`-manifold with `Ric ≥ −(n − 1)δ′`, every `p` with
`|B_8(p)|/V(n, −δ′, 8) − |B_16(p)|/V(n, −δ′, 16) < δ` and `|B_1(p)| ≥ ν`, and all
`x, z₁, z₂ ∈ B_1(p) ∖ B_ε(p)` with `|d(p, z₂) − (d(p, z₁) + d(z₁, z₂))| < δ`, the conclusion of
Lemma 18.10 holds with `τ`. -/
theorem lemma_18_10_uniform (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ δ' : ℝ, 0 ≤ δ' → δ' ≤ δ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ')) →
        ∀ p : M,
        (μ (eball p (ENNReal.ofReal 8))).toReal / volModel n (-δ') 8 -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ') 16 < δ →
        ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ x ∈ annulus p ε 1, ∀ z₁ ∈ annulus p ε 1, ∀ z₂ ∈ annulus p ε 1,
          |(edist p z₂).toReal - ((edist p z₁).toReal + (edist z₁ z₂).toReal)| < δ →
          |((edist x z₁).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₁ p).toReal ^ 2) /
              (2 * (edist z₁ p).toReal * (edist x p).toReal) -
            ((edist x z₂).toReal ^ 2 - (edist x p).toReal ^ 2 - (edist z₂ p).toReal ^ 2) /
              (2 * (edist z₂ p).toReal * (edist x p).toReal)| ≤ τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the annulus is empty
    refine ⟨1, one_pos, fun δ _ _ δ' _ _ M _ _ _ _ _ _ _ _ _ μ _ _ p _ _ x hx ↦ ?_⟩
    exfalso
    have hx1 : edist p x ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hx.1)
    have := eq_of_edist_ne_top_of_dim_zero hx1
    subst this
    exact hx.2 (mem_eball_self (ENNReal.ofReal_pos.2 hε))
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨δ₀, hδ₀, hmain⟩ := lemma_18_10_uniform_connected.{u} m hν hε hτ
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ δ' hδ'0 hδ'δ M _ _ _ _ _ _ _ _ _ μ hμ hRic p h2u hν1 x hx z₁ hz₁
    z₂ hz₂ hal ↦ ?_⟩
  set U := componentOpens (𝔼 (m + 1)) p with hUdef
  set pU : U := ⟨p, mem_componentOpens _ p⟩ with hpU
  have hball : ∀ r : ℝ, μ.comap Subtype.val (eball pU (ENNReal.ofReal r)) =
      μ (eball p (ENNReal.ofReal r)) := fun r ↦
    comap_eball_component (𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) μ p _
  have hmem : ∀ y ∈ annulus p ε 1, y ∈ (U : Set M) := fun y hy ↦
    mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 (m + 1)))
      (ne_top_of_lt (mem_eball'.1 hy.1))
  exact hmain δ hδ hδδ₀ δ' hδ'0 hδ'δ U (μ.comap Subtype.val) (isRiemannianVolume_comap U hμ)
    (ricciGE_restrict U hRic) pU (by rw [hball]; exact hν1) (by simp only [hball]; exact h2u)
    ⟨x, hmem x hx⟩ hx ⟨z₁, hmem z₁ hz₁⟩ hz₁ ⟨z₂, hmem z₂ hz₂⟩ hz₂ hal

end RicciGeometry
