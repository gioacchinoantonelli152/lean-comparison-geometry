module

public import IntermediateCurvature.Splitting.AbreschGromoll

/-!
# Almost lines have small excess on a ball (step 1 of Theorem 16.1)

If `Ric ≥ -(n-1)δ`, `d(p, q±) ≥ δ⁻¹` and the excess `E(p) = d(p,q⁺) + d(p,q⁻) - d(q⁺,q⁻) ≤ δ`, then
the excess is at most `Ψ r` on the closed ball `B̄_{40 r}(p)` once `δ ≤ almostLineDelta n Ψ r`.
This is the Abresch–Gromoll excess estimate of the intermediate-curvature source
(`IntermediateCurvature.excessFn_le_of_abreschGromoll`), with explicit parameter choices.
Internal lemma for `RicciGeometry.almost_splitting` (lecture notes Theorem 16.1, Step 1 of 17.5).
-/

@[expose] public section

open Metric MeasureTheory Bundle
open scoped Manifold ContDiff ENNReal

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The Abresch–Gromoll accuracy `ϑ = min 1 (Ψ/240)`. -/
noncomputable def almostLineTheta (Ψ : ℝ) : ℝ := min 1 (Ψ / 240)

/-- The constant `D = 2^{n+2}/(n ϑⁿ)` of the Abresch–Gromoll estimate. -/
noncomputable def almostLineD (n : ℕ) (Ψ : ℝ) : ℝ :=
  2 ^ (n + 2) / (n * almostLineTheta Ψ ^ n)

/-- `s = Ψ r / (3 D (6 (n-1) (40 r)² + 1))`; the threshold for `√δ`. -/
noncomputable def almostLineS (n : ℕ) (Ψ r : ℝ) : ℝ :=
  Ψ * r / (3 * almostLineD n Ψ * (6 * ((n : ℝ) - 1) * (40 * r) ^ 2 + 1))

/-- The admissible `δ` for the excess bound `Ψ r` on `B̄_{40r}(p)`. -/
noncomputable def almostLineDelta (n : ℕ) (Ψ r : ℝ) : ℝ :=
  min (min 1 (1 / (240 * r)))
    (min (Ψ * r / 3) (min (almostLineS n Ψ r ^ 2)
      (1 / (4 * ((n : ℝ) - 1) ^ 2 * (40 * r) ^ 2 + 1))))

lemma almostLineTheta_pos {Ψ : ℝ} (hΨ : 0 < Ψ) : 0 < almostLineTheta Ψ :=
  lt_min one_pos (by positivity)

lemma almostLineD_pos {n : ℕ} (hn : 1 ≤ n) {Ψ : ℝ} (hΨ : 0 < Ψ) : 0 < almostLineD n Ψ := by
  have := almostLineTheta_pos hΨ
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold almostLineD; positivity

lemma almostLineS_pos {n : ℕ} (hn : 1 ≤ n) {Ψ r : ℝ} (hΨ : 0 < Ψ) (hr : 0 < r) :
    0 < almostLineS n Ψ r := by
  have := almostLineD_pos hn hΨ
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 ≤ 6 * ((n : ℝ) - 1) * (40 * r) ^ 2 := by
    have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    positivity
  unfold almostLineS; positivity

lemma almostLineDelta_pos {n : ℕ} (hn : 1 ≤ n) {Ψ r : ℝ} (hΨ : 0 < Ψ) (hr : 0 < r) :
    0 < almostLineDelta n Ψ r := by
  have := almostLineS_pos hn hΨ hr
  unfold almostLineDelta
  refine lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (lt_min (by positivity) ?_))
  positivity

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Step 1 of Theorem 16.1.** An almost line through `p` has excess `≤ Ψ r` on `B̄_{40r}(p)`. -/
theorem excessFn_le_of_almostLine (hn : 2 ≤ n) (hμ : IntermediateCurvature.IsRiemannianVolume n M μ)
    {δ Ψ r : ℝ} (hΨ : 0 < Ψ) (hr : 0 < r) (hδ : 0 < δ) (hδs : δ ≤ almostLineDelta n Ψ r)
    (hRic : IntermediateCurvature.RicciGE n M (-(((n : ℝ) - 1) * δ))) {p qp qm : M}
    (hp : δ⁻¹ ≤ IntermediateCurvature.distFn p qp) (hm : δ⁻¹ ≤ IntermediateCurvature.distFn p qm)
    (hE : IntermediateCurvature.excessFn qp qm p ≤ δ) {y : M}
    (hy : y ∈ closedEBall p (ENNReal.ofReal (40 * r))) :
    IntermediateCurvature.excessFn qp qm y ≤ Ψ * r := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnpos : (0 : ℝ) < n := by linarith
  -- unpack the smallness of δ
  have hd1 : δ ≤ 1 := hδs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd2 : δ ≤ 1 / (240 * r) := hδs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd3 : δ ≤ Ψ * r / 3 := hδs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd4 : δ ≤ almostLineS n Ψ r ^ 2 :=
    hδs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd5 : δ ≤ 1 / (4 * ((n : ℝ) - 1) ^ 2 * (40 * r) ^ 2 + 1) :=
    hδs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set ρ : ℝ := 40 * r with hρ
  have hρ0 : 0 < ρ := by positivity
  set ϑ := almostLineTheta Ψ with hϑ
  have hϑ0 : 0 < ϑ := almostLineTheta_pos hΨ
  have hϑ1 : ϑ ≤ 1 := min_le_left _ _
  have hϑΨ : ϑ ≤ Ψ / 240 := min_le_right _ _
  set κ : ℝ := ((n : ℝ) - 1) * δ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  -- the far-point scale
  have hδinv : 6 * ρ ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hδ]
    calc δ ≤ 1 / (240 * r) := hd2
      _ = (6 * ρ)⁻¹ := by rw [hρ]; field_simp; ring
  set T : ℝ := δ⁻¹ - 3 * ρ with hT
  have hT0 : 0 < T := by linarith
  have hT2 : δ⁻¹ ≤ 2 * T := by linarith
  have h₁ : T + 3 * ρ ≤ IntermediateCurvature.distFn p qp := by rw [hT]; linarith
  have h₂ : T + 3 * ρ ≤ IntermediateCurvature.distFn p qm := by rw [hT]; linarith
  -- the curvature scale
  have hκρ : ((n : ℝ) - 1) * κ * (2 * ρ) ^ 2 ≤ 1 := by
    have hden : 0 < 4 * ((n : ℝ) - 1) ^ 2 * ρ ^ 2 + 1 := by positivity
    have h5 := hd5
    rw [le_div_iff₀ hden] at h5
    rw [hκ]; nlinarith [sq_nonneg ρ, sq_nonneg ((n : ℝ) - 1)]
  have hyd : IntermediateCurvature.distFn p y ≤ ρ := by
    have hy' : edist y p ≤ ENNReal.ofReal ρ := hy
    unfold IntermediateCurvature.distFn
    rw [edist_comm]
    exact ENNReal.toReal_le_of_le_ofReal hρ0.le hy'
  have hAG := IntermediateCurvature.excessFn_le_of_abreschGromoll hn hμ hκ0 hRic hρ0 hT0 hϑ0 hϑ1
    hκρ h₁ h₂ hE hyd
  -- estimate the three terms
  have hsq : δ ≤ √δ := by
    have := Real.sqrt_le_sqrt hd1
    rw [Real.sqrt_one] at this
    calc δ = √δ * √δ := (Real.mul_self_sqrt hδ.le).symm
      _ ≤ √δ * 1 := by gcongr
      _ = √δ := mul_one _
  have hsqs : √δ ≤ almostLineS n Ψ r := by
    have := Real.sqrt_le_sqrt hd4
    rwa [Real.sqrt_sq (almostLineS_pos (by omega) hΨ hr).le] at this
  have hτ : IntermediateCurvature.agTau n T κ ≤ 6 * ((n : ℝ) - 1) * √δ := by
    unfold IntermediateCurvature.agTau
    have hsk : √(((n : ℝ) - 1) * κ) = ((n : ℝ) - 1) * √δ := by
      rw [hκ, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by linarith)]
    rw [hsk]
    have hT' : ((n : ℝ) - 1) / T ≤ 2 * ((n : ℝ) - 1) * δ := by
      rw [div_le_iff₀ hT0]
      have h := mul_le_mul_of_nonneg_left hT2 hδ.le
      rw [mul_inv_cancel₀ hδ.ne'] at h
      nlinarith
    nlinarith
  have hD := almostLineD_pos (by omega : 1 ≤ n) hΨ
  have hterm : 2 ^ (n + 2) * (IntermediateCurvature.agTau n T κ * ρ ^ 2 + δ) / (n * ϑ ^ n)
      ≤ Ψ * r / 3 := by
    have heq : 2 ^ (n + 2) * (IntermediateCurvature.agTau n T κ * ρ ^ 2 + δ) / (n * ϑ ^ n) =
        almostLineD n Ψ * (IntermediateCurvature.agTau n T κ * ρ ^ 2 + δ) := by
      unfold almostLineD; rw [← hϑ]; ring
    rw [heq]
    have hK : 0 ≤ 6 * ((n : ℝ) - 1) * ρ ^ 2 + 1 := by positivity
    have h1 : IntermediateCurvature.agTau n T κ * ρ ^ 2 + δ ≤
        (6 * ((n : ℝ) - 1) * ρ ^ 2 + 1) * √δ := by nlinarith [sq_nonneg ρ]
    have h2 : (6 * ((n : ℝ) - 1) * ρ ^ 2 + 1) * √δ ≤
        (6 * ((n : ℝ) - 1) * ρ ^ 2 + 1) * almostLineS n Ψ r := by gcongr
    have h3 : almostLineD n Ψ * ((6 * ((n : ℝ) - 1) * ρ ^ 2 + 1) * almostLineS n Ψ r) =
        Ψ * r / 3 := by
      unfold almostLineS; rw [← hρ]; field_simp
    calc almostLineD n Ψ * (IntermediateCurvature.agTau n T κ * ρ ^ 2 + δ)
        ≤ almostLineD n Ψ * ((6 * ((n : ℝ) - 1) * ρ ^ 2 + 1) * almostLineS n Ψ r) := by
          gcongr; exact h1.trans h2
      _ = Ψ * r / 3 := h3
  have hmid : 2 * ϑ * ρ ≤ Ψ * r / 3 := by rw [hρ]; nlinarith
  linarith

end RicciGeometry
