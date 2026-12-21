module

public import RicciGeometry.Comparison.VolumeConvergenceLowerLocal
public import RicciGeometry.Cone.VolumeConeScale
public import RicciGeometry.Cone.RescaleManifold

/-!
# The local volume lower bound at small scales

Proof route, step 5. The unit-scale lemma
`exists_local_volume_lower` is transported to every scale `0 < s ≤ 1` through the rescaled manifold
`(M, s⁻² g)` (`IntermediateCurvature.Rescale s⁻¹ M`): Ricci bound `Ric ≥ (n − 1)k s²`, Riemannian
volume `s⁻ⁿ μ`, balls `B^{s⁻²g}_t = B^g_{st}`, and `d_pGH` scaled by `s⁻¹`.

* `pghEDist_eball_toRescale` — `d_pGH` of the balls `B_R(x)` of `(M, s⁻²g)` and `B_R(0)` is
  `s⁻¹ d_pGH(B_{sR}(x), B_{sR}(0))`;
* **`exists_local_volume_lower_scaled`** (CONDITIONAL on `CoveringLemmaInput`): if
  `d_pGH(B_{sR₀}(x), B_{sR₀}(0)) < s δ₀`, then `(1 − θ) ω_n (s/4)ⁿ ≤ Vol(B_{s/4}(x))`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Scaling of `d_pGH` for the balls of a rescaled extended metric space:
`d_pGH(B^{(M, s⁻¹d)}_R(x), B_R(0)) = s⁻¹ d_pGH(B_{sR}(x), B_{sR}(0))`. -/
theorem pghEDist_eball_toRescale {M : Type u} [EMetricSpace M] (n : ℕ) (x : M) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) [Fact (0 < s⁻¹)] :
    pghEDist (EBall (toRescale s⁻¹ x) R) (EBall (0 : 𝔼 n) R) (EBall.center _ hR)
        (EBall.center _ hR) =
      ENNReal.ofReal s⁻¹ * pghEDist (EBall x (s * R)) (EBall (0 : 𝔼 n) (s * R))
        (EBall.center x (mul_pos hs hR)) (EBall.center _ (mul_pos hs hR)) := by
  have hsR : s⁻¹ * (s * R) = R := by field_simp
  have hpre := toRescale_preimage_eball_ofReal (c := s⁻¹) x (s * R)
  rw [hsR] at hpre
  have hmem : ∀ a : EBall (toRescale s⁻¹ x) R, ofRescale a.1 ∈ eball x (ENNReal.ofReal (s * R)) := by
    intro a
    rw [← hpre]
    exact a.2
  let φ : EBall (toRescale s⁻¹ x) R → EBall x (s * R) := fun a ↦ ⟨ofRescale a.1, hmem a⟩
  have hmem' : ∀ v : EBall (0 : 𝔼 n) R, s • v.1 ∈ eball (0 : 𝔼 n) (ENNReal.ofReal (s * R)) := by
    intro v
    have hv : dist (0 : 𝔼 n) v.1 < R := mem_eball_ofReal_iff.1 v.2
    rw [mem_eball_ofReal_iff, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [dist_zero_left] at hv
    exact mul_lt_mul_of_pos_left hv hs
  let ψ : EBall (0 : 𝔼 n) R → EBall (0 : 𝔼 n) (s * R) := fun v ↦ ⟨s • v.1, hmem' v⟩
  have h := pghEDist_eq_of_scale (inv_pos.2 hs) φ ?_ ?_ ψ ?_ ?_ (EBall.center _ hR)
    (EBall.center _ hR)
  · rw [h]
    congr 2
    exact Subtype.ext (by simp [ψ, EBall.center])
  · intro b
    have hb : toRescale s⁻¹ b.1 ∈ eball (toRescale s⁻¹ x) (ENNReal.ofReal R) := by
      have : b.1 ∈ toRescale s⁻¹ ⁻¹' eball (toRescale s⁻¹ x) (ENNReal.ofReal R) := by
        rw [hpre]; exact b.2
      exact this
    exact ⟨⟨toRescale s⁻¹ b.1, hb⟩, rfl⟩
  · intro a b
    rw [dist_edist, dist_edist, EBall.edist_eq, EBall.edist_eq, edist_rescale,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 hs).le]
  · intro w
    have hw : dist (0 : 𝔼 n) w.1 < s * R := mem_eball_ofReal_iff.1 w.2
    refine ⟨⟨s⁻¹ • w.1, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_eball_ofReal_iff, dist_zero_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hs)]
      rw [dist_zero_left] at hw
      rw [inv_mul_lt_iff₀ hs]
      exact hw
    · show s • s⁻¹ • w.1 = w.1
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  · intro a b
    rw [EBall.dist_eq, EBall.dist_eq]
    show dist a.1 b.1 = s⁻¹ * dist (s • a.1) (s • b.1)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ hs.ne',
      one_mul]

/-- **The local volume lower bound at scale `s`** (CONDITIONAL on `CoveringLemmaInput`). -/
theorem exists_local_volume_lower_scaled (m : ℕ) {θv : ℝ} (hθv : 0 < θv) (hθv1 : θv ≤ 1) :
    ∃ R₀ : ℝ, ∃ hR₀ : 0 < R₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Λ₀ : ℝ, 0 < Λ₀ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        CoveringLemmaInput.{u} → IsRiemannianVolume (m + 1) M μ →
        ∀ k : ℝ, -Λ₀ ≤ k → k ≤ 0 → RicciGE (m + 1) M (m * k) →
        ∀ (x : M) (s : ℝ) (hs : 0 < s), s ≤ 1 →
        pghEDist (EBall x (s * R₀)) (EBall (0 : 𝔼 (m + 1)) (s * R₀))
            (EBall.center x (mul_pos hs hR₀)) (EBall.center 0 (mul_pos hs hR₀)) <
          ENNReal.ofReal (s * δ₀) →
        ENNReal.ofReal ((1 - θv) * (unitBallVolume (m + 1) * (s / 4) ^ (m + 1))) ≤
          μ (eball x (ENNReal.ofReal (s / 4))) := by
  obtain ⟨R₀, hR₀, δ₀, hδ₀, Λ₀, hΛ₀, H⟩ := exists_local_volume_lower.{u} m hθv hθv1
  refine ⟨R₀, hR₀, δ₀, hδ₀, Λ₀, hΛ₀, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ μ hcov hμ k hk hk0 hRic x s hs hs1 hpgh
  have : Fact (0 < s⁻¹) := ⟨inv_pos.2 hs⟩
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  have hks : -Λ₀ ≤ k * s ^ 2 := by
    have : k ≤ k * s ^ 2 := by nlinarith
    linarith
  have hks0 : k * s ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 (sq_nonneg s)
  have hRicN : RicciGE (m + 1) (Rescale s⁻¹ M) (m * (k * s ^ 2)) := by
    have h := (ricciGE_rescale_iff (n := m + 1) (c := s⁻¹) ((m : ℝ) * k)).2 hRic
    have e : (m : ℝ) * k / s⁻¹ ^ 2 = m * (k * s ^ 2) := by
      rw [inv_pow, div_inv_eq_mul]; ring
    rwa [e] at h
  have hpgh' : pghEDist (EBall (toRescale s⁻¹ x) R₀) (EBall (0 : 𝔼 (m + 1)) R₀)
      (EBall.center _ hR₀) (EBall.center 0 hR₀) < ENNReal.ofReal δ₀ := by
    rw [pghEDist_eball_toRescale (m + 1) x hs hR₀]
    calc ENNReal.ofReal s⁻¹ * pghEDist (EBall x (s * R₀)) (EBall (0 : 𝔼 (m + 1)) (s * R₀))
          (EBall.center x (mul_pos hs hR₀)) (EBall.center _ (mul_pos hs hR₀))
        < ENNReal.ofReal s⁻¹ * ENNReal.ofReal (s * δ₀) :=
          (ENNReal.mul_lt_mul_iff_right (by simpa using hs) ENNReal.ofReal_ne_top).2 hpgh
      _ = ENNReal.ofReal δ₀ := by
          rw [← ENNReal.ofReal_mul (inv_pos.2 hs).le, ← mul_assoc, inv_mul_cancel₀ hs.ne',
            one_mul]
  have h := H (Rescale s⁻¹ M) (rescaleMeasure (m + 1) s⁻¹ μ) hcov (isRiemannianVolume_rescale hμ)
    (k * s ^ 2) hks hks0 hRicN (toRescale s⁻¹ x) hpgh'
  have hball := rescaleMeasure_eball (n := m + 1) (c := s⁻¹) μ x (s / 4)
  have e14 : s⁻¹ * (s / 4) = 1 / 4 := by field_simp
  rw [e14] at hball
  rw [hball] at h
  -- multiply by `sⁿ`
  have hsn : 0 < s ^ (m + 1) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (s ^ (m + 1)))
  have e1 : ENNReal.ofReal (s ^ (m + 1)) * (ENNReal.ofReal (s⁻¹ ^ (m + 1)) *
      μ (eball x (ENNReal.ofReal (s / 4)))) = μ (eball x (ENNReal.ofReal (s / 4))) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hsn.le, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow,
      ENNReal.ofReal_one, one_mul]
  have e2 : ENNReal.ofReal (s ^ (m + 1)) *
      ENNReal.ofReal ((1 - θv) * (unitBallVolume (m + 1) * (1 / 4) ^ (m + 1))) =
      ENNReal.ofReal ((1 - θv) * (unitBallVolume (m + 1) * (s / 4) ^ (m + 1))) := by
    rw [← ENNReal.ofReal_mul hsn.le]
    congr 1
    rw [div_pow, div_pow, one_pow]
    ring
  rw [e1, e2] at h2
  exact h2

end RicciGeometry
