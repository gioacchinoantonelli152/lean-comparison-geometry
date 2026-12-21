module

public import RicciGeometry.Analysis.SobolevPoincareBallSmooth
public import RicciGeometry.BV.RelativeIsoperimetricAux

/-!
# Exercise 15.4: the Sobolev inequality on a ball

Lecture notes, p. 87. From the local `(1, 1*)`-Poincaré inequality (Theorem 14.5, second
sentence, `sobolev_poincare_of_contMDiffOn`) and Minkowski's inequality in `L^q(B)`, `q = n/(n−1)`:
`(∫_B |u|^q)^{1/q} ≤ C(n, kR²) R / |B|^{1/n} ∫_B |∇u| + |B|^{-1/n} ∫_B |u|`
with `C = sobPoincConst n (kR²)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Exercise 15.4** (lecture notes, p. 87), for `u` smooth on the ball with `u, |∇u|` integrable
there (the hypothesis class of the second sentence of Theorem 14.5, as ruled by the author). The
integrability of `|u|^{n/(n−1)}` is part of the conclusion. -/
theorem sobolev_ball_of_contMDiffOn [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u (eball p (ENNReal.ofReal R)))
    (hui : IntegrableOn u (eball p (ENNReal.ofReal R)) μ)
    (hgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) (eball p (ENNReal.ofReal R)) μ) :
    IntegrableOn (fun x ↦ |u x| ^ ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal R)) μ ∧
      (∫ x in eball p (ENNReal.ofReal R), |u x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
          ^ (((n : ℝ) - 1) / n) ≤
        sobPoincConst n (k * R ^ 2) * R / μ.real (eball p (ENNReal.ofReal R)) ^ ((1 : ℝ) / n) *
            ∫ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ +
          1 / μ.real (eball p (ENNReal.ofReal R)) ^ ((1 : ℝ) / n) *
            ∫ x in eball p (ENNReal.ofReal R), |u x| ∂μ := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  set B := eball p (ENNReal.ofReal R) with hB
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1) with hqd
  have hq1 : 1 ≤ q := one_le_hedbergExp hn
  have hq0 : 0 < q := by linarith
  have hqinv : 1 / q = ((n : ℝ) - 1) / n := one_div_div _ _
  have hfin : μ B ≠ ⊤ := measure_eball_lt_top_of_connected hμ p R
  have hpos : 0 < μ B := measure_eball_pos hμ p hR
  set V := μ.real B with hVd
  have hV : 0 < V := ENNReal.toReal_pos hpos.ne' hfin
  have hVo : μ B = ENNReal.ofReal V := (ENNReal.ofReal_toReal hfin).symm
  have : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  obtain ⟨hint, hsp⟩ := sobolev_poincare_of_contMDiffOn hn hk hRic hμ p hR hu hui hgi
  set A := ⨍ y in B, u y ∂μ with hAd
  set f : M → ℝ := fun x ↦ u x - A with hfd
  set ν := μ.restrict B with hν
  have hmeas : AEStronglyMeasurable u ν :=
    hu.continuousOn.aestronglyMeasurable isOpen_eball.measurableSet
  have hmf : AEStronglyMeasurable f ν := hmeas.sub aestronglyMeasurable_const
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hMf : MemLp f (ENNReal.ofReal q) ν := by
    rw [← integrable_norm_rpow_iff hmf hp0 hptop, hpt]
    simp only [Real.norm_eq_abs]
    exact hint
  have hMu : MemLp u (ENNReal.ofReal q) ν := by
    have := hMf.add (memLp_const (μ := ν) A)
    rwa [show f + (fun _ : M ↦ A) = u by ext x; simp [hfd]] at this
  have hIu : IntegrableOn (fun x ↦ |u x| ^ q) B μ := by
    have := (integrable_norm_rpow_iff hmeas hp0 hptop).2 hMu
    simp only [hpt, Real.norm_eq_abs] at this
    exact this
  refine ⟨hIu, ?_⟩
  -- Minkowski
  set S := (∫ x in B, |u x| ^ q ∂μ) ^ (1 / q) with hSd
  set X := (∫ x in B, |f x| ^ q ∂μ) ^ (1 / q) with hXd
  set Y := |A| * V ^ (1 / q) with hYd
  have hmink : eLpNorm u (ENNReal.ofReal q) ν ≤
      eLpNorm f (ENNReal.ofReal q) ν + eLpNorm (fun _ : M ↦ A) (ENNReal.ofReal q) ν := by
    have := eLpNorm_add_le (f := f) (g := fun _ : M ↦ A) (μ := ν) (p := ENNReal.ofReal q)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1)
    rwa [show f + (fun _ : M ↦ A) = u by ext x; simp [hfd]] at this
  have hS1 : eLpNorm u (ENNReal.ofReal q) ν = ENNReal.ofReal S := by
    rw [hMu.eLpNorm_eq_integral_rpow_norm hp0 hptop, hpt]; simp [Real.norm_eq_abs, hν, hSd]
  have hS2 : eLpNorm f (ENNReal.ofReal q) ν = ENNReal.ofReal X := by
    rw [hMf.eLpNorm_eq_integral_rpow_norm hp0 hptop, hpt]; simp [Real.norm_eq_abs, hν, hXd]
  have hS3 : eLpNorm (fun _ : M ↦ A) (ENNReal.ofReal q) ν = ENNReal.ofReal Y := by
    rw [eLpNorm_const A hp0 (Measure.restrict_eq_zero.not.2 hpos.ne'), hpt,
      Measure.restrict_apply_univ, hVo, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg hV.le (one_div_nonneg.2 hq0.le), ← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [hS1, hS2, hS3, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hmink
  have hXY : S ≤ X + Y := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmink
  -- real bookkeeping
  set C := sobPoincConst n (k * R ^ 2) with hCd
  set G := ∫ x in B, ‖rgrad (E := 𝔼 n) u x‖ ∂μ with hGd
  set I := ∫ x in B, |u x| ∂μ with hId
  set w := V ^ ((1 : ℝ) / n) with hwd
  set a := V ^ (1 / q) with had
  have hw0 : 0 < w := Real.rpow_pos_of_pos hV _
  have ha0 : 0 < a := Real.rpow_pos_of_pos hV _
  have hwa : w * a = V := by
    rw [hwd, had, ← Real.rpow_add hV, hqinv]
    have : (1 : ℝ) / n + ((n : ℝ) - 1) / n = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  have hX : X ≤ C * R / w * G := by
    have hfa : ∫ x in B, |f x| ^ q ∂μ = V * ⨍ x in B, |f x| ^ q ∂μ := by
      rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
    have hav0 : 0 ≤ ⨍ x in B, |f x| ^ q ∂μ := by
      rw [setAverage_eq]; exact smul_nonneg (inv_nonneg.2 hV.le)
        (setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ by positivity)
    have hGa : ⨍ x in B, ‖rgrad (E := 𝔼 n) u x‖ ∂μ = V⁻¹ * G := by
      rw [setAverage_eq, smul_eq_mul]
    have hsp' : (⨍ x in B, |f x| ^ q ∂μ) ^ (1 / q) ≤ C * R * (V⁻¹ * G) := by
      rw [hqinv, ← hGa]; exact hsp
    have : X = a * (⨍ x in B, |f x| ^ q ∂μ) ^ (1 / q) := by
      rw [hXd, hfa, Real.mul_rpow hV.le hav0]
    rw [this]
    calc a * (⨍ x in B, |f x| ^ q ∂μ) ^ (1 / q) ≤ a * (C * R * (V⁻¹ * G)) := by gcongr
      _ = C * R / w * G := by
        rw [← hwa]; field_simp
  have hY : Y ≤ 1 / w * I := by
    have h1 : |A| ≤ V⁻¹ * I := by
      rw [hAd, setAverage_eq, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hV.le)]
      gcongr
      exact (abs_integral_le_integral_abs).trans_eq rfl
    calc Y = |A| * a := rfl
      _ ≤ V⁻¹ * I * a := by gcongr
      _ = 1 / w * I := by rw [← hwa]; field_simp
  rw [← hqinv]
  exact hXY.trans (add_le_add hX hY)

/-- **Exercise 15.4** for `u ∈ C^∞(M)`: the hypotheses of `sobolev_ball_of_contMDiffOn` on
integrability are automatic (compactness of the closed ball). -/
theorem sobolev_ball [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) :
    IntegrableOn (fun x ↦ |u x| ^ ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal R)) μ ∧
      (∫ x in eball p (ENNReal.ofReal R), |u x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
          ^ (((n : ℝ) - 1) / n) ≤
        sobPoincConst n (k * R ^ 2) * R / μ.real (eball p (ENNReal.ofReal R)) ^ ((1 : ℝ) / n) *
            ∫ x in eball p (ENNReal.ofReal R), ‖rgrad (E := 𝔼 n) u x‖ ∂μ +
          1 / μ.real (eball p (ENNReal.ofReal R)) ^ ((1 : ℝ) / n) *
            ∫ x in eball p (ENNReal.ofReal R), |u x| ∂μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hcpt := isCompact_closedEBall_of_complete n p (r := ENNReal.ofReal R) ENNReal.ofReal_ne_top
  exact sobolev_ball_of_contMDiffOn hn hk hRic hμ p hR hu.contMDiffOn
    ((hu.continuous.continuousOn.integrableOn_compact hcpt).mono_set eball_subset_closedEBall)
    (((continuous_norm_rgrad hu).continuousOn.integrableOn_compact hcpt).mono_set
      eball_subset_closedEBall)

end RicciGeometry
