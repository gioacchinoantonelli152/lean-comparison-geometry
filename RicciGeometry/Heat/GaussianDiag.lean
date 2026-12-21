module

public import RicciGeometry.Heat.HeatKernelBasic
public import RicciGeometry.Heat.LiYauHarnack
public import RicciGeometry.Cone.VolumePinching
public import RicciGeometry.Analysis.SobolevPoincare

/-!
# Theorem 11.6 (3): the on-diagonal upper bound

For `M` complete and connected with `Ric ≥ 0`, `μ` the Riemannian volume and `H` with `IsHeatKernel n μ H`
(only `mass_le` is used, not minimality or stochastic completeness):
`H(x, y, t) ≤ C(n) / √(V_x(√t) V_y(√t))`, `C(n) = 2^(n/2) e^(1/4)`, where `V_x(r) = ballVolume μ x r`.

Proof: the Harnack inequality for `u = H(·, y, ·)` from `(t, x)` to `(2t, z)`, `z ∈ B_x(√t)`, gives
`H(x, y, t) ≤ C H(z, y, 2t)`; integrate over `B_x(√t)` and use `∫ H(z, y, 2t) dz ≤ 1` (`symm`,
`mass_le`); then use symmetry in `(x, y)` and the geometric mean.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- The constant `2^(n/2) e^(1/4)` of the on-diagonal upper bound. -/
def lyDiagUpperConst (n : ℕ) : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (1 / 4)

theorem lyDiagUpperConst_pos (n : ℕ) : 0 < lyDiagUpperConst n := by
  unfold lyDiagUpperConst; positivity

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ}

omit [BorelSpace M] in
/-- Harnack for the heat kernel in the first variable, from `(t, x)` to `(2t, z)`, `d(x, z) ≤ √t`. -/
theorem IsHeatKernel.harnack_double (hRic : RicciGE n M 0) (hH : IsHeatKernel n μ H) (y : M)
    {t : ℝ} (ht : 0 < t) {x z : M} (hxz : (edist x z).toReal ≤ √t) :
    H x y t ≤ lyDiagUpperConst n * H z y (2 * t) := by
  have h := li_yau_harnack hRic (u := fun s w ↦ H w y s) (hH.smooth_slice y)
    (fun s w hs ↦ hH.pos w y s hs) (fun s w hs ↦ hH.heat w y s hs) ht
    (show t < 2 * t by linarith) x z
  have h2 : (2 * t) / t = 2 := by field_simp
  have h3 : 2 * t - t = t := by ring
  rw [h2, h3] at h
  have hex : Real.exp ((edist x z).toReal ^ 2 / (4 * t)) ≤ Real.exp (1 / 4) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    have : (edist x z).toReal ^ 2 ≤ t := by
      calc (edist x z).toReal ^ 2 ≤ (√t) ^ 2 :=
            pow_le_pow_left₀ ENNReal.toReal_nonneg hxz 2
        _ = t := Real.sq_sqrt ht.le
    nlinarith
  have hp := hH.pos z y (2 * t) (by linarith)
  have hq : 0 < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  calc H x y t ≤ H z y (2 * t) * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp ((edist x z).toReal ^ 2 / (4 * t)) := h
    _ ≤ H z y (2 * t) * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (1 / 4) :=
        mul_le_mul_of_nonneg_left hex (by positivity)
    _ = lyDiagUpperConst n * H z y (2 * t) := by unfold lyDiagUpperConst; ring

/-- `H(x, y, t) V_x(√t) ≤ C(n)`. -/
theorem IsHeatKernel.mul_ballVolume_le (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ)
    (hH : IsHeatKernel n μ H) (x y : M) {t : ℝ} (ht : 0 < t) :
    H x y t * ballVolume μ x (√t) ≤ lyDiagUpperConst n := by
  set B := eball x (ENNReal.ofReal (√t)) with hB
  have hBm : MeasurableSet B := isOpen_eball.measurableSet
  have hBfin : μ B ≠ ⊤ := measure_eball_lt_top_of_connected hμ x (√t)
  have hmem : ∀ z ∈ B, (edist x z).toReal ≤ √t := by
    intro z hz
    have h1 : edist x z < ENNReal.ofReal (√t) := by
      have := mem_eball'.mp hz
      simpa [edist_comm] using this
    exact (ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) h1.le)
  have hint : IntegrableOn (fun z ↦ H z y (2 * t)) B μ :=
    (hH.integrable y (2 * t) (by linarith)).integrableOn
  have hc : IntegrableOn (fun _ : M ↦ H x y t) B μ := integrableOn_const hBfin
  have h1 : ∫ z in B, H x y t ∂μ ≤ ∫ z in B, lyDiagUpperConst n * H z y (2 * t) ∂μ :=
    setIntegral_mono_on hc (hint.const_mul _) hBm (fun z hz ↦ hH.harnack_double hRic y ht (hmem z hz))
  have h2 : ∫ z in B, H z y (2 * t) ∂μ ≤ 1 := by
    have := hH.setIntegral_le_one B y (t := 2 * t) (by linarith)
    refine le_trans (le_of_eq (setIntegral_congr_fun hBm fun z _ ↦ ?_)) this
    exact hH.symm z y (2 * t) (by linarith)
  rw [setIntegral_const, smul_eq_mul, integral_const_mul] at h1
  have hV : ballVolume μ x (√t) = (μ B).toReal := rfl
  rw [hV]
  have : (μ B).toReal * H x y t ≤ lyDiagUpperConst n := by
    simpa [Measure.real, mul_comm] using h1.trans
      (mul_le_of_le_one_right (lyDiagUpperConst_pos n).le h2)
  linarith

/-- **Theorem 11.6 (3), on-diagonal upper bound**: `H(x, y, t) ≤ C(n) / √(V_x(√t) V_y(√t))`. -/
theorem li_yau_diag_upper (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ)
    (hH : IsHeatKernel n μ H) (x y : M) {t : ℝ} (ht : 0 < t) :
    H x y t ≤ lyDiagUpperConst n / √(ballVolume μ x (√t) * ballVolume μ y (√t)) := by
  have hVpos : ∀ z : M, 0 < ballVolume μ z (√t) := fun z ↦
    ENNReal.toReal_pos (measure_eball_pos hμ z (Real.sqrt_pos.mpr ht)).ne'
      (measure_eball_lt_top_of_connected hμ z (√t))
  have h1 := hH.mul_ballVolume_le hRic hμ x y ht
  have h2 : H y x t * ballVolume μ y (√t) ≤ lyDiagUpperConst n :=
    hH.mul_ballVolume_le hRic hμ y x ht
  rw [← hH.symm x y t ht] at h2
  have hVV := mul_pos (hVpos x) (hVpos y)
  have hpos := hH.pos x y t ht
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hVV)]
  have e : H x y t * √(ballVolume μ x (√t) * ballVolume μ y (√t)) =
      √((H x y t * ballVolume μ x (√t)) * (H x y t * ballVolume μ y (√t))) := by
    rw [show (H x y t * ballVolume μ x (√t)) * (H x y t * ballVolume μ y (√t)) =
      H x y t ^ 2 * (ballVolume μ x (√t) * ballVolume μ y (√t)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  rw [e]
  calc _ ≤ √(lyDiagUpperConst n * lyDiagUpperConst n) :=
        Real.sqrt_le_sqrt (mul_le_mul h1 h2 (by have := hVpos y; positivity) (lyDiagUpperConst_pos n).le)
    _ = lyDiagUpperConst n := Real.sqrt_mul_self (lyDiagUpperConst_pos n).le

end RicciGeometry
