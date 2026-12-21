module

public import RicciGeometry.Heat.GaussianTail

/-!
# Theorem 11.6 (3): on-diagonal lower bound and the Gaussian bounds

For `M` complete and connected with `Ric ≥ 0` (`n ≥ 1`), `μ` the Riemannian volume and `H` with
`IsHeatKernel n μ H` and `∫ H(x, y, t) dμ(x) = 1`; `V_x(r) = ballVolume μ x r`:

* `IsHeatKernel.diag_lower`: `H(y, y, t) ≥ (4 R^n)⁻¹ / V_y(√t)`, `R = lyTailRadius n`
  (the tail estimate, the semigroup identity `∫ H(y, z, s)² dz = H(y, y, 2 s)`, Cauchy–Schwarz on `B_y(R√s)`
  in the form `f² ≥ 2 c f - c²`, and Bishop–Gromov);
* `IsHeatKernel.harnack_lower`: Harnack from `(y, δ t)` to `(x, t)`;
* `li_yau_gaussian`: both Gaussian bounds with `lyGaussConst n ε = max (lyGaussUpperConst n ε) (lyGaussLowerConst n ε)`
  (the Gaussian lower bound uses `δ = ε/8`, the Harnack inequality, the diagonal bound, Bishop–Gromov for
  `V_y ≤ (1 + d/√t)^n V_x`, and the elementary inequality `lower_gap_alg` absorbing the polynomial factor);
* `li_yau_diag`: `x = y` (`lyDiagConst n = max (lyDiagUpperConst n) (4 R^n)`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace Nat

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- The constant of the Gaussian lower bound: `4 Rⁿ (√(8/ε))ⁿ n! e^(1 + 8/ε)`, `R = lyTailRadius n`. -/
def lyGaussLowerConst (n : ℕ) (ε : ℝ) : ℝ :=
  4 * lyTailRadius n ^ n * √(8 / ε) ^ n * (n ! * Real.exp (1 + 8 / ε))

/-- The constant `C(n, ε)` of Theorem 11.6 (3): the maximum of the upper and lower constants. -/
def lyGaussConst (n : ℕ) (ε : ℝ) : ℝ := max (lyGaussUpperConst n ε) (lyGaussLowerConst n ε)

/-- The constant of the two-sided diagonal bound. -/
def lyDiagConst (n : ℕ) : ℝ := max (lyDiagUpperConst n) (4 * lyTailRadius n ^ n)

theorem lyGaussLowerConst_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < lyGaussLowerConst n ε := by
  have h3 := three_le_lyTailRadius n
  have : 0 < √(8 / ε) := Real.sqrt_pos.2 (by positivity)
  have : 0 < lyTailRadius n := by linarith
  unfold lyGaussLowerConst; positivity

theorem lyGaussConst_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < lyGaussConst n ε :=
  lt_of_lt_of_le (lyGaussUpperConst_pos n hε) (le_max_left _ _)

theorem one_lt_lyGaussConst (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 1 < lyGaussConst n ε :=
  lt_of_lt_of_le (one_lt_lyGaussUpperConst n hε0 hε1) (le_max_left _ _)

theorem lyDiagConst_pos (n : ℕ) : 0 < lyDiagConst n :=
  lt_of_lt_of_le (lyDiagUpperConst_pos n) (le_max_left _ _)

/-- The elementary inequality absorbing the polynomial factor into the gap `ε/2` of the exponents:
`(1 + r)ⁿ exp (r²/(4 - ε/2) - r²/(4 - ε)) ≤ n! exp (1 + 8/ε)`. -/
theorem lower_gap_alg (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ n * Real.exp (r ^ 2 / (4 - ε / 2) - r ^ 2 / (4 - ε)) ≤ n ! * Real.exp (1 + 8 / ε) := by
  have ha : 0 < 4 - ε := by linarith
  have hb : 0 < 4 - ε / 2 := by linarith
  have hg : ε / 32 ≤ 1 / (4 - ε) - 1 / (4 - ε / 2) := by
    rw [div_sub_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
    have hp : (4 - ε) * (4 - ε / 2) ≤ 16 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hp hε0.le]
  have hpoly : (1 + r) ^ n ≤ n ! * Real.exp (1 + r) := by
    have h := Real.pow_div_factorial_le_exp (1 + r) (by linarith) n
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hlin : r ≤ ε / 32 * r ^ 2 + 8 / ε := by
    have hg0 : 0 < ε / 32 := by positivity
    have e : ε / 32 * r ^ 2 + 8 / ε - r = (ε / 16 * r - 1) ^ 2 / (4 * (ε / 32)) := by
      field_simp; ring
    have : 0 ≤ (ε / 16 * r - 1) ^ 2 / (4 * (ε / 32)) := by positivity
    linarith
  have hexp : r ^ 2 / (4 - ε / 2) - r ^ 2 / (4 - ε) ≤ -(ε / 32 * r ^ 2) := by
    have : r ^ 2 / (4 - ε / 2) - r ^ 2 / (4 - ε) = -(r ^ 2 * (1 / (4 - ε) - 1 / (4 - ε / 2))) := by ring
    rw [this]
    have h := mul_le_mul_of_nonneg_left hg (sq_nonneg r)
    linarith
  calc (1 + r) ^ n * Real.exp (r ^ 2 / (4 - ε / 2) - r ^ 2 / (4 - ε))
      ≤ (n ! * Real.exp (1 + r)) * Real.exp (-(ε / 32 * r ^ 2)) := by
        gcongr
    _ = n ! * Real.exp (1 + r - ε / 32 * r ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ n ! * Real.exp (1 + 8 / ε) := by
        gcongr; linarith

section Lower

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} {H : M → M → ℝ → ℝ}

theorem ballVolume_pos' (hμ : IsRiemannianVolume n M μ) (y : M) {r : ℝ} (hr : 0 < r) :
    0 < ballVolume μ y r :=
  ENNReal.toReal_pos (measure_eball_pos hμ y hr).ne' (measure_eball_lt_top_of_connected hμ y r)

theorem ballVolume_mono' (hμ : IsRiemannianVolume n M μ) (y : M) {a b : ℝ} (h : a ≤ b) :
    ballVolume μ y a ≤ ballVolume μ y b := by
  refine ENNReal.toReal_mono (measure_eball_lt_top_of_connected hμ y b) (measure_mono ?_)
  intro z hz
  exact lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal h)

theorem div_le_sqrt_mul' {a b q : ℝ} (_ha : 0 < a) (hb : 0 < b) (hq : 1 ≤ q) (h : b ≤ q * a) :
    b / q ≤ √(a * b) := by
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hb.le, mul_pos (by assumption : 0 < a) hb]

/-- The dyadic mass estimate and Cauchy–Schwarz: `H(y, y, t) ≥ (4 Rⁿ)⁻¹ / V_y(√t)`, `R = lyTailRadius n`. -/
theorem IsHeatKernel.diag_lower (hn : 1 ≤ n) (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ)
    (hH : IsHeatKernel n μ H) (hmass : ∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1) (y : M) {t : ℝ}
    (ht : 0 < t) :
    (4 * lyTailRadius n ^ n)⁻¹ / ballVolume μ y (√t) ≤ H y y t := by
  set R := lyTailRadius n with hRdef
  have hR3 : 3 ≤ R := three_le_lyTailRadius n
  have hR0 : 0 < R := by linarith
  set s := t / 2 with hsdef
  have hs : 0 < s := by positivity
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have ht' : 0 < √t := Real.sqrt_pos.2 ht
  have hhalf := hH.half_le_setIntegral_ball hn hRic hμ hmass y hs
  set B := eball y (ENNReal.ofReal (R * √s)) with hB
  have hBm : MeasurableSet B := isOpen_eball.measurableSet
  have hBfin : μ B ≠ ⊤ := measure_eball_lt_top_of_connected hμ y _
  have hW : 0 < ballVolume μ y (R * √s) := ballVolume_pos' hμ y (by positivity)
  set W := ballVolume μ y (R * √s) with hWdef
  have hWr : μ.real B = W := rfl
  have hfe : (fun z ↦ H y z s) = fun z ↦ H z y s := funext fun z ↦ hH.symm y z s hs
  have hf1 : IntegrableOn (fun z ↦ H y z s) B μ := by
    rw [hfe]; exact (hH.integrable y s hs).integrableOn
  have hsq := hH.integral_sq_eq y hs
  have h2s : 2 * s = t := by rw [hsdef]; ring
  rw [h2s] at hsq
  have hint2 : Integrable (fun z ↦ (H y z s) ^ 2) μ := by
    by_contra hni
    have := integral_undef hni
    rw [hsq] at this
    exact (hH.pos y y t ht).ne' this
  set c : ℝ := 1 / (2 * W) with hc
  have hc0 : 0 < c := by positivity
  have hmono : ∫ z in B, (2 * c * H y z s - c ^ 2) ∂μ ≤ ∫ z in B, (H y z s) ^ 2 ∂μ :=
    setIntegral_mono_on ((hf1.const_mul (2 * c)).sub (integrableOn_const hBfin))
      hint2.integrableOn hBm (fun z _ ↦ by nlinarith [sq_nonneg (H y z s - c)])
  rw [integral_sub (hf1.const_mul (2 * c)) (integrableOn_const hBfin), integral_const_mul,
    setIntegral_const, smul_eq_mul, hWr] at hmono
  have hle2 : ∫ z in B, (H y z s) ^ 2 ∂μ ≤ H y y t := by
    rw [← hsq]
    exact setIntegral_le_integral hint2 (Filter.Eventually.of_forall fun z ↦ sq_nonneg _)
  have hint1 : ∫ z in B, H y z s ∂μ = ∫ z in B, H z y s ∂μ := by rw [hfe]
  rw [hint1] at hmono
  have hcW : c * W = 1 / 2 := by rw [hc]; field_simp
  have hq : 1 / (4 * W) ≤ H y y t := by
    have h1 : 2 * c * (1 / 2) ≤ 2 * c * ∫ z in B, H z y s ∂μ :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    have h2 : c ^ 2 * W = c / 2 := by rw [sq, mul_assoc, hcW]; ring
    have h3 : c = 1 / (2 * W) := hc
    have : c / 2 = 1 / (4 * W) := by rw [h3]; field_simp; ring
    nlinarith
  -- volume comparison
  have hsle : √s ≤ √t := Real.sqrt_le_sqrt (by rw [hsdef]; linarith)
  have hW1 : W ≤ ballVolume μ y (R * √t) := ballVolume_mono' hμ y (by gcongr)
  have hbg := ballVolume_le_pow_mul hn hRic hμ (x := y) (y := y) (s := R * √t) (d := 0)
    (r := √t) (by positivity) le_rfl (by simp) ht'
    (by have : √t ≤ R * √t := by nlinarith
        linarith)
  have e : (R * √t + 0) / √t = R := by field_simp; ring
  rw [e] at hbg
  have hV := ballVolume_pos' hμ y ht'
  have hWV : W ≤ R ^ n * ballVolume μ y (√t) := hW1.trans hbg
  have hRn : 0 < R ^ n := by positivity
  calc (4 * R ^ n)⁻¹ / ballVolume μ y (√t) = 1 / (4 * (R ^ n * ballVolume μ y (√t))) := by
        field_simp
    _ ≤ 1 / (4 * W) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
    _ ≤ H y y t := hq

omit [BorelSpace M] in
/-- Harnack from `(y, δ t)` to `(x, t)`: `H(y, y, δ t) ≤ H(x, y, t) (√(1/δ))ⁿ exp (d²/(4 (t - δ t)))`. -/
theorem IsHeatKernel.harnack_lower (hRic : RicciGE n M 0) (hH : IsHeatKernel n μ H) (x y : M)
    {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht : 0 < t) :
    H y y (δ * t) ≤ H x y t * √(1 / δ) ^ n *
      Real.exp ((edist x y).toReal ^ 2 / (4 * (t - δ * t))) := by
  have hs : 0 < δ * t := by positivity
  have hst : δ * t < t := by nlinarith
  have h := li_yau_harnack hRic (u := fun τ w ↦ H w y τ) (hH.smooth_slice y)
    (fun τ w hτ ↦ hH.pos w y τ hτ) (fun τ w hτ ↦ hH.heat w y τ hτ) hs hst y x
  have e1 : t / (δ * t) = 1 / δ := by field_simp
  have e2 : (1 / δ) ^ ((n : ℝ) / 2) = √(1 / δ) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [e1, e2, edist_comm] at h
  exact h

/-- The Gaussian lower bound with the constant `lyGaussLowerConst n ε`. -/
theorem IsHeatKernel.gaussian_lower (hn : 1 ≤ n) (hRic : RicciGE n M 0)
    (hμ : IsRiemannianVolume n M μ) (hH : IsHeatKernel n μ H)
    (hmass : ∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x y : M)
    {t : ℝ} (ht : 0 < t) :
    (lyGaussLowerConst n ε)⁻¹ / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
      Real.exp (-(edist x y).toReal ^ 2 / ((4 - ε) * t)) ≤ H x y t := by
  set δ : ℝ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [hδ]; linarith
  set R := lyTailRadius n with hRdef
  have hR3 : 3 ≤ R := three_le_lyTailRadius n
  have hR0 : 0 < R := by linarith
  have ht' : 0 < √t := Real.sqrt_pos.2 ht
  set d := (edist x y).toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  set r := d / √t with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = d ^ 2 / t := by rw [hr, div_pow, Real.sq_sqrt ht.le]
  set Vx := ballVolume μ x (√t) with hVx
  set Vy := ballVolume μ y (√t) with hVy
  have hVx0 : 0 < Vx := ballVolume_pos' hμ x ht'
  have hVy0 : 0 < Vy := ballVolume_pos' hμ y ht'
  have hS0 : 0 < √(Vx * Vy) := Real.sqrt_pos.2 (mul_pos hVx0 hVy0)
  set S := √(Vx * Vy) with hS
  -- Harnack and the diagonal bound
  have hharn := hH.harnack_lower hRic x y hδ0 hδ1 ht
  have hdiag := hH.diag_lower hn hRic hμ hmass y (t := δ * t) (by positivity)
  have hδt : √(δ * t) ≤ √t := Real.sqrt_le_sqrt (by nlinarith)
  have hpos2 : 0 < ballVolume μ y (√(δ * t)) := ballVolume_pos' hμ y (Real.sqrt_pos.2 (by positivity))
  have hdiag2 : (4 * R ^ n)⁻¹ / Vy ≤ H y y (δ * t) :=
    le_trans (div_le_div_of_nonneg_left (by positivity) hpos2 (ballVolume_mono' hμ y hδt)) hdiag
  -- Bishop-Gromov: V_y ≤ (1 + r)^n V_x
  have hedist : edist y x ≤ ENNReal.ofReal d := by
    rw [edist_comm, hd, ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace x y)]
  have hbg := ballVolume_le_pow_mul hn hRic hμ (x := y) (y := x) (s := √t) (d := d) (r := √t)
    ht'.le hd0 hedist ht' (by linarith)
  have e : (√t + d) / √t = 1 + r := by rw [hr]; field_simp
  rw [e] at hbg
  set q : ℝ := (1 + r) ^ n with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by linarith)
  have hq0 : 0 < q := by linarith
  have hVyS : Vy ≤ q * S := by
    have := div_le_sqrt_mul' hVx0 hVy0 hq1 hbg
    rw [div_le_iff₀ hq0] at this
    linarith
  -- exponents
  set E := Real.exp (d ^ 2 / (4 * (t - δ * t))) with hE
  set D := d ^ 2 / ((4 - ε) * t) with hD
  have hE0 := Real.exp_pos (d ^ 2 / (4 * (t - δ * t)))
  have hexp_eq1 : d ^ 2 / (4 * (t - δ * t)) = r ^ 2 / (4 - ε / 2) := by
    rw [hr2, hδ]; field_simp; ring
  have hexp_eq2 : D = r ^ 2 / (4 - ε) := by
    rw [hD, hr2]; have : 4 - ε ≠ 0 := by linarith
    field_simp
  have hgap := lower_gap_alg n hε0 hε1 hr0
  set a : ℝ := 4 * R ^ n with ha
  have ha0 : 0 < a := by positivity
  set b : ℝ := √(1 / δ) ^ n with hb
  have hb0 : 0 < b := by
    have : 0 < √(1 / δ) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hbC : b = √(8 / ε) ^ n := by
    rw [hb, hδ]; congr 2; rw [one_div_div]
  have hCl : lyGaussLowerConst n ε = a * b * (n ! * Real.exp (1 + 8 / ε)) := by
    unfold lyGaussLowerConst; rw [hbC, ha]
  have key : a * q * b * E * Real.exp (-D) ≤ lyGaussLowerConst n ε := by
    rw [hCl]
    have h1 : E * Real.exp (-D) = Real.exp (r ^ 2 / (4 - ε / 2) - r ^ 2 / (4 - ε)) := by
      rw [hE, ← Real.exp_add, hexp_eq1, hexp_eq2]; ring_nf
    calc a * q * b * E * Real.exp (-D) = a * b * (q * (E * Real.exp (-D))) := by ring
      _ = a * b * ((1 + r) ^ n * Real.exp (r ^ 2 / (4 - ε / 2) - r ^ 2 / (4 - ε))) := by
          rw [h1]
      _ ≤ a * b * (n ! * Real.exp (1 + 8 / ε)) := by gcongr
  -- assemble
  have hH0 := hH.pos x y t ht
  have hmain : 1 ≤ a * q * S * H x y t * b * E := by
    have h1 : (4 * R ^ n)⁻¹ / Vy ≤ H x y t * b * E := hdiag2.trans hharn
    have h2 : a⁻¹ / (q * S) ≤ a⁻¹ / Vy := div_le_div_of_nonneg_left (by positivity) hVy0 hVyS
    have h3 : a⁻¹ / (q * S) ≤ H x y t * b * E := h2.trans h1
    rw [div_le_iff₀ (by positivity)] at h3
    have : 1 ≤ H x y t * b * E * (a * (q * S)) := by
      have := mul_le_mul_of_nonneg_right h3 ha0.le
      calc (1 : ℝ) = a⁻¹ * a := by field_simp
        _ ≤ _ := this
        _ = _ := by ring
    calc (1 : ℝ) ≤ H x y t * b * E * (a * (q * S)) := this
      _ = _ := by ring
  have hCl0 := lyGaussLowerConst_pos n hε0
  have hexpD := Real.exp_pos (-D)
  rw [div_mul_eq_mul_div, inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
  have hfin : Real.exp (-D) ≤ H x y t * (lyGaussLowerConst n ε * S) := by
    calc Real.exp (-D) ≤ Real.exp (-D) * (a * q * S * H x y t * b * E) :=
          le_mul_of_one_le_right hexpD.le hmain
      _ = (a * q * b * E * Real.exp (-D)) * (S * H x y t) := by ring
      _ ≤ lyGaussLowerConst n ε * (S * H x y t) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = _ := by ring
  have hD' : -d ^ 2 / ((4 - ε) * t) = -D := by rw [hD, neg_div]
  rw [hD']
  linarith

/-- **Theorem 11.6 (3), Gaussian bounds**: for `M` complete and connected with `Ric ≥ 0`
(`n ≥ 1`), `μ` the Riemannian volume, `H` with `IsHeatKernel n μ H` and `∫ H(x, y, t) dμ(x) = 1`, and
`0 < ε < 1`: `C⁻¹ V⁻¹ e^(-d²/((4 - ε) t)) ≤ H(x, y, t) ≤ C V⁻¹ e^(-d²/((4 + ε) t))`, `C = lyGaussConst n ε`,
`V = √(V_x(√t) V_y(√t))`. -/
theorem li_yau_gaussian (hn : 1 ≤ n) (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ)
    (hH : IsHeatKernel n μ H) (hmass : ∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (x y : M) {t : ℝ} (ht : 0 < t) :
    (lyGaussConst n ε)⁻¹ / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
        Real.exp (-(edist x y).toReal ^ 2 / ((4 - ε) * t)) ≤ H x y t ∧
      H x y t ≤ lyGaussConst n ε / √(ballVolume μ x (√t) * ballVolume μ y (√t)) *
        Real.exp (-(edist x y).toReal ^ 2 / ((4 + ε) * t)) := by
  have ht' : 0 < √t := Real.sqrt_pos.2 ht
  have hS0 : 0 < √(ballVolume μ x (√t) * ballVolume μ y (√t)) :=
    Real.sqrt_pos.2 (mul_pos (ballVolume_pos' hμ x ht') (ballVolume_pos' hμ y ht'))
  constructor
  · refine le_trans ?_ (hH.gaussian_lower hn hRic hμ hmass hε0 hε1 x y ht)
    have : (lyGaussConst n ε)⁻¹ ≤ (lyGaussLowerConst n ε)⁻¹ :=
      inv_anti₀ (lyGaussLowerConst_pos n hε0) (le_max_right _ _)
    gcongr
  · refine le_trans (li_yau_gaussian_upper hn hRic hμ hH hε0 hε1 x y ht) ?_
    have : lyGaussUpperConst n ε ≤ lyGaussConst n ε := le_max_left _ _
    gcongr

/-- **Theorem 11.6 (3), diagonal**: `C⁻¹ / V_x(√t) ≤ H(x, x, t) ≤ C / V_x(√t)`, `C = lyDiagConst n`. -/
theorem li_yau_diag (hn : 1 ≤ n) (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ)
    (hH : IsHeatKernel n μ H) (hmass : ∀ y t, 0 < t → ∫ x, H x y t ∂μ = 1) (x : M) {t : ℝ}
    (ht : 0 < t) :
    (lyDiagConst n)⁻¹ / ballVolume μ x (√t) ≤ H x x t ∧
      H x x t ≤ lyDiagConst n / ballVolume μ x (√t) := by
  have ht' : 0 < √t := Real.sqrt_pos.2 ht
  have hV := ballVolume_pos' hμ x ht'
  constructor
  · refine le_trans ?_ (hH.diag_lower hn hRic hμ hmass x ht)
    have : (lyDiagConst n)⁻¹ ≤ (4 * lyTailRadius n ^ n)⁻¹ :=
      inv_anti₀ (by have := three_le_lyTailRadius n; positivity) (le_max_right _ _)
    gcongr
  · have h := li_yau_diag_upper hRic hμ hH x x ht
    rw [Real.sqrt_mul_self hV.le] at h
    refine h.trans ?_
    gcongr
    exact le_max_left _ _

end Lower

end RicciGeometry
