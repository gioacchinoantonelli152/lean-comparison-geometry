module

public import RicciGeometry.BV.RelativeIsoperimetricApprox

/-!
# The relative isoperimetric inequality (Theorem 15.1, Remark 15.2)

Lecture notes, Theorem 15.1 (p. 86): for `(Mⁿ, g)`, `n ≥ 2`, complete, `Ric ≥ (n-1)k`, `k ≤ 0`, and
`E` of finite perimeter in `B_R(p)`,
`min{|E ∩ B_R(p)|, |B_R(p) ∖ E|}^{(n-1)/n} ≤ C(n, kR²) R |B_R(p)|^{-1/n} P(E; B_R(p))`.
Remark 15.2 (second paragraph): for `0 < R ≤ D`, `|B_R(p)| ≥ v`,
`P(E; B_R(p)) ≥ C(n, k, D, v) min{…}^{(n-1)/n}`.

Readings: "`E` has finite perimeter in `B_R(p)`" is
`MeasurableSet E` (Definition 6.9) together with `perimeterIn n μ E B < ⊤`; `M` is connected
(author's convention); the volumes are `μ.real`, exact since `0 < |B_R(p)| < ∞`.

Proof (p. 86): `oscillation_indicator_le` (the Sobolev–Poincaré inequality for the truncated
Definition 6.8 approximants and the limit `j → ∞`), the `θ`-inequality (`theta_inequality`), and
`T ↓ P(E; B)`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

section Computation

variable {M : Type u} [MeasurableSpace M] {μ : Measure M}

/-- `∫_B |χ_E - θ|^q = |B| (θ(1-θ)^q + (1-θ)θ^q)` for `θ = |E ∩ B|/|B|`. -/
theorem integral_abs_indicator_sub_rpow {E B : Set M} (hE : MeasurableSet E)
    (hBfin : μ B ≠ ⊤) {θ q : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : μ.real (E ∩ B) = μ.real B * θ) :
    ∫ x in B, |E.indicator (1 : M → ℝ) x - θ| ^ q ∂μ =
      μ.real B * (θ * (1 - θ) ^ q + (1 - θ) * θ ^ q) := by
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hBfin.lt_top⟩
  have hpt : ∀ x, |E.indicator (1 : M → ℝ) x - θ| ^ q =
      θ ^ q + ((1 - θ) ^ q - θ ^ q) * E.indicator (1 : M → ℝ) x := fun x ↦ by
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem h, Pi.one_apply, abs_of_nonneg (by linarith)]; ring
    · rw [Set.indicator_of_notMem h, zero_sub, abs_neg, abs_of_nonneg hθ0]; ring
  have hi : Integrable (E.indicator (1 : M → ℝ)) (μ.restrict B) :=
    (integrable_const (1 : ℝ)).indicator hE
  simp_rw [hpt]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul,
    integral_indicator_one (μ := μ.restrict B) hE, measureReal_restrict_apply hE, hθ,
    smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ]
  simp only [Measure.real_def] at *
  ring

end Computation

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- The pure-real core: from `|B| S ≤ |B| Y^q` and the `θ`-inequality, `½ min{θ, 1-θ}^{1/q} ≤ Y`. -/
theorem half_min_le_of_integral_le {V θ q Y : ℝ} (hV0 : 0 < V) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hq : 1 ≤ q) (hY : 0 ≤ Y)
    (h : V * (θ * (1 - θ) ^ q + (1 - θ) * θ ^ q) ≤ V * Y ^ q) :
    (1 / 2) * (min θ (1 - θ)) ^ (1 / q) ≤ Y := by
  have hq0 : 0 < q := by linarith
  have hS := le_of_mul_le_mul_left h hV0
  have hS0 : 0 ≤ θ * (1 - θ) ^ q + (1 - θ) * θ ^ q :=
    add_nonneg (mul_nonneg hθ0 (Real.rpow_nonneg (by linarith) _))
      (mul_nonneg (by linarith) (Real.rpow_nonneg hθ0 _))
  have h2 := Real.rpow_le_rpow hS0 hS (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [one_div, Real.rpow_rpow_inv hY hq0.ne'] at h2
  have := theta_inequality hθ0 hθ1 hq
  rw [← one_div] at h2
  linarith

/-- `X ≤ A T` for all `T > P` (with `A ≥ 0`) gives `X ≤ A P`. -/
theorem le_mul_of_forall_gt {X A P : ℝ} (hA : 0 ≤ A) (h : ∀ T, P < T → X ≤ A * T) :
    X ≤ A * P := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hA1 : 0 < A + 1 := by linarith
  have hpos : 0 < δ / (A + 1) := by positivity
  have := h (P + δ / (A + 1)) (by linarith)
  have e : A * (δ / (A + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ hA1]; nlinarith
  nlinarith

/-- The `θ`-form of Theorem 15.1: `½ min{θ, 1-θ}^{(n-1)/n} ≤ C R P(E; B) / |B|`, with
`θ = |E ∩ B| / |B|`. -/
theorem half_min_le_relative [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {E : Set M}
    (hE : MeasurableSet E) (hP : perimeterIn n μ E (eball p (ENNReal.ofReal R)) < ⊤) {θ : ℝ}
    (hθ : θ = μ.real (E ∩ eball p (ENNReal.ofReal R)) / μ.real (eball p (ENNReal.ofReal R))) :
    (1 / 2) * (min θ (1 - θ)) ^ (((n : ℝ) - 1) / n) ≤
      sobPoincConst n (k * R ^ 2) * R / μ.real (eball p (ENNReal.ofReal R)) *
        (perimeterIn n μ E (eball p (ENNReal.ofReal R))).toReal := by
  have hq : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := one_le_hedbergExp hn
  have hBfin : μ (eball p (ENNReal.ofReal R)) ≠ ⊤ := measure_eball_lt_top_of_connected hμ p R
  have hV0 : 0 < μ.real (eball p (ENNReal.ofReal R)) :=
    ENNReal.toReal_pos (measure_eball_pos hμ p hR).ne' hBfin
  have hC0 : 0 < sobPoincConst n (k * R ^ 2) := sobPoincConst_pos n _
  have hEB : μ.real (E ∩ eball p (ENNReal.ofReal R)) ≤ μ.real (eball p (ENNReal.ofReal R)) :=
    measureReal_mono inter_subset_right hBfin
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact (div_le_one hV0).2 hEB
  have hθV : μ.real (E ∩ eball p (ENNReal.ofReal R)) =
      μ.real (eball p (ENNReal.ofReal R)) * θ := by rw [hθ]; field_simp
  rw [← one_div_hedbergExp n]
  refine le_mul_of_forall_gt (by positivity) fun T hT ↦ ?_
  have hPT : perimeterIn n μ E (eball p (ENNReal.ofReal R)) < ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_toReal hP.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hT)).2 hT
  have hT0 : 0 < T := lt_of_le_of_lt ENNReal.toReal_nonneg hT
  have h1 := oscillation_indicator_le hn hk hRic hμ p hR hE hPT
  rw [← hθ, integral_abs_indicator_sub_rpow hE hBfin hθ0 hθ1 hθV] at h1
  have h2 := half_min_le_of_integral_le hV0 hθ0 hθ1 hq (by positivity) h1
  rw [mul_div_right_comm] at h2
  exact h2

/-- **Theorem 15.1** (p. 86, relative isoperimetric inequality). Let `(Mⁿ, g)`, `n ≥ 2`, be complete
(and connected, by the author's convention) with `Ric ≥ (n-1)k`, `k ≤ 0`, and let `E` be measurable with finite
perimeter in `B_R(p)`. Then
`min{|E ∩ B_R(p)|, |B_R(p) ∖ E|}^{(n-1)/n} ≤ C(n, kR²) R |B_R(p)|^{-1/n} P(E; B_R(p))`,
with `C(n, a) = relIsoConst n a = 2 · sobPoincConst n a`. -/
theorem relative_isoperimetric [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {R : ℝ} (hR : 0 < R) {E : Set M}
    (hE : MeasurableSet E) (hP : perimeterIn n μ E (eball p (ENNReal.ofReal R)) < ⊤) :
    min (μ.real (E ∩ eball p (ENNReal.ofReal R))) (μ.real (eball p (ENNReal.ofReal R) \ E))
        ^ (((n : ℝ) - 1) / n) ≤
      relIsoConst n (k * R ^ 2) * R *
        (perimeterIn n μ E (eball p (ENNReal.ofReal R))).toReal /
          μ.real (eball p (ENNReal.ofReal R)) ^ ((1 : ℝ) / n) := by
  have hBfin : μ (eball p (ENNReal.ofReal R)) ≠ ⊤ := measure_eball_lt_top_of_connected hμ p R
  have hV0 : 0 < μ.real (eball p (ENNReal.ofReal R)) :=
    ENNReal.toReal_pos (measure_eball_pos hμ p hR).ne' hBfin
  set V := μ.real (eball p (ENNReal.ofReal R)) with hV
  set θ := μ.real (E ∩ eball p (ENNReal.ofReal R)) / V with hθ
  have hEB : μ.real (E ∩ eball p (ENNReal.ofReal R)) ≤ V :=
    measureReal_mono inter_subset_right hBfin
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact (div_le_one hV0).2 hEB
  have ha : μ.real (E ∩ eball p (ENNReal.ofReal R)) = V * θ := by rw [hθ]; field_simp
  have hb : μ.real (eball p (ENNReal.ofReal R) \ E) = V * (1 - θ) := by
    have := measureReal_sdiff_add_inter (μ := μ) (s := eball p (ENNReal.ofReal R)) hE hBfin
    rw [inter_comm] at this
    rw [mul_sub, mul_one, ← ha]; linarith
  have hmin : min (μ.real (E ∩ eball p (ENNReal.ofReal R))) (μ.real (eball p (ENNReal.ofReal R) \ E)) =
      V * min θ (1 - θ) := by
    rw [ha, hb, mul_min_of_nonneg _ _ hV0.le]
  have hH := half_min_le_relative hn hk hRic hμ p hR hE hP hθ
  have hC0 : 0 < sobPoincConst n (k * R ^ 2) := sobPoincConst_pos n _
  set Pr := (perimeterIn n μ E (eball p (ENNReal.ofReal R))).toReal with hPr
  have hn0 : (0 : ℝ) < n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  set r : ℝ := ((n : ℝ) - 1) / n with hr
  have hVr : 0 < V ^ r := Real.rpow_pos_of_pos hV0 _
  have hVn : 0 < V ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hV0 _
  have hsum : r + 1 / (n : ℝ) = 1 := by rw [hr]; field_simp; ring
  have e : V ^ r * V ^ ((1 : ℝ) / n) = V := by
    rw [← Real.rpow_add hV0, hsum, Real.rpow_one]
  have hm0 : 0 ≤ min θ (1 - θ) := le_min hθ0 (by linarith)
  rw [hmin, Real.mul_rpow hV0.le hm0, relIsoConst]
  rw [le_div_iff₀ hVn]
  have hPr0 : 0 ≤ Pr := ENNReal.toReal_nonneg
  have h3 : min θ (1 - θ) ^ r ≤ 2 * (sobPoincConst n (k * R ^ 2) * R / V * Pr) := by linarith
  calc V ^ r * min θ (1 - θ) ^ r * V ^ ((1 : ℝ) / n)
      = V * min θ (1 - θ) ^ r := by rw [mul_right_comm, e]
    _ ≤ V * (2 * (sobPoincConst n (k * R ^ 2) * R / V * Pr)) :=
        mul_le_mul_of_nonneg_left h3 hV0.le
    _ = 2 * sobPoincConst n (k * R ^ 2) * R * Pr := by field_simp

/-- **Remark 15.2** (second paragraph, p. 86). If `0 < R ≤ D` and `|B_R(p)| ≥ v > 0`, then
`P(E; B_R(p)) ≥ C(n, k, D, v) min{|E ∩ B_R(p)|, |B_R(p) ∖ E|}^{(n-1)/n}` with
`C(n, k, D, v) = relIsoLowerConst n k D v = v^{1/n} / (C(n, kD²) D)`. -/
theorem relative_isoperimetric_lower [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {D v : ℝ} (p : M) {R : ℝ} (hR : 0 < R) (hRD : R ≤ D)
    (hv : 0 < v) (hvol : ENNReal.ofReal v ≤ μ (eball p (ENNReal.ofReal R))) {E : Set M}
    (hE : MeasurableSet E) (hP : perimeterIn n μ E (eball p (ENNReal.ofReal R)) < ⊤) :
    relIsoLowerConst n k D v *
        min (μ.real (E ∩ eball p (ENNReal.ofReal R))) (μ.real (eball p (ENNReal.ofReal R) \ E))
          ^ (((n : ℝ) - 1) / n) ≤
      (perimeterIn n μ E (eball p (ENNReal.ofReal R))).toReal := by
  have h1 := relative_isoperimetric hn hk hRic hμ p hR hE hP
  have hBfin : μ (eball p (ENNReal.ofReal R)) ≠ ⊤ := measure_eball_lt_top_of_connected hμ p R
  have hvV : v ≤ μ.real (eball p (ENNReal.ofReal R)) :=
    (ENNReal.ofReal_le_iff_le_toReal hBfin).1 hvol
  set V := μ.real (eball p (ENNReal.ofReal R)) with hV
  set Pr := (perimeterIn n μ E (eball p (ENNReal.ofReal R))).toReal with hPr
  have hPr0 : 0 ≤ Pr := ENNReal.toReal_nonneg
  set m := min (μ.real (E ∩ eball p (ENNReal.ofReal R))) (μ.real (eball p (ENNReal.ofReal R) \ E))
    ^ (((n : ℝ) - 1) / n) with hm
  have hD : 0 < D := hR.trans_le hRD
  have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hw : 0 < v ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hv _
  have hwV : v ^ ((1 : ℝ) / n) ≤ V ^ ((1 : ℝ) / n) := Real.rpow_le_rpow hv.le hvV hn0
  have hc : relIsoConst n (k * D ^ 2) ≥ relIsoConst n (k * R ^ 2) := by
    refine relIsoConst_antitoneOn hn ?_ ?_ ?_
    · exact mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)
    · exact mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)
    · exact mul_le_mul_of_nonpos_left (by nlinarith) hk
  have hc0 := relIsoConst_pos n (k * R ^ 2)
  have hc1 := relIsoConst_pos n (k * D ^ 2)
  have hV0 : 0 < V ^ ((1 : ℝ) / n) := lt_of_lt_of_le hw hwV
  have h2 : m ≤ relIsoConst n (k * D ^ 2) * D * Pr / v ^ ((1 : ℝ) / n) := by
    refine h1.trans ?_
    rw [div_le_div_iff₀ hV0 hw]
    have : relIsoConst n (k * R ^ 2) * R ≤ relIsoConst n (k * D ^ 2) * D :=
      mul_le_mul hc hRD hR.le hc1.le
    have h4 := mul_le_mul this hwV hw.le (by positivity)
    nlinarith [mul_nonneg hPr0 (sub_nonneg.2 h4), h4]
  unfold relIsoLowerConst
  calc v ^ ((1 : ℝ) / n) / (relIsoConst n (k * D ^ 2) * D) * m
      ≤ v ^ ((1 : ℝ) / n) / (relIsoConst n (k * D ^ 2) * D) *
          (relIsoConst n (k * D ^ 2) * D * Pr / v ^ ((1 : ℝ) / n)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Pr := by field_simp

end RicciGeometry
