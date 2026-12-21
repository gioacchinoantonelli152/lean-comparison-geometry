module

public import RicciGeometry.BV.BishopGromovPerimeter

/-!
# Theorem 8.5 (iv), (v) for perimeters of balls: annulus ratios

Lecture notes, Theorem 8.5 (pp. 45--49).  For `M` complete and connected, `Ric ≥ (n - 1) k`,
`μ` the Riemannian volume, `p ∈ M`, `S = modelArea n k`, `v = volModel n k`:

* `perimeter_div_le_annulus_ratio_le`: for `0 < r₁ < r₂ < T_k`,
  `P(B_{r₂})/S(r₂) ≤ (μ(B_{r₂}) - μ(B_{r₁})) / (v(r₂) - v(r₁)) ≤ P(B_{r₁})/S(r₁)`;
* `perimeter_div_modelArea_le_measure_div_volModel`: `P(B_r)/S(r) ≤ μ(B_r)/v(r)`.

Proof.  `P(B_R)/S(R) ≤ P_pol(t)/S(t)` for `0 < t < R` (upper bound from the polar perimeter and
monotonicity of `P_pol / S`), and `P_pol(t)/S(t) ≤ P(B_r)/S(r)` for `r < t` (calibration);
integrate against `S` over `(r₁, r₂)` using `μ(B_{r₂}) - μ(B_{r₁}) = ∫_{(r₁, r₂]} P_pol` and
`v(r₂) - v(r₁) = ∫_{(r₁, r₂]} S`.  Stated for `1 ≤ n`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology Real

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

section Succ

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
  {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {κ : ℝ}

/-- `P(B_R)/S(R) ≤ P_pol(t)/S(t)` for `0 < t < R < T_κ`. -/
theorem perimeter_eball_div_le_polar_div (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (hL : IsOrthonormalCoord p L) {t R : ℝ} (ht : 0 < t)
    (htR : t < R) (hR : κ ≤ 0 ∨ R < π / √κ) :
    perimeter (m + 1) μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (modelArea (m + 1) κ R) ≤
      polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) := by
  have hSR := modelArea_pos_anyK (Nat.add_one_pos m) (ht.trans htR) hR
  have hSt := modelArea_pos_anyK (Nat.add_one_pos m) ht (hR.imp_right fun h ↦ htR.trans h)
  have hc : polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (polarPerimeter_div_modelArea_le_one hRic hL t)
  have hcore := perimeter_eball_le_of_polar_le hμ hL (continuous_modelArea (m + 1) κ) ht.le htR hc
    fun τ hτ ↦ by
      have hSτ := modelArea_pos_anyK (Nat.add_one_pos m) (ht.trans hτ.1)
        (hR.imp_right fun h ↦ hτ.2.trans h)
      refine (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hSτ).ne' ENNReal.ofReal_ne_top).1 ?_
      exact antitoneOn_polarPerimeter_div_modelArea hRic hL ⟨ht, hR.imp_right fun h ↦ htR.trans h⟩
        ⟨ht.trans hτ.1, hR.imp_right fun h ↦ hτ.2.trans h⟩ hτ.1.le
  exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hSR).ne' ENNReal.ofReal_ne_top).2 hcore

/-- `v(b) - v(a) > 0` for `0 ≤ a < b` with `κ ≤ 0 ∨ b < T_κ`. -/
theorem volModel_sub_pos_anyK {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : κ ≤ 0 ∨ b < π / √κ) : 0 < volModel n κ b - volModel n κ a := by
  rw [← integral_modelArea]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_modelArea n κ).intervalIntegrable _ _)
    (fun x hx ↦ modelArea_pos_anyK hn (ha.trans_lt hx.1) (hb.imp_right fun h ↦ hx.2.trans h)) hab

/-- `P(B_b)/S(b) · (v(b) - v(a)) ≤ ∫_{(a,b]} P_pol = μ(B_b) - μ(B_a)`. -/
theorem perimeter_eball_div_mul_le_lintegral (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : κ ≤ 0 ∨ b < π / √κ) :
    perimeter (m + 1) μ (eball p (ENNReal.ofReal b)) / ENNReal.ofReal (modelArea (m + 1) κ b) *
        ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) ≤
      ∫⁻ t in Ioc a b, polarPerimeter p L t := by
  set c := perimeter (m + 1) μ (eball p (ENNReal.ofReal b)) /
    ENNReal.ofReal (modelArea (m + 1) κ b) with hc
  have hmeas := (continuous_modelArea (m + 1) κ).measurable.ennreal_ofReal
  calc c * ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a)
      = ∫⁻ t in Ioc a b, c * ENNReal.ofReal (modelArea (m + 1) κ t) := by
        rw [lintegral_const_mul _ hmeas,
          lintegral_Ioc_modelArea_anyK (m + 1) ha hab.le (hb.imp_right le_of_lt)]
    _ = ∫⁻ t in Ioo a b, c * ENNReal.ofReal (modelArea (m + 1) κ t) :=
        (setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b))).symm
    _ ≤ ∫⁻ t in Ioo a b, polarPerimeter p L t := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have hSt := modelArea_pos_anyK (Nat.add_one_pos m) (ha.trans_lt ht.1)
          (hb.imp_right fun h ↦ ht.2.trans h)
        exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hSt).ne')
          (Or.inl ENNReal.ofReal_ne_top)).1
          (perimeter_eball_div_le_polar_div hRic hμ hL (ha.trans_lt ht.1) ht.2 hb)
    _ = ∫⁻ t in Ioc a b, polarPerimeter p L t :=
        setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b))

/-- `∫_{(a,b]} P_pol ≤ P(B_a)/S(a) · (v(b) - v(a))` for `0 < a < b`, `κ ≤ 0 ∨ b < T_κ`. -/
theorem lintegral_Ioc_le_perimeter_div_mul (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : κ ≤ 0 ∨ b < π / √κ) :
    ∫⁻ t in Ioc a b, polarPerimeter p L t ≤
      perimeter (m + 1) μ (eball p (ENNReal.ofReal a)) / ENNReal.ofReal (modelArea (m + 1) κ a) *
        ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) := by
  set c := perimeter (m + 1) μ (eball p (ENNReal.ofReal a)) /
    ENNReal.ofReal (modelArea (m + 1) κ a) with hc
  have hmeas := (continuous_modelArea (m + 1) κ).measurable.ennreal_ofReal
  calc ∫⁻ t in Ioc a b, polarPerimeter p L t
      = ∫⁻ t in Ioo a b, polarPerimeter p L t :=
        (setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b))).symm
    _ ≤ ∫⁻ t in Ioo a b, c * ENNReal.ofReal (modelArea (m + 1) κ t) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have hSt := modelArea_pos_anyK (Nat.add_one_pos m) (ha.trans ht.1)
          (hb.imp_right fun h ↦ ht.2.trans h)
        exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hSt).ne' ENNReal.ofReal_ne_top).1
          (polarPerimeter_div_le_perimeter_div hRic hμ hL ha ht.1
            (hb.imp_right fun h ↦ ht.2.trans h))
    _ = ∫⁻ t in Ioc a b, c * ENNReal.ofReal (modelArea (m + 1) κ t) :=
        setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b))
    _ = c * ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) := by
        rw [lintegral_const_mul _ hmeas,
          lintegral_Ioc_modelArea_anyK (m + 1) ha.le hab.le (hb.imp_right le_of_lt)]

/-- Theorem 8.5 (iv) for `n = m + 1`. -/
theorem perimeter_div_le_annulus_ratio_le_succ (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂)
    (hr₂ : κ ≤ 0 ∨ r₂ < π / √κ) :
    perimeter (m + 1) μ (eball p (ENNReal.ofReal r₂)) / ENNReal.ofReal (modelArea (m + 1) κ r₂) ≤
        (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
          ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁) ∧
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
          ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁) ≤
        perimeter (m + 1) μ (eball p (ENNReal.ofReal r₁)) /
          ENNReal.ofReal (modelArea (m + 1) κ r₁) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hΔ := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) hr₁.le h₁₂ hr₂
  have hΔ0 : ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hΔ).ne'
  rw [measure_eball_sub_eq_lintegral_Ioc hμ hL hr₁.le h₁₂.le]
  exact ⟨(ENNReal.le_div_iff_mul_le (Or.inl hΔ0) (Or.inl ENNReal.ofReal_ne_top)).2
      (perimeter_eball_div_mul_le_lintegral hRic hμ hL hr₁.le h₁₂ hr₂),
    (ENNReal.div_le_iff hΔ0 ENNReal.ofReal_ne_top).2
      (lintegral_Ioc_le_perimeter_div_mul hRic hμ hL hr₁ h₁₂ hr₂)⟩

/-- Theorem 8.5 (v) for `n = m + 1`. -/
theorem perimeter_div_modelArea_le_measure_div_volModel_succ (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r : ℝ} (hr : 0 < r)
    (hrk : κ ≤ 0 ∨ r < π / √κ) :
    perimeter (m + 1) μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea (m + 1) κ r) ≤
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel (m + 1) κ r) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have h0 : volModel (m + 1) κ 0 = 0 := by simp [volModel]
  have hΔ := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) le_rfl hr hrk
  rw [h0, sub_zero] at hΔ
  have h := perimeter_eball_div_mul_le_lintegral hRic hμ hL le_rfl hr hrk
  rw [h0, sub_zero, ← measure_eball_eq_lintegral_polarPerimeter hμ hL hr.le] at h
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hΔ).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2 h

end Succ

section General

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Theorem 8.5 (iv)** (p. 46), annulus form: for `0 < r₁ < r₂ < T_k`,
`P(B_{r₂})/S(r₂) ≤ (μ(B_{r₂}) - μ(B_{r₁}))/(v(r₂) - v(r₁)) ≤ P(B_{r₁})/S(r₁)`.
Stated for `1 ≤ n`; the volume difference is the truncated difference in `ℝ≥0∞`, which is the true
difference because the balls have finite volume. -/
theorem perimeter_div_le_annulus_ratio_le (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂ : k ≤ 0 ∨ r₂ < Real.pi / √k) :
    perimeter n μ (eball p (ENNReal.ofReal r₂)) / ENNReal.ofReal (modelArea n k r₂) ≤
        (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
          ENNReal.ofReal (volModel n k r₂ - volModel n k r₁) ∧
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
          ENNReal.ofReal (volModel n k r₂ - volModel n k r₁) ≤
        perimeter n μ (eball p (ENNReal.ofReal r₁)) / ENNReal.ofReal (modelArea n k r₁) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact perimeter_div_le_annulus_ratio_le_succ (ricciGE_succ_iff.2 hRic) hμ p hr₁ h₁₂ hr₂

/-- **Theorem 8.5 (v)** (p. 46), ball form: `P(B_r)/S(r) ≤ μ(B_r)/v(r)` for `0 < r < T_k`.
Stated for `1 ≤ n`. -/
theorem perimeter_div_modelArea_le_measure_div_volModel (hn : 1 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r : ℝ} (hr : 0 < r) (hrk : k ≤ 0 ∨ r < Real.pi / √k) :
    perimeter n μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (modelArea n k r) ≤
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel n k r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact perimeter_div_modelArea_le_measure_div_volModel_succ (ricciGE_succ_iff.2 hRic) hμ p hr hrk

end General

end RicciGeometry
