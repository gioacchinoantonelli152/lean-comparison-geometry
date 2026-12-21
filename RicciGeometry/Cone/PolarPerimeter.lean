module

public import IntermediateCurvature.Geometry.PolarIntegral
public import IntermediateCurvature.Geometry.BishopGromov2
public import RicciGeometry.Comparison.BishopGromovDimOne

/-!
# The polar perimeter of distance balls (a substitute for `Per(B_s(p))`)

The proof of Theorem 18.7 (lecture notes pp. 122, 125–126) uses the perimeter `Per(B_s(p))` of
distance balls (Definition 6.9) only through: `|B_s(p)| = ∫₀ˢ Per(B_t(p)) dt` and
Bishop–Gromov (Theorem 8.5(i)), `Per(B_s(p)) / S(n, k, s)` nonincreasing. Convention: replace
`Per(B_s(p))` by the **polar perimeter**

  `P(t) = ∫_{S^{n-1}} 1[0 < t < c(Lθ)] · J(θ, t) dσ(θ)`,

`J = polarDensity p L` the polar volume density at `p` in orthonormal coordinates `L`, `c` the cut
time (`IntermediateCurvature.cutTime`), `σ` the sphere measure. It is defined from the polar
coordinates of `intermediate_curvature`, with no perimeter theory. (The identification
`P = Per(B_t(p))` for a.e. `t` is a corollary of the perimeter theory and is not needed.)

Setting: `M` complete, connected, modelled on `𝔼 (m + 1)`, `μ` the Riemannian volume.

* `polarPerimeter p L t` — the definition;
* `measure_eball_eq_lintegral_polarPerimeter` — `|B_R(p)| = ∫_{(0,R]} P(t) dt`;
* `polarPerimeter_mul_le` — **Bishop–Gromov 8.5(i), polar form**: under `Ric ≥ m κ`, `κ ≤ 0`,
  for `0 < t ≤ t'`: `P(t') S(t) ≤ P(t) S(t')`, `S(t) = modelArea (m + 1) κ t =
  sphereArea · sn_κ(t)^m` (the notes' `S(n, k, t)`), i.e. `P / S` is nonincreasing;
* `polarPerimeter_le_modelArea` — `P(t) ≤ S(t)`;
* `modelArea_le_lintegral_Ioc`, `lintegral_Ioc_le_modelArea` — the integrated comparisons
  `P(r) (V(b) − V(a)) ≤ S(r) ∫_{(a,b]} P` (`b ≤ r`) and `S(r) ∫_{(a,b]} P ≤ P(r) (V(b) − V(a))`
  (`r ≤ a`), `V = volModel`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The model sphere area `S(n, κ, t) = sphereArea n · sn_κ(t)^{n-1}` (the area of the sphere of
radius `t` in the model space of curvature `κ`); `volModel n κ r = ∫₀ʳ S(n, κ, t) dt`. -/
def modelArea (n : ℕ) (κ t : ℝ) : ℝ := sphereArea n * sn κ t ^ (n - 1)

theorem continuous_modelArea (n : ℕ) (κ : ℝ) : Continuous (modelArea n κ) :=
  continuous_const.mul ((continuous_sn κ).pow _)

theorem modelArea_pos {n : ℕ} (hn : 0 < n) {κ t : ℝ} (hκ : κ ≤ 0) (ht : 0 < t) :
    0 < modelArea n κ t :=
  mul_pos (sphereArea_pos hn) (pow_pos (sn_pos_of_nonpos hκ ht) _)

theorem modelArea_nonneg (n : ℕ) {κ t : ℝ} (hκ : κ ≤ 0) (ht : 0 ≤ t) : 0 ≤ modelArea n κ t := by
  unfold modelArea sphereArea
  exact mul_nonneg (by positivity) (pow_nonneg (sn_nonneg_of_nonpos hκ ht) _)

/-- `∫ₐᵇ S = V(b) − V(a)`. -/
theorem integral_modelArea (n : ℕ) (κ a b : ℝ) :
    ∫ t in a..b, modelArea n κ t = volModel n κ b - volModel n κ a := by
  unfold modelArea volModel
  rw [intervalIntegral.integral_const_mul, ← mul_sub]
  congr 1
  exact (intervalIntegral.integral_interval_sub_left (f := fun t ↦ sn κ t ^ (n - 1))
      (((continuous_sn κ).pow _).intervalIntegrable _ _)
      (((continuous_sn κ).pow _).intervalIntegrable _ _)).symm

/-- `∫⁻_{(a,b]} S = V(b) − V(a)` for `0 ≤ a ≤ b`, `κ ≤ 0`. -/
theorem lintegral_Ioc_modelArea (n : ℕ) {κ a b : ℝ} (hκ : κ ≤ 0) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (modelArea n κ t) =
      ENNReal.ofReal (volModel n κ b - volModel n κ a) := by
  rw [← integral_modelArea, intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((continuous_modelArea n κ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦
      modelArea_nonneg n hκ (ha.trans ht.1.le))

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

/-- **Polar perimeter** of the distance sphere of radius `t` about `p`:
`P(t) = ∫_{S^m} 1[0 < t ∧ t < c(Lθ)] · J(θ, t) dσ(θ)`. -/
def polarPerimeter (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1,
    {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧ ENNReal.ofReal t < cutTime p (L θ)}.indicator
      (fun θ ↦ ENNReal.ofReal (polarDensity p L θ t)) θ ∂(volume : Measure (𝔼 (m + 1))).toSphere

variable {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- The polar weight at `(θ, t)`, `t < R`, does not depend on `R`. -/
theorem polarWeight_eq_indicator {R t : ℝ} (htR : t < R) (θ : sphere (0 : 𝔼 (m + 1)) 1) :
    polarWeight p L R (θ, t) =
      {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧ ENNReal.ofReal t < cutTime p (L θ)}.indicator
        (fun θ ↦ ENNReal.ofReal (polarDensity p L θ t)) θ := by
  simp only [polarWeight]
  by_cases ht : 0 < t
  · have h := lt_truncCutTime_iff (p := p) (θ := L θ) (R := R) ht
    by_cases hc : ENNReal.ofReal t < cutTime p (L θ)
    · rw [indicator_of_mem (show t ∈ Ioo 0 (truncCutTime p (L θ) R) from ⟨ht, h.2 ⟨hc, htR⟩⟩),
        indicator_of_mem (show θ ∈ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧
          ENNReal.ofReal t < cutTime p (L θ)} from ⟨ht, hc⟩)]
    · rw [indicator_of_notMem (show t ∉ Ioo 0 (truncCutTime p (L θ) R) from
          fun h' ↦ hc (h.1 h'.2).1),
        indicator_of_notMem (show θ ∉ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧
          ENNReal.ofReal t < cutTime p (L θ)} from fun h' ↦ hc h'.2)]
  · rw [indicator_of_notMem (show t ∉ Ioo 0 (truncCutTime p (L θ) R) from fun h' ↦ ht h'.1),
      indicator_of_notMem (show θ ∉ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧
          ENNReal.ofReal t < cutTime p (L θ)} from fun h' ↦ ht h'.1)]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
theorem polarPerimeter_eq {R t : ℝ} (htR : t < R) :
    polarPerimeter p L t = ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, polarWeight p L R (θ, t)
      ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
  simp only [polarPerimeter, polarWeight_eq_indicator htR]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
theorem polarWeight_eq_zero_of_le {R t : ℝ} (hR : 0 ≤ R) (hRt : R ≤ t)
    (θ : sphere (0 : 𝔼 (m + 1)) 1) : polarWeight p L R (θ, t) = 0 := by
  simp only [polarWeight]
  exact indicator_of_notMem (show t ∉ Ioo 0 (truncCutTime p (L θ) R) from
    fun h ↦ absurd (h.2.trans_le (truncCutTime_le p _ hR)) (not_lt.2 hRt)) _

/-- **Ball volumes from the polar perimeter**: `μ(B_R(p)) = ∫_{(0,R]} P(t) dt`, `R ≥ 0`. -/
theorem measure_eball_eq_lintegral_polarPerimeter [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ)
    (hL : IsOrthonormalCoord p L) {R : ℝ}
    (hR : 0 ≤ R) :
    μ (eball p (ENNReal.ofReal R)) = ∫⁻ t in Ioc 0 R, polarPerimeter p L t := by
  rw [measure_eball_eq_polar' hμ hL R]
  have h1 : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1,
      ∫⁻ t in Ioo 0 (truncCutTime p (L θ) R), ENNReal.ofReal (polarDensity p L θ t) =
        ∫⁻ t, polarWeight p L R (θ, t) := fun θ ↦
    (lintegral_indicator measurableSet_Ioo _).symm
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun θ t ↦ polarWeight p L R (θ, t))
      (measurable_polarWeight R).aemeasurable,
    ← setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := R)),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ Ioo 0 R
  · rw [indicator_of_mem ht, polarPerimeter_eq ht.2]
  · rw [indicator_of_notMem ht]
    rw [mem_Ioo, not_and_or] at ht
    have h0 : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, polarWeight p L R (θ, t) = 0 := fun θ ↦ by
      rcases ht with h | h
      · simp only [polarWeight]
        exact indicator_of_notMem (show t ∉ Ioo 0 (truncCutTime p (L θ) R) from
          fun h' ↦ h h'.1) _
      · exact polarWeight_eq_zero_of_le hR (not_lt.1 h) θ
    simp only [h0, lintegral_zero]

/-- Per-ray input: `J(θ, ·) / sn_κ^m` is nonincreasing and `J ≤ sn_κ^m` on `(0, c)` (dimension
`m + 1 ≥ 1`; for `m = 0`, `J = 1`). -/
theorem polarDensity_ray [CompleteSpace M] {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ))
    (hL : IsOrthonormalCoord p L) (θ : sphere (0 : 𝔼 (m + 1)) 1) (R : ℝ) :
    AntitoneOn (fun t ↦ polarDensity p L θ t / sn κ t ^ m)
        (Ioo 0 (truncCutTime p (L θ) R)) ∧
      ∀ t ∈ Ioo 0 (truncCutTime p (L θ) R), polarDensity p L θ t ≤ sn κ t ^ m := by
  have hθ : ‖(θ : 𝔼 (m + 1))‖ = 1 := by simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun t ht t' ht' _ ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [pow_zero, div_one]
      rw [polarDensity_eq_one_dim_one hL hθ ht.1, polarDensity_eq_one_dim_one hL hθ ht'.1]
    · rw [polarDensity_eq_one_dim_one hL hθ ht.1, pow_zero]
  · obtain ⟨-, h1, h2⟩ := polarDensity_comparison hm hRic hL hθ R
    exact ⟨h1, h2⟩

/-- **Bishop–Gromov 8.5(i), polar form**: for `κ ≤ 0`, `Ric ≥ m κ` and `0 < t ≤ t'`,
`P(t') · S(t) ≤ P(t) · S(t')` (i.e. `P / S` is nonincreasing). -/
theorem polarPerimeter_mul_le [CompleteSpace M] {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {t t' : ℝ} (ht : 0 < t)
    (htt' : t ≤ t') :
    polarPerimeter p L t' * ENNReal.ofReal (modelArea (m + 1) κ t) ≤
      polarPerimeter p L t * ENNReal.ofReal (modelArea (m + 1) κ t') := by
  have hR : t' < t' + 1 := lt_add_one t'
  rw [polarPerimeter_eq hR, polarPerimeter_eq (htt'.trans_lt hR),
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ ↦ ?_
  simp only [polarWeight]
  by_cases h' : t' ∈ Ioo 0 (truncCutTime p (L θ) (t' + 1))
  · have h : t ∈ Ioo 0 (truncCutTime p (L θ) (t' + 1)) := ⟨ht, htt'.trans_lt h'.2⟩
    rw [indicator_of_mem h', indicator_of_mem h]
    obtain ⟨hA, -⟩ := polarDensity_ray hRic hL θ (t' + 1)
    have hA' := hA h h' htt'
    simp only at hA'
    have hs : 0 < sn κ t ^ m := pow_pos (sn_pos_of_nonpos hκ ht) _
    have hs' : 0 < sn κ t' ^ m := pow_pos (sn_pos_of_nonpos hκ (ht.trans_le htt')) _
    rw [div_le_div_iff₀ hs' hs] at hA'
    have hJ := polarDensity_nonneg p L θ ht.le
    have hJ' := polarDensity_nonneg p L θ (ht.le.trans htt')
    rw [← ENNReal.ofReal_mul hJ', ← ENNReal.ofReal_mul hJ]
    apply ENNReal.ofReal_le_ofReal
    simp only [modelArea, Nat.add_sub_cancel]
    have hA0 := (sphereArea_pos (Nat.add_one_pos m)).le
    nlinarith [mul_le_mul_of_nonneg_left hA' hA0]
  · rw [indicator_of_notMem h', zero_mul]
    exact zero_le

/-- **Pointwise Bishop bound**: `P(t) ≤ S(t)` under `Ric ≥ m κ`. -/
theorem polarPerimeter_le_modelArea [CompleteSpace M] {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) (t : ℝ) :
    polarPerimeter p L t ≤ ENNReal.ofReal (modelArea (m + 1) κ t) := by
  have hR : t < t + 1 := lt_add_one t
  rw [polarPerimeter_eq hR]
  calc ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, polarWeight p L (t + 1) (θ, t)
        ∂(volume : Measure (𝔼 (m + 1))).toSphere
      ≤ ∫⁻ _θ : sphere (0 : 𝔼 (m + 1)) 1, ENNReal.ofReal (sn κ t ^ m)
        ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
        refine lintegral_mono fun θ ↦ ?_
        simp only [polarWeight]
        by_cases h : t ∈ Ioo 0 (truncCutTime p (L θ) (t + 1))
        · rw [indicator_of_mem h]
          exact ENNReal.ofReal_le_ofReal ((polarDensity_ray hRic hL θ (t + 1)).2 t h)
        · rw [indicator_of_notMem h]; exact zero_le
    _ = ENNReal.ofReal (modelArea (m + 1) κ t) := by
        rw [lintegral_const, toSphere_univ_eq, modelArea, Nat.add_sub_cancel,
          ENNReal.ofReal_mul (sphereArea_pos (Nat.add_one_pos m)).le, mul_comm]

theorem polarPerimeter_ne_top [CompleteSpace M] {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) (t : ℝ) :
    polarPerimeter p L t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (polarPerimeter_le_modelArea hRic hL t)

/-- **Integrated comparison, inner side**: for `0 ≤ a ≤ b ≤ r`:
`P(r) (V(b) − V(a)) ≤ S(r) ∫_{(a,b]} P`. -/
theorem modelArea_le_lintegral_Ioc [CompleteSpace M] {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {a b r : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbr : b ≤ r) :
    polarPerimeter p L r * ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) ≤
      ENNReal.ofReal (modelArea (m + 1) κ r) * ∫⁻ t in Ioc a b, polarPerimeter p L t := by
  rw [← lintegral_Ioc_modelArea (m + 1) hκ ha hab,
    ← lintegral_const_mul' _ _ (polarPerimeter_ne_top hRic hL r),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
  have h := polarPerimeter_mul_le hκ hRic hL (ha.trans_lt ht.1) (ht.2.trans hbr)
  rw [mul_comm (ENNReal.ofReal _)]
  exact h

/-- **Integrated comparison, outer side**: for `0 < r ≤ a ≤ b`:
`S(r) ∫_{(a,b]} P ≤ P(r) (V(b) − V(a))`. -/
theorem lintegral_Ioc_le_modelArea [CompleteSpace M] {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {a b r : ℝ} (hr : 0 < r)
    (hra : r ≤ a) (hab : a ≤ b) :
    ENNReal.ofReal (modelArea (m + 1) κ r) * ∫⁻ t in Ioc a b, polarPerimeter p L t ≤
      polarPerimeter p L r * ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) := by
  rw [← lintegral_Ioc_modelArea (m + 1) hκ (hr.le.trans hra) hab,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (polarPerimeter_ne_top hRic hL r)]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
  have h := polarPerimeter_mul_le hκ hRic hL hr (hra.trans ht.1.le)
  rw [mul_comm (ENNReal.ofReal _)]
  exact h

end RicciGeometry
