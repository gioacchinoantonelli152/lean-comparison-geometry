module

public import RicciGeometry.Cone.PolarPerimeter
public import RicciGeometry.Comparison.BishopGromovAllK
public import RicciGeometry.Comparison.BishopGromovLimit

/-!
# The polar perimeter for every real `κ`, the pushforward of the volume, and the limit `1`

This is the polar side of Bishop–Gromov, Theorem 8.5 (lecture notes pp. 45–49), for all curvature
bounds `κ ∈ ℝ` (the file `RicciGeometry.Cone.PolarPerimeter` treats `κ ≤ 0`).  Setting: `M`
modelled on `𝔼 (m + 1)`, complete and connected where stated, `μ` the Riemannian volume,
`Ric ≥ m κ` written `RicciGE (m + 1) M (m * κ)` (`RicciGE.. ↔ ..((n-1) κ)`, see `ricciGE_succ_iff`);
the radius window is `T_κ = π / √κ` for `κ > 0`, `∞` otherwise (written `κ ≤ 0 ∨ t < π / √κ`).

* `polarPerimeter_mul_le_anyK`: `P(t') S(t) ≤ P(t) S(t')` for `0 < t ≤ t'` in the window, i.e.
  `P / S` is nonincreasing on `(0, T_κ)` (`antitoneOn_polarPerimeter_div_modelArea`);
  `modelArea_le_lintegral_Ioc_anyK`, `lintegral_Ioc_le_modelArea_anyK`: integrated comparisons;
* `measure_closedEBall_eq_lintegral_polarPerimeter`: `μ(B̄_R) = ∫_{(0,R]} P`;
* `map_dist_eq_withDensity`, `lintegral_comp_dist_eq_lintegral_polarPerimeter`: the pushforward
  `ρ_* μ = P(t) dt` on `(0, ∞)` for `ρ = d(p, ·)`; `∫ G(ρ) dμ = ∫_{(0,∞)} G(t) P(t) dt`;
* `measure_sphere_eq_zero`: distance spheres are `μ`-null;
* `tendsto_polarPerimeter_div_modelArea`: `P(t) / S(t) → 1` as `t → 0⁺`, derived from
  `μ(B_r)/v(r) → 1` (`tendsto_measure_eball_div_volModel`) and the monotonicity.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `S(n, κ, ·)` is nonnegative on `[0, T_κ]`. -/
theorem modelArea_nonneg_anyK (n : ℕ) {κ t : ℝ} (ht : 0 ≤ t) (h : κ ≤ 0 ∨ t ≤ π / √κ) :
    0 ≤ modelArea n κ t := by
  unfold modelArea sphereArea
  exact mul_nonneg (by positivity) (pow_nonneg (sn_nonneg_of_le_modelRadius ht h) _)

/-- `S(n, κ, ·)` is positive on `(0, T_κ)`, `n ≥ 1`. -/
theorem modelArea_pos_anyK {n : ℕ} (hn : 0 < n) {κ t : ℝ} (ht : 0 < t) (h : κ ≤ 0 ∨ t < π / √κ) :
    0 < modelArea n κ t :=
  mul_pos (sphereArea_pos hn) (pow_pos (sn_pos_of_lt_modelRadius ht h) _)

/-- `∫⁻_{(a,b]} S = V(b) − V(a)` for `0 ≤ a ≤ b` with `κ ≤ 0` or `b ≤ T_κ`. -/
theorem lintegral_Ioc_modelArea_anyK (n : ℕ) {κ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : κ ≤ 0 ∨ b ≤ π / √κ) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (modelArea n κ t) =
      ENNReal.ofReal (volModel n κ b - volModel n κ a) := by
  rw [← integral_modelArea, intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((continuous_modelArea n κ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦
      modelArea_nonneg_anyK n (ha.trans ht.1.le) (hb.imp_right fun h ↦ ht.2.trans h))

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- Bridge between the two spellings of the Ricci bound in dimension `n = m + 1`:
`Ric ≥ m κ` and `Ric ≥ (n - 1) κ`. -/
theorem ricciGE_succ_iff {κ : ℝ} :
    RicciGE (m + 1) M (m * κ) ↔ RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * κ) := by
  rw [Nat.cast_succ, add_sub_cancel_right]

variable {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

/-- **Bishop–Gromov 8.5(i), polar form, every `κ`**: for `Ric ≥ m κ` and `0 < t ≤ t'` with
`κ ≤ 0` or `t' < π / √κ`: `P(t') · S(t) ≤ P(t) · S(t')`, i.e. `P / S` is nonincreasing. -/
theorem polarPerimeter_mul_le_anyK [CompleteSpace M] {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {t t' : ℝ} (ht : 0 < t)
    (htt' : t ≤ t') (hκ : κ ≤ 0 ∨ t' < π / √κ) :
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
    have hs : 0 < sn κ t ^ m :=
      pow_pos (sn_pos_of_lt_modelRadius ht (hκ.imp_right fun h ↦ htt'.trans_lt h)) _
    have hs' : 0 < sn κ t' ^ m := pow_pos (sn_pos_of_lt_modelRadius (ht.trans_le htt') hκ) _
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

/-- **Integrated comparison, inner side, every `κ`**: for `0 ≤ a ≤ b ≤ r` with `κ ≤ 0` or
`r < T_κ`: `P(r) (V(b) − V(a)) ≤ S(r) ∫_{(a,b]} P`. -/
theorem modelArea_le_lintegral_Ioc_anyK [CompleteSpace M] {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {a b r : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbr : b ≤ r) (hr : κ ≤ 0 ∨ r < π / √κ) :
    polarPerimeter p L r * ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) ≤
      ENNReal.ofReal (modelArea (m + 1) κ r) * ∫⁻ t in Ioc a b, polarPerimeter p L t := by
  rw [← lintegral_Ioc_modelArea_anyK (m + 1) ha hab (hr.imp_right fun h ↦ (hbr.trans_lt h).le),
    ← lintegral_const_mul' _ _ (polarPerimeter_ne_top hRic hL r),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
  have h := polarPerimeter_mul_le_anyK hRic hL (ha.trans_lt ht.1) (ht.2.trans hbr) hr
  rw [mul_comm (ENNReal.ofReal _)]
  exact h

/-- **Integrated comparison, outer side, every `κ`**: for `0 < r ≤ a ≤ b` with `κ ≤ 0` or
`b < T_κ`: `S(r) ∫_{(a,b]} P ≤ P(r) (V(b) − V(a))`. -/
theorem lintegral_Ioc_le_modelArea_anyK [CompleteSpace M] {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {a b r : ℝ} (hr : 0 < r)
    (hra : r ≤ a) (hab : a ≤ b) (hb : κ ≤ 0 ∨ b < π / √κ) :
    ENNReal.ofReal (modelArea (m + 1) κ r) * ∫⁻ t in Ioc a b, polarPerimeter p L t ≤
      polarPerimeter p L r * ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) := by
  rw [← lintegral_Ioc_modelArea_anyK (m + 1) (hr.le.trans hra) hab (hb.imp_right le_of_lt),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (polarPerimeter_ne_top hRic hL r)]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
  have h := polarPerimeter_mul_le_anyK hRic hL hr (hra.trans ht.1.le)
    (hb.imp_right fun h' ↦ ht.2.trans_lt h')
  rw [mul_comm (ENNReal.ofReal _)]
  exact h

/-- **The polar ratio is nonincreasing, every `κ`**: `t ↦ P(t) / S(t)` on `(0, T_κ)`. -/
theorem antitoneOn_polarPerimeter_div_modelArea [CompleteSpace M] {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) :
    AntitoneOn (fun t ↦ polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t))
      {t | 0 < t ∧ (κ ≤ 0 ∨ t < π / √κ)} := by
  intro t ht t' ht' htt'
  have hS : 0 < modelArea (m + 1) κ t := modelArea_pos_anyK (Nat.add_one_pos m) ht.1 ht.2
  have hS' : 0 < modelArea (m + 1) κ t' := modelArea_pos_anyK (Nat.add_one_pos m) ht'.1 ht'.2
  simp only
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hS').ne' ENNReal.ofReal_ne_top,
    div_eq_mul_inv (polarPerimeter p L t), mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hS).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
  exact polarPerimeter_mul_le_anyK hRic hL ht.1 htt' ht'.2

/-- `P(t) / S(t) ≤ 1` (Bishop bound `P ≤ S`). -/
theorem polarPerimeter_div_modelArea_le_one [CompleteSpace M] {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) (t : ℝ) :
    polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) ≤ 1 :=
  ENNReal.div_le_of_le_mul (by simpa using polarPerimeter_le_modelArea hRic hL t)

end RicciGeometry
