module

public import RicciGeometry.Comparison.ModelBall
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The polar chart of the round sphere (Obata)

Pure Euclidean geometry, no manifold.

For `k > 0`, a unit vector `e₀` in `𝔼 (n+1)` and a linear isometry `ι : 𝔼 n → 𝔼 (n+1)` with
`ι v ⊥ e₀`, the polar chart of the sphere of radius `1/√k` centred at the north pole `e₀/√k` is
`Ψ(v) = cos(√k‖v‖)/√k · e₀ + sin(√k‖v‖)/(√k‖v‖) · ι v`
(at `v = 0` the second term is `0` by `x / 0 = 0`).

* `sphereE0`, `sphereIota`: the concrete `e₀ = e_0` and `ι v = (0, v)`.
* `polarSphere`: `Ψ`.
* `norm_polarSphere`: `‖Ψ v‖ = 1/√k`; `inner_e₀_polarSphere`: `⟪e₀, Ψ v⟫ = cos(√k‖v‖)/√k`.
* `angle_north_polarSphere`, `angle_south_polarSphere`: `∠(N, Ψ v) = √k‖v‖` and
  `∠(S, Ψ v) = π - √k‖v‖` for `‖v‖ ≤ π/√k`, `N = e₀/√k`, `S = -N`.
* `polarSphere_hasFDerivAt`, `polarSphere_metric`: for `v ≠ 0`, `Ψ` is differentiable with
  `‖DΨ_v a‖² = modelPolarInner k v a a` (the pull-back of the Euclidean metric is the model metric).
-/

@[expose] public section

noncomputable section

open Set
open scoped RealInnerProductSpace Real

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### The concrete pole and embedding -/

/-- The first basis vector `e₀` of `𝔼 (n+1)`. -/
def sphereE0 (n : ℕ) : 𝔼 (n + 1) := EuclideanSpace.single 0 1

/-- The linear isometry `v ↦ (0, v)` of `𝔼 n` into `𝔼 (n+1)`. -/
def sphereIota (n : ℕ) : (𝔼 n) →ₗᵢ[ℝ] (𝔼 (n + 1)) where
  toFun v := WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) v.ofLp)
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ]

theorem norm_sphereE0 (n : ℕ) : ‖sphereE0 n‖ = 1 := by
  simp [sphereE0]

theorem inner_sphereE0_sphereIota (n : ℕ) (v : 𝔼 n) : ⟪sphereE0 n, sphereIota n v⟫ = 0 := by
  simp [sphereE0, sphereIota, EuclideanSpace.inner_single_left]

/-! ### The polar chart -/

/-- The polar chart `Ψ_k(v) = cos(√k|v|)/√k · e₀ + sin(√k|v|)/(√k|v|) · ι v` of the round sphere of
radius `1/√k`, centred at the north pole `e₀/√k`. -/
def polarSphere (k : ℝ) {n : ℕ} (e₀ : 𝔼 (n + 1)) (ι : (𝔼 n) →ₗᵢ[ℝ] (𝔼 (n + 1)))
    (v : 𝔼 n) : 𝔼 (n + 1) :=
  (Real.cos (√k * ‖v‖) / √k) • e₀ + (Real.sin (√k * ‖v‖) / (√k * ‖v‖)) • ι v

section Basic

variable {n : ℕ} {k : ℝ} {e₀ : 𝔼 (n + 1)} {ι : (𝔼 n) →ₗᵢ[ℝ] (𝔼 (n + 1))}

theorem polarSphere_zero : polarSphere k e₀ ι 0 = (1 / √k) • e₀ := by
  simp [polarSphere]

/-- `⟪e₀, Ψ v⟫ = cos(√k‖v‖)/√k`. -/
theorem inner_e₀_polarSphere (he₀ : ‖e₀‖ = 1) (hι : ∀ v, ⟪e₀, ι v⟫ = 0) (v : 𝔼 n) :
    ⟪e₀, polarSphere k e₀ ι v⟫ = Real.cos (√k * ‖v‖) / √k := by
  rw [polarSphere, inner_add_right, inner_smul_right, inner_smul_right, hι,
    real_inner_self_eq_norm_sq, he₀]
  ring

/-- `‖Ψ v‖ = 1/√k`: the chart takes values in the sphere of radius `1/√k`. -/
theorem norm_polarSphere (hk : 0 < k) (he₀ : ‖e₀‖ = 1) (hι : ∀ v, ⟪e₀, ι v⟫ = 0) (v : 𝔼 n) :
    ‖polarSphere k e₀ ι v‖ = 1 / √k := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  by_cases hv : v = 0
  · rw [hv, polarSphere_zero, norm_smul, he₀, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have horth : ⟪(Real.cos (√k * ‖v‖) / √k) • e₀,
      (Real.sin (√k * ‖v‖) / (√k * ‖v‖)) • ι v⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, hι]; simp
  rw [polarSphere, norm_add_sq_real, horth, norm_smul, norm_smul, he₀, LinearIsometry.norm_map]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_one]
  have h := Real.sin_sq_add_cos_sq (√k * ‖v‖)
  field_simp
  linear_combination h

/-- `∠(e₀, Ψ v) = √k‖v‖` for `√k‖v‖ ≤ π`. -/
theorem angle_e₀_polarSphere (hk : 0 < k) (he₀ : ‖e₀‖ = 1) (hι : ∀ v, ⟪e₀, ι v⟫ = 0) {v : 𝔼 n}
    (hv : ‖v‖ ≤ π / √k) :
    InnerProductGeometry.angle e₀ (polarSphere k e₀ ι v) = √k * ‖v‖ := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  rw [InnerProductGeometry.angle, inner_e₀_polarSphere he₀ hι, norm_polarSphere hk he₀ hι, he₀,
    one_mul]
  have : Real.cos (√k * ‖v‖) / √k / (1 / √k) = Real.cos (√k * ‖v‖) := by field_simp
  rw [this]
  exact Real.arccos_cos (by positivity) ((le_div_iff₀ hs).1 hv |>.trans_eq' (mul_comm _ _))

/-- `∠(N, Ψ v) = √k‖v‖` for the north pole `N = e₀/√k` and `‖v‖ ≤ π/√k`. -/
theorem angle_north_polarSphere (hk : 0 < k) (he₀ : ‖e₀‖ = 1) (hι : ∀ v, ⟪e₀, ι v⟫ = 0)
    {v : 𝔼 n} (hv : ‖v‖ ≤ π / √k) :
    InnerProductGeometry.angle ((1 / √k) • e₀) (polarSphere k e₀ ι v) = √k * ‖v‖ := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (by positivity)]
  exact angle_e₀_polarSphere hk he₀ hι hv

/-- `∠(S, Ψ v) = π - √k‖v‖` for the south pole `S = -e₀/√k` and `‖v‖ ≤ π/√k`. -/
theorem angle_south_polarSphere (hk : 0 < k) (he₀ : ‖e₀‖ = 1) (hι : ∀ v, ⟪e₀, ι v⟫ = 0)
    {v : 𝔼 n} (hv : ‖v‖ ≤ π / √k) :
    InnerProductGeometry.angle (-((1 / √k) • e₀)) (polarSphere k e₀ ι v) = π - √k * ‖v‖ := by
  rw [InnerProductGeometry.angle_neg_left, angle_north_polarSphere hk he₀ hι hv]

end Basic

/-! ### The metric identity -/

/-- Norm of `c₁ e₀ + ι (c₂ a + c₃ w)` for `e₀ ⊥ ι`. -/
theorem norm_sq_comb {n : ℕ} {e₀ : 𝔼 (n + 1)} {ι : (𝔼 n) →ₗᵢ[ℝ] (𝔼 (n + 1))} (he₀ : ‖e₀‖ = 1)
    (hι : ∀ v, ⟪e₀, ι v⟫ = 0) (c₁ c₂ c₃ : ℝ) (a w : 𝔼 n) :
    ‖c₁ • e₀ + ι (c₂ • a + c₃ • w)‖ ^ 2 =
      c₁ ^ 2 + (c₂ ^ 2 * ‖a‖ ^ 2 + c₃ ^ 2 * ‖w‖ ^ 2 + 2 * (c₂ * c₃ * ⟪a, w⟫)) := by
  have horth : ⟪c₁ • e₀, ι (c₂ • a + c₃ • w)⟫ = 0 := by
    rw [inner_smul_left, hι]; simp
  rw [norm_add_sq_real, horth, norm_smul, LinearIsometry.norm_map,
    norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, he₀, mul_one, conj_trivial]
  ring

/-- The algebraic identity behind the metric computation (`S² + C² = 1`). -/
theorem polar_alg (s r α A S C : ℝ) (hs : s ≠ 0) (hr : r ≠ 0) (hSC : S ^ 2 + C ^ 2 = 1) :
    (-S * (r⁻¹ * α)) ^ 2 + ((S / (s * r)) ^ 2 * A +
      (((C * s * (s * r) - S * s) / (s * r) ^ 2 * (r⁻¹ * α)) ^ 2 * r ^ 2 +
        2 * (S / (s * r) * ((C * s * (s * r) - S * s) / (s * r) ^ 2 * (r⁻¹ * α)) * α))) =
      α * α / r ^ 2 + (S / s / r) ^ 2 * (A - α * α / r ^ 2) := by
  have key : (-S * (r⁻¹ * α)) ^ 2 + ((S / (s * r)) ^ 2 * A +
      (((C * s * (s * r) - S * s) / (s * r) ^ 2 * (r⁻¹ * α)) ^ 2 * r ^ 2 +
        2 * (S / (s * r) * ((C * s * (s * r) - S * s) / (s * r) ^ 2 * (r⁻¹ * α)) * α))) -
      (α * α / r ^ 2 + (S / s / r) ^ 2 * (A - α * α / r ^ 2)) =
      α ^ 2 / r ^ 2 * (S ^ 2 + C ^ 2 - 1) := by
    field_simp
    ring
  have h0 : α ^ 2 / r ^ 2 * (S ^ 2 + C ^ 2 - 1) = 0 := by rw [hSC]; ring
  linarith

/-- The candidate derivative of `Ψ` at `v ≠ 0`. -/
def polarSphereD (k : ℝ) {n : ℕ} (e₀ : 𝔼 (n + 1)) (ι : (𝔼 n) →ₗᵢ[ℝ] (𝔼 (n + 1))) (v : 𝔼 n) :
    (𝔼 n) →L[ℝ] (𝔼 (n + 1)) :=
  ((-Real.sin (√k * ‖v‖)) • (‖v‖⁻¹ • innerSL ℝ v)).smulRight e₀ +
    ((Real.sin (√k * ‖v‖) / (√k * ‖v‖)) • ι.toContinuousLinearMap +
      (((Real.cos (√k * ‖v‖) * √k * (√k * ‖v‖) - Real.sin (√k * ‖v‖) * √k) / (√k * ‖v‖) ^ 2) •
        (‖v‖⁻¹ • innerSL ℝ v)).smulRight (ι v))

theorem polarSphereD_apply {n : ℕ} (k : ℝ) (e₀ : 𝔼 (n + 1)) (ι : (𝔼 n) →ₗᵢ[ℝ] (𝔼 (n + 1)))
    (v a : 𝔼 n) :
    polarSphereD k e₀ ι v a =
      (-Real.sin (√k * ‖v‖) * (‖v‖⁻¹ * ⟪v, a⟫)) • e₀ +
        ι ((Real.sin (√k * ‖v‖) / (√k * ‖v‖)) • a +
          ((Real.cos (√k * ‖v‖) * √k * (√k * ‖v‖) - Real.sin (√k * ‖v‖) * √k) /
            (√k * ‖v‖) ^ 2 * (‖v‖⁻¹ * ⟪v, a⟫)) • v) := by
  simp only [polarSphereD, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, map_add, map_smul,
    LinearIsometry.coe_toContinuousLinearMap]

/-- The norm `‖·‖` is differentiable away from `0` with derivative `‖v‖⁻¹ ⟪v, ·⟫`. -/
theorem hasFDerivAt_norm_aux {n : ℕ} {v : 𝔼 n} (hv : v ≠ 0) :
    HasFDerivAt (fun y : 𝔼 n ↦ ‖y‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (by positivity)
  have e : (fun y : 𝔼 n ↦ √(‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [e] at h
  refine h.congr_fderiv ?_
  rw [Real.sqrt_sq hr.le]
  ext a
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp

/-- **`Ψ` is differentiable away from `0`.** -/
theorem polarSphere_hasFDerivAt {n : ℕ} (k : ℝ) (hk : 0 < k) (e₀ : 𝔼 (n + 1))
    (ι : (𝔼 n) →ₗᵢ[ℝ] (𝔼 (n + 1))) {v : 𝔼 n} (hv : v ≠ 0) :
    HasFDerivAt (polarSphere k e₀ ι) (polarSphereD k e₀ ι v) v := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hn := hasFDerivAt_norm_aux hv
  have hφ : HasDerivAt (fun t : ℝ ↦ Real.cos (√k * t) / √k) (-Real.sin (√k * ‖v‖)) ‖v‖ := by
    have h := (((hasDerivAt_id' ‖v‖).const_mul √k).cos).div_const √k
    refine h.congr_deriv ?_
    field_simp
  have hψ : HasDerivAt (fun t : ℝ ↦ Real.sin (√k * t) / (√k * t))
      ((Real.cos (√k * ‖v‖) * √k * (√k * ‖v‖) - Real.sin (√k * ‖v‖) * √k) / (√k * ‖v‖) ^ 2)
      ‖v‖ := by
    have h1 := ((hasDerivAt_id' ‖v‖).const_mul √k).sin
    have h2 : HasDerivAt (fun t : ℝ ↦ √k * t) √k ‖v‖ := by
      simpa using (hasDerivAt_id' ‖v‖).const_mul √k
    have h := h1.div h2 (by positivity)
    refine h.congr_deriv ?_
    ring
  have hA := (hφ.comp_hasFDerivAt v hn).smul_const e₀
  have hB := (hψ.comp_hasFDerivAt v hn).smul (ι.toContinuousLinearMap.hasFDerivAt (x := v))
  exact hA.add hB

/-- **The metric identity** (without the unused hypothesis
`‖v‖ < π/√k`): for `v ≠ 0`, `‖DΨ_v a‖² = modelPolarInner k v a a`. -/
theorem polarSphere_norm_sq_fderiv {n : ℕ} {k : ℝ} (hk : 0 < k) {e₀ : 𝔼 (n + 1)}
    (he₀ : ‖e₀‖ = 1) {ι : (𝔼 n) →ₗᵢ[ℝ] (𝔼 (n + 1))} (hι : ∀ v, ⟪e₀, ι v⟫ = 0) {v : 𝔼 n}
    (hv : v ≠ 0) (a : 𝔼 n) :
    ‖polarSphereD k e₀ ι v a‖ ^ 2 = modelPolarInner k v a a := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [polarSphereD_apply, norm_sq_comb he₀ hι]
  simp only [modelPolarInner, hv, ↓reduceIte, sn_of_pos hk]
  rw [real_inner_self_eq_norm_sq, real_inner_comm a v]
  have h := polar_alg (√k) ‖v‖ ⟪v, a⟫ (‖a‖ ^ 2) (Real.sin (√k * ‖v‖)) (Real.cos (√k * ‖v‖))
    hs.ne' hr.ne' (Real.sin_sq_add_cos_sq _)
  simp only [real_inner_comm a v] at h ⊢
  rw [real_inner_comm v a] at h ⊢
  linarith

/-- **`PolarSphereMetric`**: for `0 < k`, `‖e₀‖ = 1`, `ι ⊥ e₀`, and
`0 < ‖v‖ < π/√k`, `Ψ` has a Fréchet derivative `D` at `v` with `‖D a‖² = modelPolarInner k v a a`. -/
theorem polarSphere_metric {n : ℕ} (k : ℝ) (e₀ : 𝔼 (n + 1)) (ι : (𝔼 n) →ₗᵢ[ℝ] (𝔼 (n + 1)))
    (hk : 0 < k) (he₀ : ‖e₀‖ = 1) (hι : ∀ v, ⟪e₀, ι v⟫ = 0) (v : 𝔼 n) (hv : v ≠ 0)
    (_hlt : ‖v‖ < π / √k) :
    ∃ D : (𝔼 n) →L[ℝ] (𝔼 (n + 1)), HasFDerivAt (polarSphere k e₀ ι) D v ∧
      ∀ a, ‖D a‖ ^ 2 = modelPolarInner k v a a :=
  ⟨polarSphereD k e₀ ι v, polarSphere_hasFDerivAt k hk e₀ ι hv,
    polarSphere_norm_sq_fderiv hk he₀ hι hv⟩

end RicciGeometry
