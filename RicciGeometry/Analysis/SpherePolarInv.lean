module

public import RicciGeometry.Analysis.SpherePolar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The inverse of the polar chart of the round sphere (Obata)

Pure Euclidean geometry, no manifold. With `e₀ = sphereE0 n`, `ι = sphereIota n` and the
coordinate projection `π₀ = sphereProj n : 𝔼 (n+1) → 𝔼 n` (the left inverse of `ι`), the inverse of
`Ψ = polarSphere k e₀ ι` on the open ball of radius `π/√k` is
`Ψ⁻¹(y) = (arccos(√k ⟪e₀, y⟫) / (√k ‖π₀ y‖)) • π₀ y`.

* `continuous_polarSphere`: `Ψ` is continuous.
* `polarSphereInv`, `polarSphereInv_polarSphere`, `polarSphere_polarSphereInv`: two-sided inverse.
* `image_polarSphere_ball`: `Ψ '' ball(0, π/√k) = sphere(0, 1/√k) ∖ {S}`.
* `contDiffOn_polarSphereInv`: smooth on `{π₀ y ≠ 0, |√k ⟪e₀, y⟫| < 1}`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped RealInnerProductSpace Real ContDiff

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The coordinate projection `𝔼 (n+1) → 𝔼 n` forgetting the first coordinate. -/
def sphereProj (n : ℕ) : (𝔼 (n + 1)) →L[ℝ] (𝔼 n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (fun i : Fin n => y.ofLp i.succ)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }

theorem sphereProj_apply (n : ℕ) (y : 𝔼 (n + 1)) (i : Fin n) :
    sphereProj n y i = y i.succ := rfl

theorem sphereProj_sphereIota (n : ℕ) (v : 𝔼 n) : sphereProj n (sphereIota n v) = v := by
  ext i
  simp [sphereProj_apply, sphereIota]

theorem sphereProj_sphereE0 (n : ℕ) : sphereProj n (sphereE0 n) = 0 := by
  ext i
  simp [sphereProj_apply, sphereE0]

theorem inner_sphereE0_left (n : ℕ) (y : 𝔼 (n + 1)) : ⟪sphereE0 n, y⟫ = y 0 := by
  simp [sphereE0, EuclideanSpace.inner_single_left]

/-- Decomposition `y = ⟪e₀, y⟫ e₀ + ι (π₀ y)`. -/
theorem sphere_decomp (n : ℕ) (y : 𝔼 (n + 1)) :
    y = ⟪sphereE0 n, y⟫ • sphereE0 n + sphereIota n (sphereProj n y) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [inner_sphereE0_left]
    simp [sphereE0, sphereIota]
  · simp [sphereE0, sphereIota, sphereProj_apply]

theorem norm_sq_sphere_decomp (n : ℕ) (y : 𝔼 (n + 1)) :
    ‖y‖ ^ 2 = ⟪sphereE0 n, y⟫ ^ 2 + ‖sphereProj n y‖ ^ 2 := by
  conv_lhs => rw [sphere_decomp n y]
  rw [norm_add_sq_real, show ⟪⟪sphereE0 n, y⟫ • sphereE0 n, sphereIota n (sphereProj n y)⟫ = 0 by
    rw [inner_smul_left, inner_sphereE0_sphereIota]; simp, norm_smul, LinearIsometry.norm_map,
    norm_sphereE0]
  simp [sq_abs]

section Basic

variable {n : ℕ} {k : ℝ}

/-- `Ψ` is continuous (also at `0`). -/
theorem continuous_polarSphere (hk : 0 < k) :
    Continuous (polarSphere k (sphereE0 n) (sphereIota n)) := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have h1 : Continuous fun v : 𝔼 n ↦ (Real.cos (√k * ‖v‖) / √k) • sphereE0 n := by fun_prop
  have h2 : Continuous fun v : 𝔼 n ↦
      (Real.sin (√k * ‖v‖) / (√k * ‖v‖)) • sphereIota n v := by
    rw [continuous_iff_continuousAt]
    intro v
    by_cases hv : v = 0
    · subst hv
      rw [ContinuousAt, map_zero, smul_zero]
      refine squeeze_zero_norm (a := fun w : 𝔼 n ↦ ‖w‖) (fun w ↦ ?_) ?_
      · rw [norm_smul, LinearIsometry.norm_map, Real.norm_eq_abs, abs_div]
        by_cases hw : w = 0
        · simp [hw]
        have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
        calc |Real.sin (√k * ‖w‖)| / |√k * ‖w‖| * ‖w‖ ≤ 1 * ‖w‖ := by
              gcongr
              rw [div_le_one (by positivity)]
              exact Real.abs_sin_le_abs
          _ = ‖w‖ := one_mul _
      · simpa using (continuous_norm (E := 𝔼 n)).tendsto 0
    · have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have : ContinuousAt (fun v : 𝔼 n ↦ Real.sin (√k * ‖v‖) / (√k * ‖v‖)) v := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        exact mul_ne_zero hs.ne' hr
      exact this.smul (by fun_prop)
  exact h1.add h2

end Basic

section Inverse

variable {n : ℕ} {k : ℝ}

/-- The explicit inverse of the polar chart:
`Ψ⁻¹(y) = (arccos(√k ⟪e₀, y⟫) / (√k ‖π₀ y‖)) • π₀ y`. -/
def polarSphereInv (n : ℕ) (k : ℝ) (y : 𝔼 (n + 1)) : 𝔼 n :=
  (Real.arccos (√k * ⟪sphereE0 n, y⟫) / (√k * ‖sphereProj n y‖)) • sphereProj n y

theorem sphereProj_polarSphere (k : ℝ) (v : 𝔼 n) :
    sphereProj n (polarSphere k (sphereE0 n) (sphereIota n) v) =
      (Real.sin (√k * ‖v‖) / (√k * ‖v‖)) • v := by
  rw [polarSphere, map_add, map_smul, map_smul, sphereProj_sphereE0, sphereProj_sphereIota]
  simp

/-- Left inverse: `Ψ⁻¹ (Ψ v) = v` for `‖v‖ < π/√k`. -/
theorem polarSphereInv_polarSphere (hk : 0 < k) {v : 𝔼 n} (hv : ‖v‖ < π / √k) :
    polarSphereInv n k (polarSphere k (sphereE0 n) (sphereIota n) v) = v := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  by_cases h0 : v = 0
  · subst h0
    simp [polarSphereInv, sphereProj_polarSphere]
  have hr : 0 < ‖v‖ := norm_pos_iff.2 h0
  have hθ : √k * ‖v‖ < π := by rwa [lt_div_iff₀ hs, mul_comm] at hv
  have hθ0 : 0 < √k * ‖v‖ := by positivity
  have hsin : 0 < Real.sin (√k * ‖v‖) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ
  have hn : ‖sphereProj n (polarSphere k (sphereE0 n) (sphereIota n) v)‖ =
      Real.sin (√k * ‖v‖) / √k := by
    rw [sphereProj_polarSphere, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < Real.sin (√k * ‖v‖) / (√k * ‖v‖))]
    field_simp
  have hi : ⟪sphereE0 n, polarSphere k (sphereE0 n) (sphereIota n) v⟫ =
      Real.cos (√k * ‖v‖) / √k :=
    inner_e₀_polarSphere (norm_sphereE0 n) (inner_sphereE0_sphereIota n) v
  have hac : Real.arccos (√k * (Real.cos (√k * ‖v‖) / √k)) = √k * ‖v‖ := by
    rw [mul_div_cancel₀ _ hs.ne']
    exact Real.arccos_cos hθ0.le hθ.le
  rw [polarSphereInv, hi, hn, hac, sphereProj_polarSphere, smul_smul]
  have : √k * ‖v‖ / (√k * (Real.sin (√k * ‖v‖) / √k)) *
      (Real.sin (√k * ‖v‖) / (√k * ‖v‖)) = 1 := by
    field_simp
  rw [this, one_smul]

/-- For `y` on the sphere of radius `1/√k`: `k ⟪e₀,y⟫² + k ‖π₀ y‖² = 1`. -/
theorem sphere_coord_sq (hk : 0 < k) {y : 𝔼 (n + 1)} (hy : ‖y‖ = 1 / √k) :
    k * ⟪sphereE0 n, y⟫ ^ 2 + k * ‖sphereProj n y‖ ^ 2 = 1 := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have h := norm_sq_sphere_decomp n y
  rw [hy, div_pow, Real.sq_sqrt hk.le] at h
  field_simp at h
  linarith

/-- On the sphere, `π₀ y = 0` iff `y = ±N`; away from `±N` we are in the smooth domain. -/
theorem mem_smoothDomain_of_sphere (hk : 0 < k) {y : 𝔼 (n + 1)} (hy : ‖y‖ = 1 / √k)
    (hN : y ≠ (1 / √k) • sphereE0 n) (hS : y ≠ -((1 / √k) • sphereE0 n)) :
    sphereProj n y ≠ 0 ∧ |√k * ⟪sphereE0 n, y⟫| < 1 := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have h := sphere_coord_sq hk hy
  have hw : sphereProj n y ≠ 0 := by
    intro hw
    rw [hw, norm_zero] at h
    have hc : (√k * ⟪sphereE0 n, y⟫) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hk.le]; linarith
    have hc' : ⟪sphereE0 n, y⟫ = 1 / √k ∨ ⟪sphereE0 n, y⟫ = -(1 / √k) := by
      have hm : (√k * ⟪sphereE0 n, y⟫ - 1) * (√k * ⟪sphereE0 n, y⟫ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 hm with h1 | h1
      · left; field_simp; linarith
      · right; field_simp; linarith
    have hdec := sphere_decomp n y
    rw [hw, map_zero, add_zero] at hdec
    rcases hc' with h1 | h1
    · exact hN (by rw [hdec, h1])
    · exact hS (by rw [hdec, h1]; simp)
  refine ⟨hw, ?_⟩
  have hpos : 0 < ‖sphereProj n y‖ := norm_pos_iff.2 hw
  rw [abs_lt]
  have : (√k * ⟪sphereE0 n, y⟫) ^ 2 < 1 := by
    rw [mul_pow, Real.sq_sqrt hk.le]; nlinarith
  constructor <;> nlinarith [sq_nonneg (√k * ⟪sphereE0 n, y⟫ + 1), sq_nonneg (√k * ⟪sphereE0 n, y⟫ - 1)]

/-- Norm of the inverse chart on the sphere: `‖Ψ⁻¹ y‖ < π/√k` (it is `0` at `±N`). -/
theorem norm_polarSphereInv_lt (hk : 0 < k) {y : 𝔼 (n + 1)} (hy : ‖y‖ = 1 / √k) :
    ‖polarSphereInv n k y‖ < π / √k := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  by_cases hw : sphereProj n y = 0
  · simp [polarSphereInv, hw]; positivity
  have hpos : 0 < ‖sphereProj n y‖ := norm_pos_iff.2 hw
  have h := sphere_coord_sq hk hy
  have hlt : -1 < √k * ⟪sphereE0 n, y⟫ := by
    have : (√k * ⟪sphereE0 n, y⟫) ^ 2 < 1 := by
      rw [mul_pow, Real.sq_sqrt hk.le]; nlinarith
    nlinarith [sq_nonneg (√k * ⟪sphereE0 n, y⟫ + 1)]
  rw [polarSphereInv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.arccos_nonneg _) (by positivity))]
  have : Real.arccos (√k * ⟪sphereE0 n, y⟫) / (√k * ‖sphereProj n y‖) * ‖sphereProj n y‖ =
      Real.arccos (√k * ⟪sphereE0 n, y⟫) / √k := by
    field_simp
  rw [this]
  exact div_lt_div_of_pos_right (Real.arccos_lt_pi.2 hlt) hs

/-- Right inverse: `Ψ (Ψ⁻¹ y) = y` for `y` on the sphere, `y ≠ S`. -/
theorem polarSphere_polarSphereInv (hk : 0 < k) {y : 𝔼 (n + 1)} (hy : ‖y‖ = 1 / √k)
    (hS : y ≠ -((1 / √k) • sphereE0 n)) :
    polarSphere k (sphereE0 n) (sphereIota n) (polarSphereInv n k y) = y := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have hdec := sphere_decomp n y
  by_cases hw : sphereProj n y = 0
  · have hinv : polarSphereInv n k y = 0 := by simp [polarSphereInv, hw]
    rw [hinv, polarSphere_zero]
    rw [hw, map_zero, add_zero] at hdec
    have h := sphere_coord_sq hk hy
    rw [hw, norm_zero] at h
    have hm : (√k * ⟪sphereE0 n, y⟫ - 1) * (√k * ⟪sphereE0 n, y⟫ + 1) = 0 := by
      have := Real.sq_sqrt hk.le
      nlinarith
    rcases mul_eq_zero.1 hm with h1 | h1
    · have hc : ⟪sphereE0 n, y⟫ = 1 / √k := by
        rw [eq_div_iff hs.ne']; linarith
      exact (hdec.trans (by rw [hc])).symm
    · exfalso
      have hc : ⟪sphereE0 n, y⟫ = -(1 / √k) := by
        field_simp; linarith
      exact hS (hdec.trans (by rw [hc, neg_smul]))
  have hpos : 0 < ‖sphereProj n y‖ := norm_pos_iff.2 hw
  have h := sphere_coord_sq hk hy
  set c0 := ⟪sphereE0 n, y⟫ with hc0
  set w := sphereProj n y with hwdef
  set x := √k * c0 with hx
  have hx2 : x ^ 2 = 1 - k * ‖w‖ ^ 2 := by
    rw [hx, mul_pow, Real.sq_sqrt hk.le]; linarith
  have hlt : x ^ 2 < 1 := by rw [hx2]; nlinarith [mul_pos hk (pow_pos hpos 2)]
  have hx1 : -1 < x := by nlinarith [sq_nonneg (x + 1)]
  have hx1' : x < 1 := by nlinarith [sq_nonneg (x - 1)]
  set θ := Real.arccos x with hθ
  have hθ0 : 0 < θ := Real.arccos_pos.2 hx1'
  have hcos : Real.cos θ = x := Real.cos_arccos hx1.le hx1'.le
  have hsin : Real.sin θ = √k * ‖w‖ := by
    rw [hθ, Real.sin_arccos, hx2]
    have : 1 - (1 - k * ‖w‖ ^ 2) = (√k * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hk.le]; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hnorm : ‖(θ / (√k * ‖w‖)) • w‖ = θ / √k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hinv : polarSphereInv n k y = (θ / (√k * ‖w‖)) • w := rfl
  have e1 : √k * (θ / √k) = θ := by field_simp
  rw [hinv, polarSphere, hnorm, e1, hcos, hsin]
  have e2 : √k * ‖w‖ / θ = (θ / (√k * ‖w‖))⁻¹ := by field_simp
  conv_rhs => rw [hdec]
  have e3 : x / √k = c0 := by rw [hx]; field_simp
  rw [e3, map_smul, smul_smul]
  have e4 : √k * ‖w‖ / θ * (θ / (√k * ‖w‖)) = 1 := by field_simp
  rw [e4, one_smul]

/-- `Ψ` is injective on the open ball of radius `π/√k`. -/
theorem injOn_polarSphere (hk : 0 < k) :
    InjOn (polarSphere k (sphereE0 n) (sphereIota n)) (ball (0 : 𝔼 n) (π / √k)) := by
  intro u hu v hv h
  rw [mem_ball_zero_iff] at hu hv
  rw [← polarSphereInv_polarSphere hk hu, h, polarSphereInv_polarSphere hk hv]

/-- `Ψ` maps the open ball of radius `π/√k` onto the sphere minus the south pole. -/
theorem image_polarSphere_ball (hk : 0 < k) :
    polarSphere k (sphereE0 n) (sphereIota n) '' ball (0 : 𝔼 n) (π / √k) =
      sphere (0 : 𝔼 (n + 1)) (1 / √k) \ {-((1 / √k) • sphereE0 n)} := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      exact norm_polarSphere hk (norm_sphereE0 n) (inner_sphereE0_sphereIota n) v
    · intro hS
      have hS' := congrArg (fun z ↦ ⟪sphereE0 n, z⟫) (Set.mem_singleton_iff.1 hS)
      simp only [inner_e₀_polarSphere (norm_sphereE0 n) (inner_sphereE0_sphereIota n),
        inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_sphereE0] at hS'
      have hθ : √k * ‖v‖ < π := by rwa [lt_div_iff₀ hs, mul_comm] at hv
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (x := √k * ‖v‖) (y := π)
        (by positivity) le_rfl hθ
      rw [Real.cos_pi] at hlt
      have : Real.cos (√k * ‖v‖) = -1 := by
        field_simp at hS'; linarith
      linarith
  · rintro ⟨hy, hS⟩
    rw [mem_sphere_zero_iff_norm] at hy
    exact ⟨polarSphereInv n k y, mem_ball_zero_iff.2 (norm_polarSphereInv_lt hk hy),
      polarSphere_polarSphereInv hk hy hS⟩

/-- **Smoothness of the inverse chart** on the open set `{π₀ y ≠ 0, |√k ⟪e₀, y⟫| < 1}`. -/
theorem contDiffOn_polarSphereInv (hk : 0 < k) :
    ContDiffOn ℝ ∞ (polarSphereInv n k)
      {y : 𝔼 (n + 1) | sphereProj n y ≠ 0 ∧ |√k * ⟪sphereE0 n, y⟫| < 1} := by
  intro y hy
  obtain ⟨hw, hlt⟩ := hy
  rw [abs_lt] at hlt
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 : ContDiffAt ℝ ∞ (fun y : 𝔼 (n + 1) ↦ √k * ⟪sphereE0 n, y⟫) y :=
    contDiffAt_const.mul (innerSL ℝ (sphereE0 n)).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y : 𝔼 (n + 1) ↦ Real.arccos (√k * ⟪sphereE0 n, y⟫)) y :=
    ContDiffAt.comp (g := Real.arccos) y (Real.contDiffAt_arccos hlt.1.ne' hlt.2.ne) h1
  have h3 : ContDiffAt ℝ ∞ (fun y : 𝔼 (n + 1) ↦ ‖sphereProj n y‖) y :=
    (contDiffAt_norm ℝ hw).comp y (sphereProj n).contDiff.contDiffAt
  have h4 : ContDiffAt ℝ ∞ (fun y : 𝔼 (n + 1) ↦ sphereProj n y) y :=
    (sphereProj n).contDiff.contDiffAt
  have h5 : ContDiffAt ℝ ∞ (fun y : 𝔼 (n + 1) ↦ √k * ‖sphereProj n y‖) y :=
    contDiffAt_const.mul h3
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have : 0 < ‖sphereProj n y‖ := norm_pos_iff.2 hw
  exact (h2.div h5 (by positivity)).smul h4

end Inverse

end RicciGeometry
