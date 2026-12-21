module

public import RicciGeometry.Comparison.PolarPerimeterAllK
public import RicciGeometry.BV.CoareaPointwise

/-!
# The radial profile of the calibration argument for Theorem 8.5

For `0 < 2η < r` the radial test profile is `h(τ) = θ(τ) / S(τ)` with `S = modelArea (m+1) κ` and
`θ(τ) = ramp η (r - 2η) τ - ramp η r τ` (`0` below `r - 2η`, `1` on `[r - η, r]`, `0` above `r + η`).
To make `h` globally Lipschitz, `1 / S` is evaluated at the clamp of `τ` to `[r - 2η, r + η]`.

* `calibH`: the profile; `calibH_nonneg`, `calibH_le`, `calibH_eq_zero`: bounds and support;
* `lipschitzWith_calibH`: `calibH` is Lipschitz (for `sn κ > 0` on the window);
* `calibH_hasDerivAt`: off the four kinks `r - 2η, r - η, r, r + η`, `calibH` is differentiable and
  `h' + m (cs/sn) h = (rise - fall) / S`, where `rise`/`fall` are `η⁻¹` times the indicators of
  `(r - 2η, r - η)` and `(r, r + η)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal Real

namespace RicciGeometry

open IntermediateCurvature

/-- Derivative of the ramp away from its two kinks. -/
theorem hasDerivAt_ramp {ε t s : ℝ} (hε : 0 < ε) (h1 : s ≠ t) (h2 : s ≠ t + ε) :
    HasDerivAt (ramp ε t) (if t < s ∧ s < t + ε then ε⁻¹ else 0) s := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have : ¬ (t < s ∧ s < t + ε) := fun h' ↦ by linarith [h'.1]
    rw [if_neg this]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    exact ramp_eq_zero (le_of_lt hz) hε
  · rcases lt_or_gt_of_ne h2 with h' | h'
    · rw [if_pos ⟨h, h'⟩]
      have hd : HasDerivAt (fun z : ℝ ↦ (z - t) / ε) ε⁻¹ s := by
        simpa [div_eq_inv_mul] using ((hasDerivAt_id s).sub_const t).const_mul ε⁻¹
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h h'] with z hz
      exact ramp_eq_of_mem hz.1 hz.2 hε
    · have : ¬ (t < s ∧ s < t + ε) := fun h'' ↦ by linarith [h''.2]
      rw [if_neg this]
      refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h'] with z hz
      exact ramp_eq_one (le_of_lt hz) hε

/-- The cutoff profile `θ`: `0` for `τ ≤ r - 2η`, rising on `[r - 2η, r - η]`, `1` on `[r - η, r]`,
falling on `[r, r + η]`, `0` for `τ ≥ r + η`. -/
def calibTheta (r η τ : ℝ) : ℝ := ramp η (r - 2 * η) τ - ramp η r τ

/-- The clamped inverse model area. -/
def calibW (m : ℕ) (κ a b τ : ℝ) : ℝ := (modelArea (m + 1) κ (max a (min τ b)))⁻¹

/-- The radial profile `h = θ / S` (with `1 / S` evaluated at the clamp to `[r - 2η, r + η]`). -/
def calibH (m : ℕ) (κ r η τ : ℝ) : ℝ := calibTheta r η τ * calibW m κ (r - 2 * η) (r + η) τ

/-- `η⁻¹` on `(r - 2η, r - η)`. -/
def calibRise (r η τ : ℝ) : ℝ := (Ioo (r - 2 * η) (r - η)).indicator (fun _ ↦ η⁻¹) τ

/-- `η⁻¹` on `(r, r + η)`. -/
def calibFall (r η τ : ℝ) : ℝ := (Ioo r (r + η)).indicator (fun _ ↦ η⁻¹) τ

section Theta

variable {r η : ℝ}

theorem calibTheta_nonneg (hη : 0 < η) (τ : ℝ) : 0 ≤ calibTheta r η τ := by
  unfold calibTheta ramp
  have h1 : (τ - (r - 2 * η)) / η ≥ (τ - r) / η := by
    apply div_le_div_of_nonneg_right _ hη.le; linarith
  have := min_le_min_right (1 : ℝ) (max_le_max_right (0 : ℝ) h1)
  linarith

theorem calibTheta_le_one (hη : 0 < η) (τ : ℝ) : calibTheta r η τ ≤ 1 := by
  unfold calibTheta
  linarith [ramp_le_one η (r - 2 * η) τ, ramp_nonneg η r τ]

theorem calibTheta_eq_zero_of_le (hη : 0 < η) {τ : ℝ} (h : τ ≤ r - 2 * η) :
    calibTheta r η τ = 0 := by
  unfold calibTheta
  rw [ramp_eq_zero h hη, ramp_eq_zero (by linarith) hη]; simp

theorem calibTheta_eq_zero_of_ge (hη : 0 < η) {τ : ℝ} (h : r + η ≤ τ) :
    calibTheta r η τ = 0 := by
  unfold calibTheta
  rw [ramp_eq_one (by linarith) hη, ramp_eq_one h hη]; simp

theorem lipschitzWith_calibTheta (hη : 0 < η) :
    LipschitzWith (Real.toNNReal η⁻¹ + Real.toNNReal η⁻¹) (calibTheta r η) :=
  (lipschitzWith_ramp hη _).sub (lipschitzWith_ramp hη _)

end Theta

section Profile

variable {m : ℕ} {κ r η : ℝ}

/-- The derivative of the model area. -/
theorem hasDerivAt_modelArea' (κ τ : ℝ) :
    HasDerivAt (modelArea (m + 1) κ)
      (sphereArea (m + 1) * ((m : ℝ) * sn κ τ ^ (m - 1) * cs κ τ)) τ := by
  have h := ((hasDerivAt_sn κ τ).pow m).const_mul (sphereArea (m + 1))
  unfold modelArea
  simpa using h

theorem modelArea_pos_of_sn_pos {κ τ : ℝ} (h : 0 < sn κ τ) :
    0 < modelArea (m + 1) κ τ :=
  mul_pos (sphereArea_pos (Nat.add_one_pos m)) (by simpa using pow_pos h m)

theorem continuous_modelAreaDeriv (m : ℕ) (κ : ℝ) :
    Continuous fun τ ↦ sphereArea (m + 1) * ((m : ℝ) * sn κ τ ^ (m - 1) * cs κ τ) := by
  have := continuous_sn κ
  have := continuous_cs κ
  fun_prop

theorem calibW_eq_of_mem {a b τ : ℝ} (hτ : τ ∈ Icc a b) :
    calibW m κ a b τ = (modelArea (m + 1) κ τ)⁻¹ := by
  have : max a (min τ b) = τ := by
    rw [min_eq_left hτ.2, max_eq_right hτ.1]
  simp [calibW, this]

theorem clamp_mem {a b : ℝ} (hab : a ≤ b) (τ : ℝ) : max a (min τ b) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem calibW_pos {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ τ ∈ Icc a b, 0 < modelArea (m + 1) κ τ) (τ : ℝ) : 0 < calibW m κ a b τ :=
  inv_pos.2 (hS _ (clamp_mem hab τ))

theorem calibW_le {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hS : ∀ τ ∈ Icc a b, c ≤ modelArea (m + 1) κ τ) (τ : ℝ) : calibW m κ a b τ ≤ c⁻¹ :=
  inv_anti₀ hc (hS _ (clamp_mem hab τ))

theorem lipschitzWith_calibW {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ τ ∈ Icc a b, 0 < modelArea (m + 1) κ τ) :
    ∃ K : ℝ≥0, LipschitzWith K (calibW m κ a b) := by
  set S' : ℝ → ℝ := fun τ ↦ sphereArea (m + 1) * ((m : ℝ) * sn κ τ ^ (m - 1) * cs κ τ) with hS'
  set f' : ℝ → ℝ := fun τ ↦ -(S' τ) / (modelArea (m + 1) κ τ) ^ 2 with hf'
  have hcont : ContinuousOn f' (Icc a b) := by
    refine ((continuous_modelAreaDeriv m κ).neg.continuousOn).div
      (((continuous_modelArea (m + 1) κ).pow 2).continuousOn) fun τ hτ ↦ ?_
    exact (pow_pos (hS τ hτ) 2).ne'
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hlip : LipschitzOnWith (Real.toNNReal C) (fun τ ↦ (modelArea (m + 1) κ τ)⁻¹) (Icc a b) := by
    refine (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := f')
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have h1 := hasDerivAt_modelArea' (m := m) κ x
      have h2 := h1.inv (hS x hx).ne'
      exact h2.hasDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
      exact (hC x hx).trans (le_max_left _ _)
  have hcl : LipschitzWith 1 (fun τ : ℝ ↦ max a (min τ b)) := by
    have h := ((LipschitzWith.id (α := ℝ)).min_const b).max_const a
    have e : (fun τ : ℝ ↦ max a (min τ b)) = fun τ ↦ max (min τ b) a :=
      funext fun τ ↦ max_comm _ _
    rw [e]; simpa using h
  have := hlip.comp (hcl.lipschitzOnWith (s := univ)) (fun τ _ ↦ clamp_mem hab τ)
  refine ⟨Real.toNNReal C * 1, ?_⟩
  rw [← lipschitzOnWith_univ]
  exact this

theorem calibW_bound {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ τ ∈ Icc a b, 0 < modelArea (m + 1) κ τ) :
    ∃ B : ℝ, ∀ τ, |calibW m κ a b τ| ≤ B := by
  have hc : ContinuousOn (fun τ ↦ (modelArea (m + 1) κ τ)⁻¹) (Icc a b) :=
    ((continuous_modelArea (m + 1) κ).continuousOn).inv₀ fun τ hτ ↦ (hS τ hτ).ne'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨B, fun τ ↦ ?_⟩
  have := hB _ (clamp_mem hab τ)
  simpa [calibW, Real.norm_eq_abs] using this

theorem calibH_eq_zero_of_le (hη : 0 < η) {τ : ℝ} (h : τ ≤ r - 2 * η) :
    calibH m κ r η τ = 0 := by
  simp [calibH, calibTheta_eq_zero_of_le hη h]

theorem calibH_eq_zero_of_ge (hη : 0 < η) {τ : ℝ} (h : r + η ≤ τ) :
    calibH m κ r η τ = 0 := by
  simp [calibH, calibTheta_eq_zero_of_ge hη h]

theorem calibH_nonneg (hη : 0 < η) (hη2 : 2 * η < r)
    (hS : ∀ τ ∈ Icc (r - 2 * η) (r + η), 0 < modelArea (m + 1) κ τ) (τ : ℝ) :
    0 ≤ calibH m κ r η τ :=
  mul_nonneg (calibTheta_nonneg hη τ) (calibW_pos (by linarith) hS τ).le

theorem calibH_le {c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hS : ∀ τ ∈ Icc (r - 2 * η) (r + η), c ≤ modelArea (m + 1) κ τ) (τ : ℝ) :
    calibH m κ r η τ ≤ c⁻¹ := by
  have h1 := calibW_le (by linarith : r - 2 * η ≤ r + η) hc hS τ
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hW : 0 ≤ calibW m κ (r - 2 * η) (r + η) τ := by
    unfold calibW
    exact inv_nonneg.2 ((hc.le.trans (hS _ (clamp_mem (by linarith) τ))))
  unfold calibH
  calc calibTheta r η τ * calibW m κ (r - 2 * η) (r + η) τ
      ≤ 1 * c⁻¹ := mul_le_mul (calibTheta_le_one hη τ) h1 hW zero_le_one
    _ = c⁻¹ := one_mul _

theorem lipschitzWith_calibH (hη : 0 < η) (hη2 : 2 * η < r)
    (hS : ∀ τ ∈ Icc (r - 2 * η) (r + η), 0 < modelArea (m + 1) κ τ) :
    ∃ K : ℝ≥0, LipschitzWith K (calibH m κ r η) := by
  have hab : r - 2 * η ≤ r + η := by linarith
  obtain ⟨KW, hKW⟩ := lipschitzWith_calibW (m := m) (κ := κ) hab hS
  obtain ⟨B, hB⟩ := calibW_bound (m := m) (κ := κ) hab hS
  refine ⟨KW + Real.toNNReal B * (Real.toNNReal η⁻¹ + Real.toNNReal η⁻¹), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 := hKW.dist_le_mul x y
  have h2 := (lipschitzWith_calibTheta (r := r) hη).dist_le_mul x y
  have hθx : |calibTheta r η x| ≤ 1 := by
    rw [abs_of_nonneg (calibTheta_nonneg hη x)]; exact calibTheta_le_one hη x
  have hBy := hB y
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hBy
  have hη' : ((Real.toNNReal η⁻¹ : ℝ≥0) : ℝ) = η⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hη.le)
  simp only [Real.dist_eq, NNReal.coe_add, hη'] at h1 h2 ⊢
  set Wx := calibW m κ (r - 2 * η) (r + η) x
  set Wy := calibW m κ (r - 2 * η) (r + η) y
  set θx := calibTheta r η x
  set θy := calibTheta r η y
  unfold calibH
  have e : θx * Wx - θy * Wy = θx * (Wx - Wy) + Wy * (θx - θy) := by ring
  have hd0 : 0 ≤ |x - y| := abs_nonneg _
  calc |θx * Wx - θy * Wy| ≤ |θx| * |Wx - Wy| + |Wy| * |θx - θy| := by
        rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ 1 * (KW * |x - y|) + B * ((η⁻¹ + η⁻¹) * |x - y|) :=
        add_le_add (mul_le_mul hθx h1 (abs_nonneg _) zero_le_one)
          (mul_le_mul hBy h2 (abs_nonneg _) hB0)
    _ = _ := by
        simp only [NNReal.coe_add, NNReal.coe_mul, hη', Real.coe_toNNReal _ hB0]; ring

theorem calibH_hasDerivAt (hη : 0 < η)
    (hsn : ∀ τ ∈ Icc (r - 2 * η) (r + η), 0 < sn κ τ) {τ : ℝ} (h1 : τ ≠ r - 2 * η)
    (h2 : τ ≠ r - η) (h3 : τ ≠ r) (h4 : τ ≠ r + η) :
    ∃ D : ℝ, HasDerivAt (calibH m κ r η) D τ ∧
      D + (m : ℝ) * (cs κ τ / sn κ τ) * calibH m κ r η τ =
        (calibRise r η τ - calibFall r η τ) * calibW m κ (r - 2 * η) (r + η) τ := by
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · refine ⟨0, (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Iio_mem_nhds hlt] with z hz
      exact calibH_eq_zero_of_le hη (le_of_lt hz)
    · have hr : calibRise r η τ = 0 := by
        simp [calibRise, Set.indicator_of_notMem, not_lt.2 hlt.le]
      have hf : calibFall r η τ = 0 := by
        simp only [calibFall]
        exact Set.indicator_of_notMem (fun h ↦ by linarith [h.1]) _
      rw [calibH_eq_zero_of_le hη hlt.le, hr, hf]; simp
  rcases lt_or_gt_of_ne h4 with hlt' | hgt'
  swap
  · refine ⟨0, (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Ioi_mem_nhds hgt'] with z hz
      exact calibH_eq_zero_of_ge hη (le_of_lt hz)
    · have hr : calibRise r η τ = 0 := by
        simp only [calibRise]
        exact Set.indicator_of_notMem (fun h ↦ by linarith [h.2]) _
      have hf : calibFall r η τ = 0 := by
        simp only [calibFall]
        exact Set.indicator_of_notMem (fun h ↦ by linarith [h.2]) _
      rw [calibH_eq_zero_of_ge hη hgt'.le, hr, hf]; simp
  -- `τ ∈ (r - 2η, r + η)`
  have hτI : τ ∈ Icc (r - 2 * η) (r + η) := ⟨hgt.le, hlt'.le⟩
  have hsnτ := hsn τ hτI
  -- derivative of `θ`
  have e1 : r - 2 * η + η = r - η := by ring
  have hr1 := hasDerivAt_ramp (ε := η) (t := r - 2 * η) (s := τ) hη h1 (by rw [e1]; exact h2)
  have hr2 := hasDerivAt_ramp (ε := η) (t := r) (s := τ) hη h3 h4
  rw [e1] at hr1
  have hθ := hr1.sub hr2
  have hθ' : HasDerivAt (calibTheta r η)
      (calibRise r η τ - calibFall r η τ) τ := by
    have : calibRise r η τ - calibFall r η τ =
        (if r - 2 * η < τ ∧ τ < r - η then η⁻¹ else 0) -
          (if r < τ ∧ τ < r + η then η⁻¹ else 0) := by
      simp [calibRise, calibFall, Set.indicator_apply, mem_Ioo]
    rw [this]
    exact hθ
  have hSc : ∀ z, modelArea (0 + 1) κ z = sphereArea (0 + 1) := fun z ↦ by simp [modelArea]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hWd : HasDerivAt (calibW 0 κ (r - 2 * η) (r + η)) 0 τ := by
      refine (hasDerivAt_const τ ((sphereArea (0 + 1))⁻¹)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt'] with z hz
      rw [calibW_eq_of_mem (Ioo_subset_Icc_self hz), hSc]
    refine ⟨_, hθ'.mul hWd, ?_⟩
    have hWτ : calibW 0 κ (r - 2 * η) (r + η) τ = (modelArea (0 + 1) κ τ)⁻¹ :=
      calibW_eq_of_mem hτI
    unfold calibH
    rw [hWτ, hSc]
    simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  set c0 := sphereArea (k + 1 + 1) with hc0
  have hc0p : 0 < c0 := sphereArea_pos (Nat.add_one_pos _)
  have hSτ : modelArea (k.succ + 1) κ τ = c0 * sn κ τ ^ (k + 1) := by
    simp [modelArea, hc0]
  have hSpos : 0 < modelArea (k.succ + 1) κ τ := by rw [hSτ]; positivity
  -- derivative of `W`
  have hWd : HasDerivAt (calibW k.succ κ (r - 2 * η) (r + η))
      (-(sphereArea (k.succ + 1) * ((k.succ : ℝ) * sn κ τ ^ (k.succ - 1) * cs κ τ)) /
        (modelArea (k.succ + 1) κ τ) ^ 2) τ := by
    have h := (hasDerivAt_modelArea' (m := k.succ) κ τ).inv hSpos.ne'
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hgt hlt'] with z hz
    exact calibW_eq_of_mem (Ioo_subset_Icc_self hz)
  refine ⟨_, hθ'.mul hWd, ?_⟩
  have hWτ : calibW k.succ κ (r - 2 * η) (r + η) τ = (modelArea (k.succ + 1) κ τ)⁻¹ :=
    calibW_eq_of_mem hτI
  unfold calibH
  rw [hWτ, hSτ]
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  field_simp
  ring

end Profile

end RicciGeometry
