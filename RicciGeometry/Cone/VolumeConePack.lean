module

public import RicciGeometry.Cone.VolumeConeBlowup

/-!
# Grid packings of Euclidean balls and a model-volume ratio bound

Supporting infrastructure for the converse part of Theorem 16.18 (p. 100; dimension count in `VolumeConeDim.lean`):

* `exists_finset_packing_euclideanSpace` — `≥ (1/(4rk))ᵏ` points of `B̄_1(0) ⊂ ℝᵏ` at mutual
  distance `≥ 4r`;
* `volModel_neg_one_div_le` — `V(n, −1, a)/V(n, −1, b) ≤ cosh(a)ⁿ⁻¹ (a/b)ⁿ`.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Grid packing of `B̄_1(0) ⊂ ℝᵏ`**: for `k ≥ 1` and `r > 0` there are at least
`(1/(4rk))ᵏ` points of norm `≤ 1` at mutual distance `≥ 4r`. -/
theorem exists_finset_packing_euclideanSpace {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    ∃ P : Finset (𝔼 k), (1 / (4 * r * k)) ^ k ≤ (P.card : ℝ) ∧ (∀ y ∈ P, ‖y‖ ≤ 1) ∧
      ∀ y ∈ P, ∀ y' ∈ P, y ≠ y' → 4 * r ≤ ‖y - y'‖ := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set m : ℕ := ⌊1 / (4 * r * k)⌋₊ with hm
  have hmle : (m : ℝ) ≤ 1 / (4 * r * k) := Nat.floor_le (by positivity)
  have hmlt : 1 / (4 * r * k) < m + 1 := Nat.lt_floor_add_one _
  let G : (Fin k → Fin (m + 1)) → 𝔼 k :=
    fun v ↦ (WithLp.equiv 2 (Fin k → ℝ)).symm (fun j ↦ 4 * r * ((v j : ℕ) : ℝ))
  have hGj : ∀ v j, G v j = 4 * r * ((v j : ℕ) : ℝ) := fun _ _ ↦ rfl
  have hGinj : Function.Injective G := by
    intro v w h
    funext j
    have := congrArg (fun x : 𝔼 k ↦ x j) h
    simp only [hGj] at this
    have h4 : (4 * r) ≠ 0 := by positivity
    have := mul_left_cancel₀ h4 this
    exact Fin.ext (by exact_mod_cast this)
  refine ⟨Finset.univ.image G, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hGinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hmlt.le k
  · intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    rw [EuclideanSpace.norm_eq]
    have hc : ∀ j, ‖G v j‖ ^ 2 ≤ (4 * r * m) ^ 2 := by
      intro j
      rw [hGj, Real.norm_eq_abs, sq_abs]
      have h1 : ((v j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (v j).2
      have h0 : (0 : ℝ) ≤ ((v j : ℕ) : ℝ) := Nat.cast_nonneg _
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hsum : ∑ j, ‖G v j‖ ^ 2 ≤ (k * (4 * r * m)) ^ 2 := by
      calc ∑ j, ‖G v j‖ ^ 2 ≤ ∑ _j : Fin k, (4 * r * m) ^ 2 := Finset.sum_le_sum fun j _ ↦ hc j
        _ = k * (4 * r * m) ^ 2 := by simp
        _ ≤ (k * (4 * r * m)) ^ 2 := by
          calc (k : ℝ) * (4 * r * m) ^ 2 ≤ (k : ℝ) ^ 2 * (4 * r * m) ^ 2 :=
                mul_le_mul_of_nonneg_right (le_self_pow₀ hk1 two_ne_zero) (sq_nonneg _)
            _ = _ := by ring
    have hb : k * (4 * r * m) ≤ 1 := by
      have : (m : ℝ) * (4 * r * k) ≤ 1 := by
        rwa [le_div_iff₀ (by positivity)] at hmle
      nlinarith
    calc √(∑ j, ‖G v j‖ ^ 2) ≤ √((k * (4 * r * m)) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = k * (4 * r * m) := Real.sqrt_sq (by positivity)
      _ ≤ 1 := hb
  · intro y hy y' hy' hne
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy'
    have hvw : v ≠ w := fun h ↦ hne (by rw [h])
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hvw
    have hj' : ((v j : ℕ) : ℝ) ≠ ((w j : ℕ) : ℝ) := by
      intro h; exact hj (Fin.ext (by exact_mod_cast h))
    have hint : 1 ≤ |((v j : ℕ) : ℝ) - ((w j : ℕ) : ℝ)| := by
      have : ((v j : ℕ) : ℤ) ≠ ((w j : ℕ) : ℤ) := by exact_mod_cast hj'
      have h1 : (1 : ℤ) ≤ |((v j : ℕ) : ℤ) - ((w j : ℕ) : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.2 this)
      have : ((|((v j : ℕ) : ℤ) - ((w j : ℕ) : ℤ)| : ℤ) : ℝ) =
          |((v j : ℕ) : ℝ) - ((w j : ℕ) : ℝ)| := by push_cast; rfl
      rw [← this]; exact_mod_cast h1
    calc 4 * r ≤ 4 * r * |((v j : ℕ) : ℝ) - ((w j : ℕ) : ℝ)| := by nlinarith
      _ = ‖(G v - G w) j‖ := by
        rw [Real.norm_eq_abs, show (G v - G w) j = G v j - G w j from rfl, hGj, hGj, ← mul_sub,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * r)]
      _ ≤ ‖G v - G w‖ := PiLp.norm_apply_le _ j

/-- `V(n, −1, a)/V(n, −1, b) ≤ cosh(a)ⁿ⁻¹ (a/b)ⁿ` for `a, b > 0`. -/
theorem volModel_neg_one_div_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volModel n (-1) a / volModel n (-1) b ≤ Real.cosh a ^ (n - 1) * (a / b) ^ n := by
  have hn0 : 0 < n := hn
  have hA : 0 < sphereArea n := sphereArea_pos hn0
  have h1 : volModel n (-1) a ≤ Real.cosh √(a ^ 2) ^ (n - 1) * volModel n 0 a :=
    volModel_le_mul_volModel_zero (by norm_num) ha.le (by linarith)
  rw [Real.sqrt_sq ha.le] at h1
  have h2 : volModel n 0 b ≤ volModel n (-1) b := volModel_zero_le hn0 (by norm_num) hb.le
  rw [volModel_zero_curv hn0] at h1 h2
  have hVb : 0 < volModel n (-1) b := volModel_pos hn0 (by norm_num) hb
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_le_iff₀ hVb]
  calc volModel n (-1) a ≤ Real.cosh a ^ (n - 1) * (sphereArea n * a ^ n / n) := h1
    _ = Real.cosh a ^ (n - 1) * (a / b) ^ n * (sphereArea n * b ^ n / n) := by
        rw [div_pow]; field_simp
    _ ≤ Real.cosh a ^ (n - 1) * (a / b) ^ n * volModel n (-1) b :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

end RicciGeometry
