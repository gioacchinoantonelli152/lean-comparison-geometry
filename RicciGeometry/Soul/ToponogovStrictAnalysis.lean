module

public import RicciGeometry.Soul.Toponogov

/-!
# One-variable lemmas for the strict hinge

* `exists_second_order_bound` -- a `C²` function lies below its second-order Taylor polynomial
  with any slightly larger second coefficient, near `0` on the right;
* `concaveOn_lt_of_strict_support` -- strict supergradient inequality for a concave function
  below a function with a strictly improved tangent line;
* `exists_strict_g_bound` -- the strict second-order bound for `(β + u(s))² − s²`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace RicciGeometry

/-- Second-order upper bound for a `C²` function from the value of `u''(0)`. -/
theorem exists_second_order_bound {u : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hcd : ContDiffOn ℝ 2 u (Ioo (-ε) ε)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ s ∈ Ioo (0 : ℝ) ε',
      u s ≤ u 0 + deriv u 0 * s + (deriv (deriv u) 0 / 2 + δ) * s ^ 2 := by
  have hmem : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hcdAt : ContDiffAt ℝ 2 u 0 := hcd.contDiffAt hmem
  have hdiff : ∀ s ∈ Ioo (-ε) ε, HasDerivAt u (deriv u s) s := fun s hs ↦
    ((hcd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
  have hdd : HasDerivAt (deriv u) (deriv (deriv u) 0) 0 :=
    ((hcdAt.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hlo := hdd.isLittleO.def hδ
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  set ε' : ℝ := min ε₁ ε with hε'
  have hε'pos : 0 < ε' := lt_min hε₁ hε
  refine ⟨ε', hε'pos, fun s hs ↦ ?_⟩
  set u2 : ℝ := deriv (deriv u) 0 with hu2
  set r : ℝ → ℝ := fun x ↦ u x - u 0 - deriv u 0 * x - (u2 / 2 + δ) * x ^ 2 with hr
  have hrd : ∀ x ∈ Ioo (-ε) ε, HasDerivAt r (deriv u x - deriv u 0 - (u2 + 2 * δ) * x) x := by
    intro x hx
    have h1 := ((((hdiff x hx).sub_const (u 0)).sub ((hasDerivAt_id x).const_mul (deriv u 0))).sub
      (((hasDerivAt_id x).pow 2).const_mul (u2 / 2 + δ)))
    refine h1.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, mul_one]
    ring
  have hsub : Icc 0 s ⊆ Ioo (-ε) ε := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2, hs.2, min_le_right ε₁ ε]⟩
  have hanti : AntitoneOn r (Icc 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s) ?_ ?_ ?_
    · exact fun x hx ↦ (hrd x (hsub hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hrd x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hrd x (hsub ⟨hx.1.le, hx.2.le⟩)).deriv]
      have hxd : dist x 0 < ε₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
        linarith [hx.2, hs.2, min_le_left ε₁ ε]
      have := hball hxd
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hx.1] at this
      have h2 := (abs_le.1 this).2
      simp only [smul_eq_mul] at h2
      nlinarith [hx.1]
  have h0 : r 0 = 0 := by simp [hr]
  have := hanti ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1.le
  rw [h0] at this
  simp only [hr] at this
  linarith

/-- A function below a concave function touching at `0`, whose tangent line is strictly improved,
lies strictly below the tangent line. -/
theorem concaveOn_lt_of_strict_support {φ g : ℝ → ℝ} {c η ε ε' : ℝ}
    (hφ : ConcaveOn ℝ univ φ) (hε : 0 < ε) (hε' : 0 < ε') (hη : 0 < η)
    (hg : HasDerivAt g c 0) (hle : ∀ s ∈ Ioo (-ε) ε, φ s ≤ g s) (h0 : φ 0 = g 0)
    (hstrict : ∀ s ∈ Ioo (0 : ℝ) ε', g s ≤ g 0 + c * s - η * s ^ 2) {a : ℝ} (ha : 0 < a) :
    φ a < φ 0 + c * a := by
  have hweak := concaveOn_le_of_hasDerivAt_support hφ hε hg hle h0 a
  by_contra hcon
  have heq : φ a = φ 0 + c * a := le_antisymm hweak (not_lt.1 hcon)
  have hm : 0 < min ε ε' := lt_min hε hε'
  set t : ℝ := min (a / 2) (min ε ε' / 2) with ht
  have htpos : 0 < t := lt_min (by linarith) (by linarith)
  have hta : t < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hte : t < ε := by
    have := min_le_right (a / 2) (min ε ε' / 2)
    have := min_le_left ε ε'
    linarith
  have hte' : t < ε' := by
    have := min_le_right (a / 2) (min ε ε' / 2)
    have := min_le_right ε ε'
    linarith
  have hconc := hφ.2 (mem_univ (0 : ℝ)) (mem_univ a) (sub_nonneg.2 (div_le_one_of_le₀ hta.le ha.le))
    (div_nonneg htpos.le ha.le) (by ring : (1 - t / a) + t / a = 1)
  simp only [smul_eq_mul, mul_zero, zero_add] at hconc
  have hta' : t / a * a = t := by field_simp
  rw [hta'] at hconc
  have h1 := hle t ⟨by linarith, hte⟩
  have h2 := hstrict t ⟨htpos, hte'⟩
  rw [heq] at hconc
  have h3 : (1 - t / a) * φ 0 + t / a * (φ 0 + c * a) = φ 0 + c * t := by
    field_simp; ring
  rw [h3] at hconc
  nlinarith [mul_pos hη (mul_pos htpos htpos)]

/-- The strict second-order bound for `g(s) = (β + u(s))² − s²`. -/
theorem exists_strict_g_bound {u : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hcd : ContDiffOn ℝ 2 u (Ioo (-ε) ε)) (hnn : ∀ s, 0 ≤ u s) {b β μ : ℝ} (hb : 0 < b)
    (hβ0 : 0 ≤ β) (hβ : β + u 0 = b) (hK : b * μ + (deriv u 0) ^ 2 < 1)
    (hμ : deriv (deriv u) 0 ≤ μ) :
    ∃ ε' η : ℝ, 0 < ε' ∧ 0 < η ∧ ∀ s ∈ Ioo (0 : ℝ) ε',
      (β + u s) ^ 2 - s ^ 2 ≤ b ^ 2 + 2 * b * deriv u 0 * s - η * s ^ 2 := by
  set u1 : ℝ := deriv u 0 with hu1
  set u2 : ℝ := deriv (deriv u) 0 with hu2
  set ρ : ℝ := 1 - b * μ - u1 ^ 2 with hρ
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  set δ : ℝ := ρ / (8 * b) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨ε₁, hε₁, hbound⟩ := exists_second_order_bound hε hcd hδpos
  set m : ℝ := u2 / 2 + δ with hm
  set Cc : ℝ := |2 * u1 * m| + m ^ 2 + 1 with hCc
  have hCcpos : 0 < Cc := by positivity
  set ε' : ℝ := min ε₁ (min 1 (ρ / (4 * Cc))) with hε'
  have hε'pos : 0 < ε' := lt_min hε₁ (lt_min one_pos (by positivity))
  refine ⟨ε', ρ / 4, hε'pos, by positivity, fun s hs ↦ ?_⟩
  have hs0 : 0 < s := hs.1
  have hs1 : s ≤ 1 := hs.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs2 : s ≤ ρ / (4 * Cc) := hs.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs3 : s < ε₁ := hs.2.trans_le (min_le_left _ _)
  have hu := hbound s ⟨hs0, hs3⟩
  have hB : β + u s ≤ b + u1 * s + m * s ^ 2 := by
    have : u 0 = b - β := by linarith
    rw [this] at hu
    linarith
  have hsq : (β + u s) ^ 2 ≤ (b + u1 * s + m * s ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hnn s]) hB 2
  have hKm : 2 * b * m + u1 ^ 2 - 1 ≤ -(3 * ρ / 4) := by
    have h1 : b * u2 ≤ b * μ := mul_le_mul_of_nonneg_left hμ hb.le
    have h2 : 2 * b * m = b * u2 + 2 * b * δ := by rw [hm]; ring
    have h3 : 2 * b * δ = ρ / 4 := by rw [hδ]; field_simp; ring
    linarith
  have hsmall : 2 * u1 * m * s + m ^ 2 * s ^ 2 ≤ ρ / 4 := by
    have h1 : 2 * u1 * m * s ≤ |2 * u1 * m| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs0.le
    have h2 : m ^ 2 * s ^ 2 ≤ m ^ 2 * s := by
      have : s ^ 2 ≤ s := by nlinarith
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    have h3 : (|2 * u1 * m| + m ^ 2) * s ≤ Cc * s := by
      apply mul_le_mul_of_nonneg_right _ hs0.le
      rw [hCc]; linarith
    have h4 : Cc * s ≤ ρ / 4 := by
      calc Cc * s ≤ Cc * (ρ / (4 * Cc)) := mul_le_mul_of_nonneg_left hs2 hCcpos.le
        _ = ρ / 4 := by field_simp
    nlinarith
  have key : (b + u1 * s + m * s ^ 2) ^ 2 - s ^ 2 - (b ^ 2 + 2 * b * u1 * s - ρ / 4 * s ^ 2) =
      s ^ 2 * ((2 * b * m + u1 ^ 2 - 1 + ρ / 4) + (2 * u1 * m * s + m ^ 2 * s ^ 2)) := by ring
  have hfac : (2 * b * m + u1 ^ 2 - 1 + ρ / 4) + (2 * u1 * m * s + m ^ 2 * s ^ 2) ≤ 0 := by
    linarith
  have : s ^ 2 * ((2 * b * m + u1 ^ 2 - 1 + ρ / 4) + (2 * u1 * m * s + m ^ 2 * s ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hfac
  nlinarith

end RicciGeometry
