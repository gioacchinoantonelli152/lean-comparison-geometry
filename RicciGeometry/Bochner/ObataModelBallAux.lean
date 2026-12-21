module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Obata rigidity, Step 3a: the real calculus behind `distFn p = arccos(f / A) / √k`

For `A > 0` and `s > 0` let `h t = arccos (t / A) / s`.  On `(-A, A)` the function `h` is smooth,
`h' t = -(1 / (s √(A² - t²)))`, and
`h' t * (-(m+1) s² t) + h'' t * (s² (A² - t²)) = m s t / √(A² - t²)`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real

namespace RicciGeometry

/-- The profile `h t = arccos (t / A) / s`, with `distFn p = h ∘ f`. -/
def obataProfile (A s t : ℝ) : ℝ := Real.arccos (t / A) / s

theorem obataProfile_contDiffAt {A s t : ℝ} (hA : 0 < A) (ht : t ∈ Ioo (-A) A) :
    ContDiffAt ℝ 2 (obataProfile A s) t := by
  have h1 : t / A ≠ -1 := by
    intro h
    rw [div_eq_iff hA.ne'] at h
    linarith [ht.1]
  have h2 : t / A ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hA.ne'] at h
    linarith [ht.2]
  have h3 : ContDiffAt ℝ 2 Real.arccos (t / A) := Real.contDiffAt_arccos h1 h2
  have h4 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t / A) t := (contDiffAt_id.div_const A)
  exact (h3.comp t h4).div_const s

theorem hasDerivAt_sqrt_sub_sq {A t : ℝ} (ht : t ∈ Ioo (-A) A) :
    HasDerivAt (fun t : ℝ ↦ √(A ^ 2 - t ^ 2)) (-t / √(A ^ 2 - t ^ 2)) t := by
  have hpos : 0 < A ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : HasDerivAt (fun t : ℝ ↦ A ^ 2 - t ^ 2) (-(2 * t)) t := by
    simpa using (((hasDerivAt_id t).pow 2).const_sub (A ^ 2))
  have h2 := h1.sqrt hpos.ne'
  convert h2 using 1
  field_simp

theorem deriv_obataProfile {A s t : ℝ} (hA : 0 < A) (ht : t ∈ Ioo (-A) A) :
    deriv (obataProfile A s) t = -(1 / (s * √(A ^ 2 - t ^ 2))) := by
  have hpos : 0 < A ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : t / A ≠ -1 := by
    intro h
    rw [div_eq_iff hA.ne'] at h
    linarith [ht.1]
  have h2 : t / A ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hA.ne'] at h
    linarith [ht.2]
  have h3 := (Real.hasDerivAt_arccos h1 h2).comp t ((hasDerivAt_id t).div_const A)
  have h4 : HasDerivAt (obataProfile A s) (-(1 / √(1 - (t / A) ^ 2)) * (1 / A) / s) t :=
    h3.div_const s
  rw [h4.deriv]
  have hR : 0 < √(A ^ 2 - t ^ 2) := Real.sqrt_pos.2 hpos
  have e : √(1 - (t / A) ^ 2) = √(A ^ 2 - t ^ 2) / A := by
    rw [show 1 - (t / A) ^ 2 = (A ^ 2 - t ^ 2) / A ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg A), Real.sqrt_sq hA.le]
  simp only [e]
  field_simp

theorem deriv_deriv_obataProfile {A s t : ℝ} (hA : 0 < A) (hs : 0 < s) (ht : t ∈ Ioo (-A) A) :
    deriv (deriv (obataProfile A s)) t = -t / (s * √(A ^ 2 - t ^ 2) ^ 3) := by
  have hev : deriv (obataProfile A s) =ᶠ[𝓝 t]
      fun u ↦ -(1 / (s * √(A ^ 2 - u ^ 2))) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact deriv_obataProfile hA hu
  rw [hev.deriv_eq]
  have hpos : 0 < A ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hR : 0 < √(A ^ 2 - t ^ 2) := Real.sqrt_pos.2 hpos
  have h1 := (hasDerivAt_sqrt_sub_sq ht).const_mul s
  have h2 := (h1.inv (mul_pos hs hR).ne').neg
  have h3 : HasDerivAt (fun u : ℝ ↦ -(s * √(A ^ 2 - u ^ 2))⁻¹) _ t := h2
  have : (fun u : ℝ ↦ -(1 / (s * √(A ^ 2 - u ^ 2)))) = fun u ↦ -(s * √(A ^ 2 - u ^ 2))⁻¹ := by
    funext u; rw [one_div]
  rw [this, h3.deriv]
  have hsq : √(A ^ 2 - t ^ 2) ^ 2 = A ^ 2 - t ^ 2 := Real.sq_sqrt hpos.le
  field_simp

/-- The combination appearing in the Laplacian of `h ∘ f` for `Δf = -(m+1) s² f`,
`|∇f|² = s² (A² - f²)`. -/
theorem obataProfile_lap {A s t : ℝ} (m : ℕ) (hA : 0 < A) (hs : 0 < s) (ht : t ∈ Ioo (-A) A) :
    deriv (obataProfile A s) t * (-(((m : ℝ) + 1) * s ^ 2) * t) +
      deriv (deriv (obataProfile A s)) t * (s ^ 2 * (A ^ 2 - t ^ 2)) =
      m * s * t / √(A ^ 2 - t ^ 2) := by
  have hpos : 0 < A ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hR : 0 < √(A ^ 2 - t ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : √(A ^ 2 - t ^ 2) ^ 2 = A ^ 2 - t ^ 2 := Real.sq_sqrt hpos.le
  rw [deriv_obataProfile hA ht, deriv_deriv_obataProfile hA hs ht]
  generalize √(A ^ 2 - t ^ 2) = R at *
  rw [← hsq]
  field_simp
  ring

end RicciGeometry
