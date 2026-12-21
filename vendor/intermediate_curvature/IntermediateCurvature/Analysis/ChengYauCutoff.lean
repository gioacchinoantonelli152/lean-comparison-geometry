module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# The one-variable cutoff profile for the Cheng–Yau estimate

* `cyProfile t = smoothTransition (3 - 4t)`: smooth, nonincreasing, `1` on `(-∞, 1/2]`, `0` on
  `[3/4, ∞)`, values in `[0,1]`.
* `cyCut = cyProfile²`. With the universal constant `cyB` (a bound for `|h'|`, `|h''|`):
  `cyCut' ≤ 0`, `(cyCut')² ≤ 4 cyB² cyCut`, `cyCut'' ≥ -2 cyB`, `|cyCut'| ≤ 2 cyB`
  (`cyCut_deriv_bounds`).
* `cyCutR R t = cyCut (t / R)`: derivatives `cyCut'(t/R)/R`, `cyCut''(t/R)/R²`.

All constants are real numbers defined without universe parameters.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace IntermediateCurvature

/-- The transition profile `h(t) = smoothTransition(3 - 4t)`. -/
def cyProfile (t : ℝ) : ℝ := Real.smoothTransition (3 - 4 * t)

/-- The Cheng–Yau cutoff profile `ψ = h²`. -/
def cyCut (t : ℝ) : ℝ := cyProfile t ^ 2

/-- The cutoff profile at scale `R`: `t ↦ ψ(t / R)`. -/
def cyCutR (R t : ℝ) : ℝ := cyCut (t / R)

theorem contDiff_cyProfile : ContDiff ℝ ∞ cyProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem contDiff_cyCut : ContDiff ℝ ∞ cyCut := contDiff_cyProfile.pow 2

theorem contDiff_cyCutR (R : ℝ) : ContDiff ℝ ∞ (cyCutR R) :=
  contDiff_cyCut.comp (contDiff_id.div_const R)

theorem cyProfile_eq_one {t : ℝ} (ht : t ≤ 1 / 2) : cyProfile t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cyProfile_eq_zero {t : ℝ} (ht : 3 / 4 ≤ t) : cyProfile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cyProfile_nonneg (t : ℝ) : 0 ≤ cyProfile t := Real.smoothTransition.nonneg _

theorem cyProfile_le_one (t : ℝ) : cyProfile t ≤ 1 := Real.smoothTransition.le_one _

theorem antitone_cyProfile : Antitone cyProfile := fun _ _ hab ↦
  Real.smoothTransition.monotone (by linarith)

theorem cyCut_eq_one {t : ℝ} (ht : t ≤ 1 / 2) : cyCut t = 1 := by
  simp [cyCut, cyProfile_eq_one ht]

theorem cyCut_eq_zero {t : ℝ} (ht : 3 / 4 ≤ t) : cyCut t = 0 := by
  simp [cyCut, cyProfile_eq_zero ht]

theorem cyCut_nonneg (t : ℝ) : 0 ≤ cyCut t := sq_nonneg _

theorem cyCut_le_one (t : ℝ) : cyCut t ≤ 1 := by
  unfold cyCut
  have h0 := cyProfile_nonneg t
  have h1 := cyProfile_le_one t
  nlinarith

theorem antitone_cyCut : Antitone cyCut := fun a b hab ↦ by
  unfold cyCut
  have h0 := cyProfile_nonneg b
  have h1 := antitone_cyProfile hab
  nlinarith

theorem cyCut_pos_lt {t : ℝ} (ht : 0 < cyCut t) : t < 3 / 4 := by
  by_contra h
  rw [cyCut_eq_zero (not_lt.mp h)] at ht
  exact lt_irrefl _ ht

/-! ### Derivative bounds -/

lemma deriv_cyProfile_eq_zero {t : ℝ} (ht : t ∉ Icc (1 / 2 : ℝ) (3 / 4)) :
    deriv cyProfile t = 0 := by
  rw [mem_Icc, not_and_or] at ht
  rcases ht with h | h
  · have hev : cyProfile =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [Iio_mem_nhds (not_le.mp h)] with s hs
      exact cyProfile_eq_one (le_of_lt (mem_Iio.mp hs))
    rw [hev.deriv_eq, deriv_const]
  · have hev : cyProfile =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds (not_le.mp h)] with s hs
      exact cyProfile_eq_zero (le_of_lt (mem_Ioi.mp hs))
    rw [hev.deriv_eq, deriv_const]

lemma deriv_deriv_cyProfile_eq_zero {t : ℝ} (ht : t ∉ Icc (1 / 2 : ℝ) (3 / 4)) :
    deriv (deriv cyProfile) t = 0 := by
  have hopen : IsOpen (Icc (1 / 2 : ℝ) (3 / 4))ᶜ := isClosed_Icc.isOpen_compl
  have hev : deriv cyProfile =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact deriv_cyProfile_eq_zero hs
  rw [hev.deriv_eq, deriv_const]

theorem exists_cyProfile_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |deriv cyProfile t| ≤ B ∧ |deriv (deriv cyProfile) t| ≤ B := by
  have h1 : Continuous (deriv cyProfile) := by
    have := contDiff_cyProfile.iterate_deriv 1
    simpa using this.continuous
  have h2 : Continuous (deriv (deriv cyProfile)) := by
    have := contDiff_cyProfile.iterate_deriv 2
    simpa [Function.iterate_succ_apply] using this.continuous
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 4)).exists_bound_of_continuousOn
    h1.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 4)).exists_bound_of_continuousOn
    h2.continuousOn
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)
  · have a := hC₁ t ht
    have b := hC₂ t ht
    rw [Real.norm_eq_abs] at a b
    exact ⟨a.trans ((le_max_left _ _).trans (le_max_right _ _)),
      b.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · rw [deriv_cyProfile_eq_zero ht, deriv_deriv_cyProfile_eq_zero ht, abs_zero]
    exact ⟨le_max_left _ _, le_max_left _ _⟩

/-- A universal bound for `|h'|` and `|h''|`, `h = cyProfile`. -/
def cyB : ℝ := Classical.choose exists_cyProfile_deriv_bound

theorem cyB_nonneg : 0 ≤ cyB := (Classical.choose_spec exists_cyProfile_deriv_bound).1

theorem abs_deriv_cyProfile_le (t : ℝ) : |deriv cyProfile t| ≤ cyB :=
  ((Classical.choose_spec exists_cyProfile_deriv_bound).2 t).1

theorem abs_deriv_deriv_cyProfile_le (t : ℝ) : |deriv (deriv cyProfile) t| ≤ cyB :=
  ((Classical.choose_spec exists_cyProfile_deriv_bound).2 t).2

lemma differentiable_cyProfile : Differentiable ℝ cyProfile :=
  contDiff_cyProfile.differentiable (by simp)

lemma differentiable_deriv_cyProfile : Differentiable ℝ (deriv cyProfile) := by
  have := contDiff_cyProfile.iterate_deriv 1
  simpa using this.differentiable (by simp)

theorem deriv_cyCut : deriv cyCut = fun t ↦ 2 * cyProfile t * deriv cyProfile t := by
  funext t
  have h : HasDerivAt (fun x ↦ cyProfile x ^ 2) (2 * cyProfile t * deriv cyProfile t) t := by
    convert (differentiable_cyProfile t).hasDerivAt.pow 2 using 1
    norm_num
  exact h.deriv

theorem deriv_deriv_cyCut (t : ℝ) :
    deriv (deriv cyCut) t = 2 * deriv cyProfile t ^ 2 + 2 * cyProfile t * deriv (deriv cyProfile) t := by
  rw [deriv_cyCut]
  have h := (((differentiable_cyProfile t).hasDerivAt.const_mul 2).mul
    (differentiable_deriv_cyProfile t).hasDerivAt)
  refine h.deriv.trans ?_
  ring

/-- The derivative bounds of the cutoff profile. -/
theorem cyCut_deriv_bounds (t : ℝ) :
    deriv cyCut t ≤ 0 ∧ deriv cyCut t ^ 2 ≤ 4 * cyB ^ 2 * cyCut t ∧
      -(2 * cyB) ≤ deriv (deriv cyCut) t ∧ |deriv cyCut t| ≤ 2 * cyB := by
  have h0 := cyProfile_nonneg t
  have h1 := cyProfile_le_one t
  have hd := abs_deriv_cyProfile_le t
  have hdd := abs_deriv_deriv_cyProfile_le t
  have hneg : deriv cyProfile t ≤ 0 := antitone_cyProfile.deriv_nonpos
  have hsq : deriv cyProfile t ^ 2 ≤ cyB ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hB := cyB_nonneg
  rw [abs_le] at hd hdd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [deriv_cyCut]; nlinarith
  · simp only [deriv_cyCut, cyCut]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (cyProfile t))]
  · rw [deriv_deriv_cyCut]
    nlinarith [sq_nonneg (deriv cyProfile t), mul_le_mul_of_nonneg_left hdd.1 h0,
      mul_nonneg (sub_nonneg.mpr h1) hB]
  · simp only [deriv_cyCut]
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hd.1 h0, mul_nonneg (sub_nonneg.mpr h1) hB]
    · nlinarith [mul_le_mul_of_nonneg_left hd.2 h0, mul_nonneg (sub_nonneg.mpr h1) hB]

/-! ### Scaling -/

theorem hasDerivAt_cyCutR {R : ℝ} (t : ℝ) :
    HasDerivAt (cyCutR R) (deriv cyCut (t / R) / R) t := by
  have hd : DifferentiableAt ℝ cyCut (t / R) := contDiff_cyCut.differentiable (by simp) _
  have h1 : HasDerivAt (fun s : ℝ ↦ s / R) (1 / R) t := (hasDerivAt_id' t).div_const R
  have h := hd.hasDerivAt.comp t h1
  simp only [Function.comp_def] at h
  exact h.congr_deriv (by ring)

theorem deriv_cyCutR (R : ℝ) : deriv (cyCutR R) = fun t ↦ deriv cyCut (t / R) / R := by
  funext t
  exact (hasDerivAt_cyCutR t).deriv

theorem deriv_cyCutR_apply (R t : ℝ) : deriv (cyCutR R) t = deriv cyCut (t / R) / R :=
  (hasDerivAt_cyCutR t).deriv

theorem deriv_deriv_cyCutR (R t : ℝ) :
    deriv (deriv (cyCutR R)) t = deriv (deriv cyCut) (t / R) / R ^ 2 := by
  rw [deriv_cyCutR]
  have hdd : Differentiable ℝ (deriv cyCut) := by
    have := contDiff_cyCut.iterate_deriv 1
    simpa using this.differentiable (by simp)
  have h1 : HasDerivAt (fun s : ℝ ↦ s / R) (1 / R) t := (hasDerivAt_id' t).div_const R
  have h' := ((hdd (t / R)).hasDerivAt.comp t h1).div_const R
  simp only [Function.comp_def] at h'
  rw [h'.deriv]
  ring

end IntermediateCurvature
