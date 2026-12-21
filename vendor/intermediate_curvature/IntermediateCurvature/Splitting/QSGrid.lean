module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators

/-!
# Grids of directions (QS assembly)

The finite set of flow directions used for the density of the net map is the cubical grid
`qsGrid k N h = h ℤᵏ ∩ [-N h, N h]ᵏ ⊂ ℝᵏ`, with at most `(2N + 1)ᵏ` points
(`card_qsGrid_le`), which is `k h`-dense in the ball of radius `N h` (`exists_mem_qsGrid`).
-/

@[expose] public section

noncomputable section

namespace IntermediateCurvature

/-- `‖x‖ ≤ Σₐ |xₐ|` in `ℝᵏ`. -/
theorem norm_le_sum_abs {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ‖x‖ ≤ ∑ a, |x a| := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ a, ‖x a‖ ^ 2) = √(∑ a, |x a| ^ 2) := by simp [Real.norm_eq_abs]
    _ ≤ √((∑ a, |x a|) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ abs_nonneg _)
    _ = ∑ a, |x a| := Real.sqrt_sq (Finset.sum_nonneg fun a _ ↦ abs_nonneg _)

/-- The cubical grid `h ℤᵏ ∩ [-N h, N h]ᵏ`. -/
def qsGrid (k N : ℕ) (h : ℝ) : Finset (EuclideanSpace ℝ (Fin k)) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(N : ℤ)) N).image
    fun m ↦ WithLp.toLp 2 fun a ↦ h * (m a : ℝ)

theorem card_qsGrid_le (k N : ℕ) (h : ℝ) : (qsGrid k N h).card ≤ (2 * N + 1) ^ k := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  refine le_of_eq (congrArg (· ^ k) ?_)
  omega

theorem exists_mem_qsGrid {k N : ℕ} {h : ℝ} (hh : 0 < h) {w : EuclideanSpace ℝ (Fin k)}
    (hw : ‖w‖ ≤ N * h) : ∃ g ∈ qsGrid k N h, ‖w - g‖ ≤ k * h := by
  classical
  set m : Fin k → ℤ := fun a ↦ ⌊w a / h⌋
  have hm : ∀ a, m a ∈ Finset.Icc (-(N : ℤ)) N := by
    intro a
    have h1 : |w a| ≤ N * h := (PiLp.norm_apply_le w a).trans hw
    have h2 : |w a / h| ≤ N := by
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]; exact h1
    rw [abs_le] at h2
    rw [Finset.mem_Icc]
    constructor
    · exact Int.le_floor.2 (by push_cast; linarith)
    · have := Int.floor_le (w a / h)
      have h3 : ((m a : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3
  refine ⟨WithLp.toLp 2 fun a ↦ h * (m a : ℝ),
    Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 hm, rfl⟩, ?_⟩
  refine (norm_le_sum_abs _).trans ?_
  calc ∑ a, |(w - WithLp.toLp 2 fun a ↦ h * (m a : ℝ)) a| ≤ ∑ _a : Fin k, h := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        simp only [PiLp.sub_apply]
        have f1 := Int.floor_le (w a / h)
        have f2 := Int.lt_floor_add_one (w a / h)
        have e1 : h * (m a : ℝ) ≤ w a := by
          have := mul_le_mul_of_nonneg_left f1 hh.le
          rwa [mul_div_cancel₀ _ hh.ne'] at this
        have e2 : w a < h * (m a : ℝ) + h := by
          have := mul_lt_mul_of_pos_left f2 hh
          rw [mul_div_cancel₀ _ hh.ne', mul_add, mul_one] at this
          exact this
        rw [abs_le]; constructor <;> linarith
    _ = k * h := by simp

theorem norm_le_of_mem_qsGrid {k N : ℕ} {h : ℝ} (hh : 0 ≤ h) {g : EuclideanSpace ℝ (Fin k)}
    (hg : g ∈ qsGrid k N h) : ‖g‖ ≤ k * N * h := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hg
  rw [Fintype.mem_piFinset] at hm
  refine (norm_le_sum_abs _).trans ?_
  calc ∑ a, |(WithLp.toLp 2 fun a ↦ h * (m a : ℝ) : EuclideanSpace ℝ (Fin k)) a|
      ≤ ∑ _a : Fin k, N * h := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        simp only [abs_mul, abs_of_nonneg hh]
        have := Finset.mem_Icc.1 (hm a)
        have h1 : |(m a : ℝ)| ≤ N := by
          rw [abs_le]; constructor <;> [exact_mod_cast this.1; exact_mod_cast this.2]
        nlinarith [abs_nonneg (m a : ℝ)]
    _ = k * N * h := by simp; ring
