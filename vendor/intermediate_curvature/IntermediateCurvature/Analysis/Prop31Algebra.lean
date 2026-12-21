module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Matrix-level ingredients of Proposition 3.1

`k × k` real matrices are handled as the normed space `Mat k = Fin k → Fin k → ℝ` (sup norm).

* `defectSq A = Σ_{a,b} (A_ab - δ_ab)²` (the squared Hilbert–Schmidt norm `|A - I|²` of the
  paper);
* `det_ne_zero_of_defectSq_lt_one`: `|A - I| < 1 ⇒ det A ≠ 0`;
* `stepDown t₁ t₂`: a smooth nonincreasing step, `= 1` on `(-∞, t₁]`, `= 0` on `[t₂, ∞)`;
* the matrix cutoffs `chiM = stepDown (1/16) (1/8) ∘ defectSq` (the paper's `χ(|G - I|²)` with
  `η₀ = 1/4`) and `chiM' = stepDown (1/8) (1/4) ∘ defectSq` (`= 1` on the support of `chiM`);
* `psiM a b A = chiM A · (A⁻¹)_ab` and `psiM' a b A = chiM' A · (A⁻¹)_ab`: smooth everywhere
  (`contDiff_psiM`), with compact support;
* universe-free bounds (`matBound k`) for these functions and their differentials.
-/

@[expose] public section

noncomputable section

open Set Function Matrix Filter
open scoped Topology ContDiff

namespace IntermediateCurvature

/-- `k × k` real matrices as a normed space (sup norm). -/
abbrev Mat (k : ℕ) := Fin k → Fin k → ℝ

variable {k : ℕ}

/-- `|A - I|²` (squared Hilbert–Schmidt norm of `A - I`). -/
def defectSq (A : Mat k) : ℝ := ∑ a, ∑ b, (A a b - if a = b then 1 else 0) ^ 2

lemma defectSq_nonneg (A : Mat k) : 0 ≤ defectSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma contDiff_defectSq : ContDiff ℝ ∞ (defectSq (k := k)) :=
  ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    ((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) a b).sub contDiff_const).pow 2

lemma continuous_defectSq : Continuous (defectSq (k := k)) :=
  contDiff_defectSq.continuous

lemma sq_sub_le_defectSq (A : Mat k) (a b : Fin k) :
    (A a b - if a = b then 1 else 0) ^ 2 ≤ defectSq A := by
  unfold defectSq
  refine (Finset.single_le_sum (f := fun b ↦ (A a b - if a = b then 1 else 0) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)).trans ?_
  exact Finset.single_le_sum (f := fun a ↦ ∑ b, (A a b - if a = b then 1 else 0) ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)

lemma diag_le_of_defectSq_le {A : Mat k} {c : ℝ} (hA : defectSq A ≤ c ^ 2) (hc : 0 ≤ c)
    (a : Fin k) : A a a ≤ 1 + c := by
  have h := (sq_sub_le_defectSq A a a).trans hA
  simp only [if_true] at h
  nlinarith [abs_le_of_sq_le_sq' h hc]

lemma abs_entry_le_of_defectSq_le {A : Mat k} {c : ℝ} (hA : defectSq A ≤ c ^ 2) (hc : 0 ≤ c)
    (a b : Fin k) : |A a b| ≤ 1 + c := by
  have h := (sq_sub_le_defectSq A a b).trans hA
  have h' := abs_le_of_sq_le_sq' h hc
  rw [abs_le]
  split_ifs at h' <;> constructor <;> linarith [h'.1, h'.2]

/-- `|A - I| < 1 ⇒ A` is invertible. -/
theorem det_ne_zero_of_defectSq_lt_one {A : Mat k} (hA : defectSq A < 1) :
    (Matrix.of A).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  -- `v = -(A - I) v`, so `|v|² ≤ |A - I|² |v|² < |v|²`
  set B : Fin k → Fin k → ℝ := fun a b ↦ A a b - if a = b then 1 else 0 with hB
  have hvB : ∀ a, v a = -∑ b, B a b * v b := by
    intro a
    have h := congrFun hAv a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    have e : ∑ b, B a b * v b = ∑ b, A a b * v b - v a := by
      simp only [hB, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [e, h]; ring
  have hCS : ∀ a, (∑ b, B a b * v b) ^ 2 ≤ (∑ b, B a b ^ 2) * ∑ b, v b ^ 2 :=
    fun a ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsum : ∑ a, v a ^ 2 ≤ defectSq A * ∑ b, v b ^ 2 := by
    calc ∑ a, v a ^ 2 = ∑ a, (∑ b, B a b * v b) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hvB a]; ring
      _ ≤ ∑ a, (∑ b, B a b ^ 2) * ∑ b, v b ^ 2 := Finset.sum_le_sum fun a _ ↦ hCS a
      _ = defectSq A * ∑ b, v b ^ 2 := by rw [← Finset.sum_mul]; rfl
  have hpos : 0 < ∑ a, v a ^ 2 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha)))
      (Finset.single_le_sum (f := fun a ↦ v a ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))
  nlinarith [defectSq_nonneg A]

/-! ### Smoothness of determinant and inverse entries -/

/-- A determinant of smooth entries is smooth. -/
lemma contDiff_det_of {e : Fin k → Fin k → Mat k → ℝ} (he : ∀ r c, ContDiff ℝ ∞ (e r c)) :
    ContDiff ℝ ∞ (fun A ↦ (Matrix.of fun r c ↦ e r c A).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (contDiff_prod fun i _ ↦ by simpa only [Matrix.of_apply] using he (σ i) i)

lemma contDiff_det : ContDiff ℝ ∞ (fun A : Mat k ↦ (Matrix.of A).det) :=
  contDiff_det_of (e := fun r c A ↦ A r c) fun r c ↦ contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) r c

lemma contDiff_adjugate_apply (a b : Fin k) :
    ContDiff ℝ ∞ (fun A : Mat k ↦ (Matrix.of A).adjugate a b) := by
  simp_rw [Matrix.adjugate_apply]
  have h := contDiff_det_of (k := k)
    (e := fun r c A ↦ if r = b then (Pi.single a (1 : ℝ) : Fin k → ℝ) c else A r c)
    fun r c ↦ by split_ifs <;> [exact contDiff_const; exact contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) r c]
  convert h using 3 with A
  ext r c
  simp only [Matrix.updateRow_apply, Matrix.of_apply]

lemma inv_apply_eq (A : Mat k) (a b : Fin k) :
    (Matrix.of A)⁻¹ a b = Ring.inverse (Matrix.of A).det * (Matrix.of A).adjugate a b := by
  rw [Matrix.inv_def]; rfl

lemma contDiffAt_inv_apply {A : Mat k} (hA : (Matrix.of A).det ≠ 0) (a b : Fin k) :
    ContDiffAt ℝ ∞ (fun B : Mat k ↦ (Matrix.of B)⁻¹ a b) A := by
  simp_rw [inv_apply_eq, Ring.inverse_eq_inv']
  exact (contDiff_det.contDiffAt.inv hA).mul (contDiff_adjugate_apply a b).contDiffAt

/-! ### Smooth steps -/

/-- A smooth nonincreasing step: `1` on `(-∞, t₁]`, `0` on `[t₂, ∞)` (for `t₁ < t₂`). -/
def stepDown (t₁ t₂ t : ℝ) : ℝ := Real.smoothTransition ((t₂ - t) / (t₂ - t₁))

lemma contDiff_stepDown (t₁ t₂ : ℝ) : ContDiff ℝ ∞ (stepDown t₁ t₂) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma stepDown_mem_Icc (t₁ t₂ t : ℝ) : stepDown t₁ t₂ t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma stepDown_eq_one {t₁ t₂ t : ℝ} (h12 : t₁ < t₂) (ht : t ≤ t₁) : stepDown t₁ t₂ t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

lemma stepDown_eq_zero {t₁ t₂ t : ℝ} (h12 : t₁ < t₂) (ht : t₂ ≤ t) : stepDown t₁ t₂ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma lt_of_stepDown_ne_zero {t₁ t₂ t : ℝ} (h12 : t₁ < t₂) (ht : stepDown t₁ t₂ t ≠ 0) : t < t₂ := by
  by_contra h
  exact ht (stepDown_eq_zero h12 (not_lt.1 h))

/-! ### The matrix cutoffs and dual-frame coefficients -/

/-- `χ(|A - I|²)`: `1` for `|A - I|² ≤ 1/16`, `0` for `|A - I|² ≥ 1/8`. -/
def chiM (A : Mat k) : ℝ := stepDown (1 / 16) (1 / 8) (defectSq A)

/-- A second cutoff, `1` for `|A - I|² ≤ 1/8` (in particular on the support of `chiM`) and `0`
for `|A - I|² ≥ 1/4`. -/
def chiM' (A : Mat k) : ℝ := stepDown (1 / 8) (1 / 4) (defectSq A)

/-- `χ(A) (A⁻¹)_ab`, smooth on all matrices. -/
def psiM (a b : Fin k) (A : Mat k) : ℝ := chiM A * (Matrix.of A)⁻¹ a b

/-- `χ'(A) (A⁻¹)_ab`, smooth on all matrices. -/
def psiM' (a b : Fin k) (A : Mat k) : ℝ := chiM' A * (Matrix.of A)⁻¹ a b

lemma contDiff_chiM : ContDiff ℝ ∞ (chiM (k := k)) :=
  (contDiff_stepDown _ _).comp contDiff_defectSq

lemma contDiff_chiM' : ContDiff ℝ ∞ (chiM' (k := k)) :=
  (contDiff_stepDown _ _).comp contDiff_defectSq

lemma chiM_mem_Icc (A : Mat k) : chiM A ∈ Icc (0 : ℝ) 1 := stepDown_mem_Icc _ _ _

lemma chiM'_mem_Icc (A : Mat k) : chiM' A ∈ Icc (0 : ℝ) 1 := stepDown_mem_Icc _ _ _

lemma chiM_eq_one {A : Mat k} (hA : defectSq A ≤ 1 / 16) : chiM A = 1 :=
  stepDown_eq_one (by norm_num) hA

lemma defectSq_lt_of_chiM_ne_zero {A : Mat k} (hA : chiM A ≠ 0) : defectSq A < 1 / 8 :=
  lt_of_stepDown_ne_zero (by norm_num) hA

lemma defectSq_lt_of_chiM'_ne_zero {A : Mat k} (hA : chiM' A ≠ 0) : defectSq A < 1 / 4 :=
  lt_of_stepDown_ne_zero (by norm_num) hA

lemma chiM'_eq_one_of_chiM_ne_zero {A : Mat k} (hA : chiM A ≠ 0) : chiM' A = 1 :=
  stepDown_eq_one (by norm_num) (defectSq_lt_of_chiM_ne_zero hA).le

/-- A smooth function of `A` multiplied by an inverse entry, vanishing where
`|A - I|² ≥ t₂` with `t₂ < 1`, is smooth everywhere. -/
lemma contDiff_mul_inv_apply {φ : Mat k → ℝ} (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (ht : t < 1)
    (hφ0 : ∀ A, t ≤ defectSq A → φ A = 0) (a b : Fin k) :
    ContDiff ℝ ∞ (fun A : Mat k ↦ φ A * (Matrix.of A)⁻¹ a b) := by
  refine contDiff_iff_contDiffAt.2 fun A ↦ ?_
  by_cases hA : defectSq A < 1
  · exact hφ.contDiffAt.mul (contDiffAt_inv_apply (det_ne_zero_of_defectSq_lt_one hA) a b)
  · have hev : (fun B : Mat k ↦ φ B * (Matrix.of B)⁻¹ a b) =ᶠ[𝓝 A] fun _ ↦ 0 := by
      have hopen : IsOpen {B : Mat k | t < defectSq B} := isOpen_lt continuous_const
        continuous_defectSq
      filter_upwards [hopen.mem_nhds (show t < defectSq A by linarith [not_lt.1 hA])] with B hB
      rw [hφ0 B (le_of_lt hB), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma contDiff_psiM (a b : Fin k) : ContDiff ℝ ∞ (psiM a b) :=
  contDiff_mul_inv_apply contDiff_chiM (t := 1 / 8) (by norm_num)
    (fun _ hA ↦ stepDown_eq_zero (by norm_num) hA) a b

lemma contDiff_psiM' (a b : Fin k) : ContDiff ℝ ∞ (psiM' a b) :=
  contDiff_mul_inv_apply contDiff_chiM' (t := 1 / 4) (by norm_num)
    (fun _ hA ↦ stepDown_eq_zero (by norm_num) hA) a b

/-! ### Compact supports and bounds -/

lemma isCompact_defectSq_le (c : ℝ) : IsCompact {A : Mat k | defectSq A ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_defectSq continuous_const)
    ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Mat k)]
  refine ⟨1 + √(max c 0), fun A hA ↦ ?_⟩
  have hA' : defectSq A ≤ (√(max c 0)) ^ 2 := by
    rw [Real.sq_sqrt (le_max_right _ _)]; exact hA.trans (le_max_left _ _)
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_entry_le_of_defectSq_le hA' (Real.sqrt_nonneg _) a b

lemma hasCompactSupport_of_vanish {φ : Mat k → ℝ} {t : ℝ}
    (hφ0 : ∀ A, t ≤ defectSq A → φ A = 0) : HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_defectSq_le t) fun A hA ↦ hφ0 A (le_of_lt (not_le.1 hA))

/-- The finitely many matrix functions used in Proposition 3.1. -/
def matFun (k : ℕ) : Option (Bool × Fin k × Fin k) → Mat k → ℝ
  | none => chiM
  | some (false, a, b) => psiM a b
  | some (true, a, b) => psiM' a b

lemma contDiff_matFun (i : Option (Bool × Fin k × Fin k)) : ContDiff ℝ ∞ (matFun k i) := by
  rcases i with _ | ⟨_ | _, a, b⟩
  · exact contDiff_chiM
  · exact contDiff_psiM a b
  · exact contDiff_psiM' a b

lemma matFun_vanish (i : Option (Bool × Fin k × Fin k)) :
    ∀ A, 1 / 4 ≤ defectSq A → matFun k i A = 0 := by
  intro A hA
  rcases i with _ | ⟨_ | _, a, b⟩
  · exact stepDown_eq_zero (by norm_num) (by linarith)
  · simp only [matFun, psiM, chiM]; rw [stepDown_eq_zero (by norm_num) (by linarith), zero_mul]
  · simp only [matFun, psiM', chiM']; rw [stepDown_eq_zero (by norm_num) hA, zero_mul]

lemma exists_matBound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i A,
    |matFun k i A| ≤ C ∧ ‖fderiv ℝ (matFun k i) A‖ ≤ C := by
  have hb : ∀ i, ∃ C : ℝ, ∀ A, |matFun k i A| ≤ C ∧ ‖fderiv ℝ (matFun k i) A‖ ≤ C := by
    intro i
    have hcs := hasCompactSupport_of_vanish (matFun_vanish i)
    obtain ⟨C₀, h₀⟩ := (contDiff_matFun i).continuous.bounded_above_of_compact_support hcs
    obtain ⟨C₁, h₁⟩ := ((contDiff_matFun i).continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hcs.fderiv (𝕜 := ℝ))
    exact ⟨max C₀ C₁, fun A ↦ ⟨(by rw [← Real.norm_eq_abs]; exact (h₀ A).trans (le_max_left _ _)),
      (h₁ A).trans (le_max_right _ _)⟩⟩
  choose C hC using hb
  refine ⟨max 0 (∑ i, C i), le_max_left _ _, fun i A ↦ ?_⟩
  have hCi : C i ≤ max 0 (∑ i, C i) := by
    refine le_trans ?_ (le_max_right _ _)
    refine Finset.single_le_sum (f := C) (fun j _ ↦ ?_) (Finset.mem_univ i)
    exact (abs_nonneg _).trans (hC j 0).1
  exact ⟨(hC i A).1.trans hCi, (hC i A).2.trans hCi⟩

/-- A universe-free bound for the matrix cutoffs, the dual-frame coefficients and their
differentials. -/
def matBound (k : ℕ) : ℝ := Classical.choose (exists_matBound k)

lemma matBound_nonneg (k : ℕ) : 0 ≤ matBound k := (Classical.choose_spec (exists_matBound k)).1

lemma abs_matFun_le (i : Option (Bool × Fin k × Fin k)) (A : Mat k) :
    |matFun k i A| ≤ matBound k := ((Classical.choose_spec (exists_matBound k)).2 i A).1

lemma norm_fderiv_matFun_le (i : Option (Bool × Fin k × Fin k)) (A : Mat k) :
    ‖fderiv ℝ (matFun k i) A‖ ≤ matBound k := ((Classical.choose_spec (exists_matBound k)).2 i A).2

lemma defectSq_lt_of_matFun_ne_zero {i : Option (Bool × Fin k × Fin k)} {A : Mat k}
    (h : matFun k i A ≠ 0) : defectSq A < 1 / 4 := by
  by_contra hA
  exact h (matFun_vanish i A (not_lt.1 hA))

lemma defectSq_le_of_fderiv_matFun_ne_zero {i : Option (Bool × Fin k × Fin k)} {A : Mat k}
    (h : fderiv ℝ (matFun k i) A ≠ 0) : defectSq A ≤ 1 / 4 := by
  have hA : A ∈ tsupport (matFun k i) := support_fderiv_subset (𝕜 := ℝ) h
  have hsub : tsupport (matFun k i) ⊆ {B : Mat k | defectSq B ≤ 1 / 4} :=
    closure_minimal (fun B hB ↦ (defectSq_lt_of_matFun_ne_zero hB).le)
      (isClosed_le continuous_defectSq continuous_const)
  exact hsub hA

end IntermediateCurvature
