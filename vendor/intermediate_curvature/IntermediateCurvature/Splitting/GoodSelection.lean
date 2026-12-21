module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Good selection of independent samples

Pure measure theory (off-diagonal pairs only).

* `exists_forall_le_of_lintegral_le`: for finitely many measurable functionals `g j` on a
  probability space with `∫ g j ≤ bound j`, some point has `g j ≤ |J| · 2 · bound j` for all `j`
  (Markov and a union bound);
* `map_eval_pair_pi`: for `i ≠ i'`, the law of `(z i, z i')` under `Measure.pi ν` is
  `ν i ⊗ ν i'`;
* **`exists_good_choice`**: the two-variable form with off-diagonal pairs;
* `exists_good_choice₁`: the one-variable form.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace IntermediateCurvature

/-- **Markov plus a union bound.** -/
theorem exists_forall_le_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {J : Type*} [Fintype J] (g : J → Ω → ℝ≥0∞)
    (hg : ∀ j, Measurable (g j)) (bound : J → ℝ≥0∞) (hint : ∀ j, ∫⁻ z, g j z ∂P ≤ bound j) :
    ∃ z : Ω, ∀ j, g j z ≤ (Fintype.card J : ℝ≥0∞) * 2 * bound j := by
  classical
  by_cases hJ : IsEmpty J
  · obtain ⟨z⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact ⟨z, fun j ↦ (hJ.false j).elim⟩
  have hN0 : (Fintype.card J : ℝ≥0∞) ≠ 0 := by
    simpa [Fintype.card_eq_zero_iff] using hJ
  have hNt : (Fintype.card J : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set N : ℝ≥0∞ := ((Fintype.card J : ℕ) : ℝ≥0∞) with hN
  set Bad : J → Set Ω := fun j ↦ {z | N * 2 * bound j < g j z} with hBad
  have hP : ∀ j, P (Bad j) ≤ (2 * N)⁻¹ := by
    intro j
    rcases eq_or_ne (bound j) 0 with h0 | h0
    · have hz : ∫⁻ z, g j z ∂P = 0 := le_antisymm (h0 ▸ hint j) (zero_le)
      have hae := (lintegral_eq_zero_iff (hg j)).1 hz
      have : P (Bad j) = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hae)
        simp only [hBad, h0, mul_zero, mem_ofPred_eq] at hz
        exact hz.ne'
      rw [this]; exact zero_le
    rcases eq_or_ne (bound j) ⊤ with ht | ht
    · have : Bad j = ∅ := by
        ext z
        simp [hBad, ht, ENNReal.mul_top (mul_ne_zero hN0 two_ne_zero)]
      rw [this, measure_empty]; exact zero_le
    · rw [ENNReal.le_inv_iff_mul_le]
      have hM := mul_meas_ge_le_lintegral₀ (μ := P) (hg j).aemeasurable (N * 2 * bound j)
      have hsub : Bad j ⊆ {z | N * 2 * bound j ≤ g j z} := fun z hz ↦ by
        show N * 2 * bound j ≤ g j z
        exact le_of_lt hz
      have h1 : bound j * (P (Bad j) * (2 * N)) ≤ bound j * 1 := by
        calc bound j * (P (Bad j) * (2 * N))
            = N * 2 * bound j * P (Bad j) := by ring
          _ ≤ N * 2 * bound j * P {z | N * 2 * bound j ≤ g j z} :=
              mul_le_mul_right (measure_mono hsub) _
          _ ≤ bound j * 1 := by rw [mul_one]; exact hM.trans (hint j)
      exact (ENNReal.mul_le_mul_iff_right h0 ht).1 h1
  have hsum : P (⋃ j, Bad j) < 1 := by
    calc P (⋃ j, Bad j) ≤ ∑ j, P (Bad j) := measure_iUnion_fintype_le P Bad
      _ ≤ ∑ _ : J, (2 * N)⁻¹ := Finset.sum_le_sum fun j _ ↦ hP j
      _ = N * (2 * N)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ = 2⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm,
            mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, mul_one]
      _ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  by_contra hcon
  push Not at hcon
  have huniv : (univ : Set Ω) ⊆ ⋃ j, Bad j := fun z _ ↦ by
    obtain ⟨j, hj⟩ := hcon z
    exact mem_iUnion.2 ⟨j, hj⟩
  have := (measure_mono huniv).trans_lt hsum
  rw [measure_univ] at this
  exact lt_irrefl _ this

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X]

/-- For `i ≠ i'`, the law of `(z i, z i')` under `Measure.pi ν` is `ν i ⊗ ν i'`. -/
theorem map_eval_pair_pi (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] {i i' : ι}
    (hii : i ≠ i') :
    (Measure.pi ν).map (fun z : ι → X ↦ (z i, z i')) = (ν i).prod (ν i') := by
  have hm : Measurable fun z : ι → X ↦ (z i, z i') :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply i')
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hm (hA.prod hB)]
  set s : ι → Set X := fun k ↦ (if k = i then A else univ) ∩ (if k = i' then B else univ)
    with hs
  have e : (fun z : ι → X ↦ (z i, z i')) ⁻¹' (A ×ˢ B) = Set.pi univ s := by
    ext z
    simp only [mem_preimage, mem_prod, mem_pi, mem_univ, true_implies, hs]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simp [hii, h1]
      · by_cases hk' : k = i'
        · subst hk'; simp [hk, h2]
        · simp [hk, hk']
    · intro h
      have h1 := h i
      have h2 := h i'
      simp only [hii, Ne.symm hii, ite_true, ite_false, inter_univ, univ_inter] at h1 h2
      exact ⟨h1, h2⟩
  rw [e, Measure.pi_pi]
  have hk : ∀ k, ν k (s k) = (if k = i then ν i A else 1) * (if k = i' then ν i' B else 1) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hs, hii]
    · by_cases hki' : k = i'
      · subst hki'; simp [hs, hki]
      · simp [hs, hki, hki']
  rw [Finset.prod_congr rfl fun k _ ↦ hk k, Finset.prod_mul_distrib, Fintype.prod_ite_eq',
    Fintype.prod_ite_eq']

/-- **Good selection**: independent samples `z i ~ ν i`; for each instance
`j` an off-diagonal pair `(pair j).1 ≠ (pair j).2` and a measurable functional `F j` with
`∫∫ F j ≤ bound j`. Some choice of the samples satisfies every instance up to the factor
`2 |J|`. -/
theorem exists_good_choice (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] {J : Type*}
    [Fintype J] (pair : J → ι × ι) (F : J → X → X → ℝ≥0∞)
    (hF : ∀ j, Measurable (Function.uncurry (F j))) (bound : J → ℝ≥0∞)
    (hint : ∀ j, ∫⁻ x, ∫⁻ y, F j x y ∂ν (pair j).2 ∂ν (pair j).1 ≤ bound j)
    (hoff : ∀ j, (pair j).1 ≠ (pair j).2) :
    ∃ z : ι → X, ∀ j, F j (z (pair j).1) (z (pair j).2) ≤
      (Fintype.card J : ℝ≥0∞) * 2 * bound j := by
  have hm : ∀ j, Measurable fun z : ι → X ↦ (z (pair j).1, z (pair j).2) := fun j ↦
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  refine exists_forall_le_of_lintegral_le (Measure.pi ν)
    (fun j z ↦ F j (z (pair j).1) (z (pair j).2)) (fun j ↦ (hF j).comp (hm j)) bound fun j ↦ ?_
  have e : ∫⁻ z, F j (z (pair j).1) (z (pair j).2) ∂Measure.pi ν =
      ∫⁻ p, Function.uncurry (F j) p ∂((Measure.pi ν).map
        (fun z : ι → X ↦ (z (pair j).1, z (pair j).2))) :=
    (lintegral_map (hF j) (hm j)).symm
  rw [e, map_eval_pair_pi ν (hoff j), lintegral_prod _ (hF j).aemeasurable]
  exact hint j

omit [DecidableEq ι] in
/-- **Good selection, one-variable form**. -/
theorem exists_good_choice₁ (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] {J : Type*}
    [Fintype J] (idx : J → ι) (F : J → X → ℝ≥0∞) (hF : ∀ j, Measurable (F j))
    (bound : J → ℝ≥0∞) (hint : ∀ j, ∫⁻ x, F j x ∂ν (idx j) ≤ bound j) :
    ∃ z : ι → X, ∀ j, F j (z (idx j)) ≤ (Fintype.card J : ℝ≥0∞) * 2 * bound j := by
  refine exists_forall_le_of_lintegral_le (Measure.pi ν) (fun j z ↦ F j (z (idx j)))
    (fun j ↦ (hF j).comp (measurable_pi_apply _)) bound fun j ↦ ?_
  exact ((measurePreserving_eval ν (idx j)).lintegral_comp (hF j)).trans_le (hint j)

/-- **Good selection, mixed form**: off-diagonal two-variable instances `J` and one-variable
instances `J₁`, satisfied simultaneously by one choice (factor `2 (|J| + |J₁|)`). -/
theorem exists_good_choice_mixed (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    {J J₁ : Type*} [Fintype J] [Fintype J₁] (pair : J → ι × ι) (F : J → X → X → ℝ≥0∞)
    (hF : ∀ j, Measurable (Function.uncurry (F j))) (bound : J → ℝ≥0∞)
    (hint : ∀ j, ∫⁻ x, ∫⁻ y, F j x y ∂ν (pair j).2 ∂ν (pair j).1 ≤ bound j)
    (hoff : ∀ j, (pair j).1 ≠ (pair j).2) (idx : J₁ → ι) (F₁ : J₁ → X → ℝ≥0∞)
    (hF₁ : ∀ j, Measurable (F₁ j)) (bound₁ : J₁ → ℝ≥0∞)
    (hint₁ : ∀ j, ∫⁻ x, F₁ j x ∂ν (idx j) ≤ bound₁ j) :
    ∃ z : ι → X, (∀ j, F j (z (pair j).1) (z (pair j).2) ≤
        ((Fintype.card J + Fintype.card J₁ : ℕ) : ℝ≥0∞) * 2 * bound j) ∧
      ∀ j, F₁ j (z (idx j)) ≤ ((Fintype.card J + Fintype.card J₁ : ℕ) : ℝ≥0∞) * 2 * bound₁ j := by
  have hm : ∀ j, Measurable fun z : ι → X ↦ (z (pair j).1, z (pair j).2) := fun j ↦
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  set g : J ⊕ J₁ → (ι → X) → ℝ≥0∞ := fun j ↦ Sum.elim
    (fun j z ↦ F j (z (pair j).1) (z (pair j).2)) (fun j z ↦ F₁ j (z (idx j))) j with hg
  have hgm : ∀ j, Measurable (g j) := by
    rintro (j | j)
    · exact (hF j).comp (hm j)
    · exact (hF₁ j).comp (measurable_pi_apply _)
  obtain ⟨z, hz⟩ := exists_forall_le_of_lintegral_le (Measure.pi ν) g hgm
    (Sum.elim bound bound₁) (by
      rintro (j | j)
      · show ∫⁻ z, F j (z (pair j).1) (z (pair j).2) ∂Measure.pi ν ≤ bound j
        have e : ∫⁻ z, F j (z (pair j).1) (z (pair j).2) ∂Measure.pi ν =
            ∫⁻ p, Function.uncurry (F j) p ∂((Measure.pi ν).map
              (fun z : ι → X ↦ (z (pair j).1, z (pair j).2))) :=
          (lintegral_map (hF j) (hm j)).symm
        rw [e, map_eval_pair_pi ν (hoff j), lintegral_prod _ (hF j).aemeasurable]
        exact hint j
      · show ∫⁻ z, F₁ j (z (idx j)) ∂Measure.pi ν ≤ bound₁ j
        exact ((measurePreserving_eval ν (idx j)).lintegral_comp (hF₁ j)).trans_le (hint₁ j))
  rw [Fintype.card_sum] at hz
  exact ⟨z, fun j ↦ hz (Sum.inl j), fun j ↦ hz (Sum.inr j)⟩

end IntermediateCurvature
