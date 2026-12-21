module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.SetTheory.Cardinal.Order

public section
namespace ReifenbergCheegerColding

/-- Choose one orientation on each unordered edge, reverse by the exact inverse,
and use identity on diagonal edges. The hypotheses are explicit ordinary
choice data; geometric consumers must produce every pair and diagonal bound. -/
theorem exists_reciprocal_isometry_family
    {J E : Type*} [PseudoEMetricSpace E]
    (R : J → J → Prop) (hsymm : ∀ i j, R i j → R j i)
    (P : J → J → (E ≃ᵢ E) → Prop)
    (hdiag : ∀ i, R i i → P i i (IsometryEquiv.refl E))
    (hpair : ∀ i j, R i j → i ≠ j →
      ∃ e : E ≃ᵢ E, P i j e ∧ P j i e.symm) :
    ∃ I : (i j : J) → R i j → E ≃ᵢ E,
      (∀ i j h, P i j (I i j h)) ∧
      (∀ i j h, I j i (hsymm i j h) = (I i j h).symm) ∧
      ∀ i h, I i i h = IsometryEquiv.refl E := by
  classical
  let : LinearOrder J := linearOrderOfSTO WellOrderingRel
  choose e he₁ he₂ using hpair
  let I : (i j : J) → R i j → E ≃ᵢ E := fun i j h =>
    if hij : i = j then IsometryEquiv.refl E
    else if i < j then e i j h hij
    else (e j i (hsymm i j h) (Ne.symm hij)).symm
  refine ⟨I, ?_, ?_, ?_⟩
  · intro i j h
    by_cases hij : i = j
    · subst j
      simpa only [I, dite_eq_left rfl] using hdiag i h
    · by_cases hlt : i < j
      · simpa only [I, dite_eq_right hij, ite_eq_left hlt] using he₁ i j h hij
      · simpa only [I, dite_eq_right hij, ite_eq_right hlt] using he₂ j i (hsymm i j h) (Ne.symm hij)
  · intro i j h
    by_cases hij : i = j
    · subst j
      simp only [I, dite_eq_left rfl]
      rfl
    · have hji : j ≠ i := (Ne.symm hij)
      by_cases hlt : i < j
      · simp only [I, dite_eq_right hij, dite_eq_right hji, ite_eq_left hlt,
          ite_eq_right (not_lt_of_gt hlt)]
      · have hjlt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hji
        simp only [I, dite_eq_right hij, dite_eq_right hji, ite_eq_right hlt,
          ite_eq_left hjlt, IsometryEquiv.symm_symm]
  · intro i h
    simp only [I, dite_eq_left rfl]

end ReifenbergCheegerColding
