module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

public section
namespace ReifenbergCheegerColding

/-- Three actual forward edges determine a reciprocal off-diagonal family.
No diagonal values, missing edges, or cocycle equations are assumed. -/
theorem exists_reciprocal_fin3_family {E : Type*} (A B C : E ≃ E) :
    ∃ I : {I : (a b : Fin 3) → a ≠ b → (E ≃ E) //
        ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm},
      I.val 1 0 (by decide) = A ∧ I.val 2 0 (by decide) = B ∧
      I.val 2 1 (by decide) = C := by
  let K : (a b : Fin 3) → a ≠ b → E ≃ E
    | ⟨0, _⟩, ⟨0, _⟩, hab => (hab rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩, _ => A.symm
    | ⟨0, _⟩, ⟨2, _⟩, _ => B.symm
    | ⟨1, _⟩, ⟨0, _⟩, _ => A
    | ⟨1, _⟩, ⟨1, _⟩, hab => (hab rfl).elim
    | ⟨1, _⟩, ⟨2, _⟩, _ => C.symm
    | ⟨2, _⟩, ⟨0, _⟩, _ => B
    | ⟨2, _⟩, ⟨1, _⟩, _ => C
    | ⟨2, _⟩, ⟨2, _⟩, hab => (hab rfl).elim
    | ⟨a + 3, ha⟩, _, _ => False.elim (by omega)
    | _, ⟨b + 3, hb⟩, _ => False.elim (by omega)
  have hK : ∀ (a b : Fin 3) (hab : a ≠ b), K b a hab.symm = (K a b hab).symm := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact A.symm_symm.symm
    · exact B.symm_symm.symm
    · rfl
    · exact (hab rfl).elim
    · exact C.symm_symm.symm
    · rfl
    · rfl
    · exact (hab rfl).elim
  exact ⟨⟨K, hK⟩, rfl, rfl, rfl⟩

end ReifenbergCheegerColding
