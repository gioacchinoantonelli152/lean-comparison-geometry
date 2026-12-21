module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Set.Operations

public section
open Set
namespace ReifenbergCheegerColding

/-- Algebraic support, preservation and path identities for postcomposing the
third edge by an actual cutoff equivalence. These conditional identities do
not produce the cutoff, its estimates, or the geometric agreement domain. -/
theorem equiv_postcomp_local_modification_properties
    {E : Type*} (A B C F : E ≃ E) (U W : Set E)
    (hoff : ∀ z ∉ (fun x => C (A x)) '' U ∩ U, F z = z)
    (hfixed : ∀ z ∈ (fun x => C (A x)) '' U ∩ U,
      B (A.symm (C.symm z)) = z → F z = z)
    (hagree : ∀ z ∈ (fun x => C (A x)) '' W ∩ W,
      F z = B (A.symm (C.symm z))) :
    (∀ y ∉ A '' U, F (C y) = C y) ∧
    (∀ x, C (A x) = B x → F (C (A x)) = C (A x)) ∧
    (∀ x ∈ W, C (A x) ∈ W → F (C (A x)) = B x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    apply hoff
    intro hz
    obtain ⟨x, hx, heq⟩ := hz.1
    exact hy ⟨x, hx, C.injective heq⟩
  · intro x hpath
    by_cases hz : C (A x) ∈ (fun x => C (A x)) '' U ∩ U
    · apply hfixed _ hz
      simpa only [C.symm_apply_apply, A.symm_apply_apply] using hpath.symm
    · exact hoff _ hz
  · intro x hx hz
    have hmem : C (A x) ∈ (fun x => C (A x)) '' W ∩ W :=
      ⟨⟨x, hx, rfl⟩, hz⟩
    simpa only [C.symm_apply_apply, A.symm_apply_apply] using hagree _ hmem

end ReifenbergCheegerColding
