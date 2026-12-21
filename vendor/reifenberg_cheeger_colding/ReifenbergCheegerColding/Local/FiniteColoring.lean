module

public import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Basic

public section
open Set
namespace ReifenbergCheegerColding

/-- A finite set with at most N distinct related neighbors per point has a
coloring with N+1 colors. The relation is symmetric; reflexive pairs are ignored. -/
theorem exists_finite_coloring_of_local_card_bound
    {X : Type*} (S : Set X) (hS : S.Finite) (R : X → X → Prop)
    (hR : ∀ {x y}, R x y → R y x) (N : ℕ)
    (hcard : ∀ x ∈ S, {y | y ∈ S ∧ y ≠ x ∧ R x y}.ncard ≤ N) :
    ∃ c : X → Fin (N + 1),
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y → c x ≠ c y := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | @insert a S ha hS ih =>
    have hsmall : ∀ x ∈ S, {y | y ∈ S ∧ y ≠ x ∧ R x y}.ncard ≤ N := by
      intro x hx
      apply le_trans _ (hcard x (mem_insert_of_mem a hx))
      exact Set.ncard_le_ncard (fun y hy => ⟨mem_insert_of_mem a hy.1, hy.2⟩)
        ((hS.insert a).subset (fun _ hy => hy.1))
    obtain ⟨c, hc⟩ := ih hsmall
    let B : Set X := {y | y ∈ S ∧ y ≠ a ∧ R a y}
    have hBfin : B.Finite := hS.subset (fun _ hy => hy.1)
    have hBcard : B.ncard ≤ N := by
      apply le_trans _ (hcard a (mem_insert a S))
      exact Set.ncard_le_ncard (fun y hy => ⟨mem_insert_of_mem a hy.1, hy.2⟩)
        ((hS.insert a).subset (fun _ hy => hy.1))
    have himage : (c '' B).ncard < (Set.univ : Set (Fin (N + 1))).ncard := by
      have hb := (Set.ncard_image_le hBfin (f := c)).trans hBcard
      simpa using (Nat.lt_succ_of_le hb)
    obtain ⟨k, _, hk⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard himage
    refine ⟨Function.update c a k, ?_⟩
    intro x hx y hy hxy hr
    by_cases hxa : x = a
    · subst x
      have hya : y ≠ a := Ne.symm hxy
      have hyS : y ∈ S := (mem_insert_iff.mp hy).resolve_left hya
      have hky : k ≠ c y := by
        intro heq
        exact hk ⟨y, ⟨hyS, hya, hr⟩, heq.symm⟩
      simpa only [Function.update_self, Function.update_of_ne hya] using hky
    · by_cases hya : y = a
      · subst y
        have hxS : x ∈ S := (mem_insert_iff.mp hx).resolve_left hxa
        have hxk : c x ≠ k := by
          intro heq
          exact hk ⟨x, ⟨hxS, hxa, hR hr⟩, heq⟩
        simpa only [Function.update_self, Function.update_of_ne hxa] using hxk
      · have hxS : x ∈ S := (mem_insert_iff.mp hx).resolve_left hxa
        have hyS : y ∈ S := (mem_insert_iff.mp hy).resolve_left hya
        simpa only [Function.update_of_ne hxa, Function.update_of_ne hya] using
          hc x hxS y hyS hxy hr

end ReifenbergCheegerColding
