module

public import ReifenbergCheegerColding.Frozen.IndexedCocycle

public section
open Metric
namespace ReifenbergCheegerColding

variable (n : ℕ)
    (I : {I : (a b : Fin 3) → a ≠ b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm})

/-- The literal indexed law restricts to any smaller positive radius. -/
theorem indexed_cocycle_mono (r s : {r : ℝ // 0 < r}) (hsr : s.val ≤ r.val)
    (hI : indexed_cocycle n I r) : indexed_cocycle n I s := by
  intro a b c hab hbc hac x hx hba hcb
  exact hI a b c hab hbc hac x (ball_subset_ball hsr hx)
    (ball_subset_ball hsr hba) (ball_subset_ball hsr hcb)

/-- A path law reverses along the same three points using actual reciprocal
bijections (Remark7.3); this does not invert an arbitrary single raw map. -/
theorem indexed_cocycle_path_reverse
    (r : {r : ℝ // 0 < r}) (a b c : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hone : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ ball 0 r.val →
      I.val b a hab.symm x ∈ ball 0 r.val →
      I.val c b hbc.symm (I.val b a hab.symm x) ∈ ball 0 r.val →
      I.val c a hac.symm x = I.val c b hbc.symm (I.val b a hab.symm x)) :
    ∀ z : EuclideanSpace ℝ (Fin n), z ∈ ball 0 r.val →
      I.val b c hbc z ∈ ball 0 r.val →
      I.val a b hab (I.val b c hbc z) ∈ ball 0 r.val →
      I.val a c hac z = I.val a b hab (I.val b c hbc z) := by
  intro z hz hy hx
  let x := I.val a b hab (I.val b c hbc z)
  have hba : I.val b a hab.symm x = I.val b c hbc z := by
    dsimp only [x]
    rw [I.property a b hab, Equiv.symm_apply_apply]
  have hcb : I.val c b hbc.symm (I.val b a hab.symm x) = z := by
    rw [hba, I.property b c hbc, Equiv.symm_apply_apply]
  have hm : I.val b a hab.symm x ∈ ball 0 r.val := by rw [hba]; exact hy
  have he : I.val c b hbc.symm (I.val b a hab.symm x) ∈ ball 0 r.val := by
    rw [hcb]
    exact hz
  have h := hone x hx hm he
  rw [hcb] at h
  have hh := congrArg (I.val a c hac) h
  rw [I.property a c hac, Equiv.apply_symm_apply] at hh
  exact hh.symm

end ReifenbergCheegerColding
