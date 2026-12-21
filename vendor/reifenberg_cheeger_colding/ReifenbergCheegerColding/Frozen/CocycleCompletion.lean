--
module

public import ReifenbergCheegerColding.Cocycle.Completion

@[expose] public section
namespace ReifenbergCheegerColding

theorem indexed_cocycle_sub_of_approximate_of_one_path (n : ℕ)
    (I : {I : (a b : Fin 3) → a ≠ b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm})
    (r : {r : ℝ // 0 < r}) (ε : ℝ) (hε : 0 < ε) (hεr : ε < r.val)
    (happrox : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 r.val →
      ‖I.val c b hbc.symm (I.val b a hab.symm x) - I.val c a hac.symm x‖ < ε)
    (hone : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 r.val →
      I.val 1 0 (by decide) x ∈ Metric.ball 0 r.val →
      I.val 2 1 (by decide) (I.val 1 0 (by decide) x) ∈ Metric.ball 0 r.val →
      I.val 2 0 (by decide) x = I.val 2 1 (by decide) (I.val 1 0 (by decide) x)) :
    ReifenbergCheegerColding.indexed_cocycle n I ⟨r.val - ε, sub_pos.mpr hεr⟩ :=
--
by exact ReifenbergCheegerColding.indexed_cocycle_completion_proof n I r ε hε hεr happrox hone
--
--
end ReifenbergCheegerColding
--
