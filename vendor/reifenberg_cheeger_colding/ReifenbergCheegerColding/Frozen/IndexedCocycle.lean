module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace ReifenbergCheegerColding

/-- The literal indexed cocycle condition of Gigli--Violo Definition 7.1.
Indices are target first and source second; `0, 1, 2 : Fin 3` represent
source labels `1, 2, 3`. The input supplies exactly the six reciprocal
bijections and a positive radius. No diagonal or missing graph edge is assigned. -/
def indexed_cocycle (n : ℕ)
    (I : {I : (a b : Fin 3) → a ≠ b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : Fin 3) (hab : a ≠ b), I b a hab.symm = (I a b hab).symm})
    (r : {r : ℝ // 0 < r}) : Prop :=
  ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (x : EuclideanSpace ℝ (Fin n)),
    x ∈ Metric.ball 0 r.val →
    I.val b a hab.symm x ∈ Metric.ball 0 r.val →
    I.val c b hbc.symm (I.val b a hab.symm x) ∈ Metric.ball 0 r.val →
    I.val c a hac.symm x = I.val c b hbc.symm (I.val b a hab.symm x)

end ReifenbergCheegerColding
