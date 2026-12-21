--
module

public import ReifenbergCheegerColding.Cocycle.GlobalModification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section
open scoped ContDiff
namespace ReifenbergCheegerColding

theorem exists_smooth_global_cocycle_modification :
    ∀ (n M : ℕ), ∃ C βbar : ℝ, 0 < C ∧ 0 < βbar ∧
    ∀ (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : 3 ≤ N) (hNM : N ≤ M)
      {J : Type*} [Countable J] (G : SimpleGraph J) (c : J → Fin N)
      (hproper : ∀ a b : J, G.Adj a b → c a ≠ c b)
      (hnbr : ∀ a : J, Set.InjOn c (G.neighborSet a))
      (A : {A : (a b : J) → G.Adj a b →
          (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
        ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
      (hB : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
        ((A.val j₃ j₂ h₃₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
          ((A.val j₂ j₁ h₂₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
            Metric.ball 0 (8 * t)) ∩ Metric.ball 0 (9 * t)).Nonempty → G.Adj j₃ j₁)
      (β : ℝ) (hβ₀ : 0 ≤ β) (hβ : β < βbar)
      (hC : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂) (h₃₁ : G.Adj j₃ j₁)
        (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (10 * t) →
        ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ β * t),
    ∃ F : {F : (a b : J) → G.Adj a b →
          (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
        ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm},
      (∀ (a b : J) (hab : G.Adj a b),
        ContDiff ℝ ∞ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
      (∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
        ‖F.val a b hab x - A.val a b hab x‖ ≤ C * β * t ∧
        ‖fderiv ℝ (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          fderiv ℝ (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖
            ≤ C * β ∧
        ‖fderiv ℝ (fderiv ℝ
            (F.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x -
          fderiv ℝ (fderiv ℝ
            (A.val a b hab : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖
            ≤ C * β / t) ∧
      (∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
        ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 (8 * t) →
          F.val j₂ j₁ h₂₁ x ∈ Metric.ball 0 (8 * t) →
          F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x) ∈ Metric.ball 0 (8 * t) →
          ∃ h₃₁ : G.Adj j₃ j₁,
            F.val j₃ j₁ h₃₁ x = F.val j₃ j₂ h₃₂ (F.val j₂ j₁ h₂₁ x)) :=
--
by exact ReifenbergCheegerColding.smooth_global_cocycle_modification_proof
--
--

end ReifenbergCheegerColding
--
