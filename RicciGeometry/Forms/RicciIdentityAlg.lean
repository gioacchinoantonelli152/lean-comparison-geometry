module

public import RicciGeometry.Forms.Algebra

/-!
# Algebra for the Ricci identity on forms

`derivAct` is a Lie-algebra representation up to sign:
`derivAct A (derivAct B α) - derivAct B (derivAct A α) = derivAct (B ∘ A - A ∘ B) α`
(`derivAct_derivAct_sub`), and the chart-level antisymmetrization `ricciChartAlg` used in
`RicciGeometry/Forms/RicciIdentity.lean`.
-/

@[expose] public section

noncomputable section

open Function
namespace RicciGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℕ}

theorem derivAct_derivAct_sub (A B : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct A (derivAct B α) - derivAct B (derivAct A α) =
      derivAct (B.comp A - A.comp B) α := by
  classical
  ext m
  simp only [ContinuousAlternatingMap.sub_apply, derivAct_apply]
  set t : (V →L[ℝ] V) → (V →L[ℝ] V) → Fin p → Fin p → ℝ := fun A B i j ↦
    α (update (update m i (A (m i))) j (B (update m i (A (m i)) j))) with ht
  have hsw : ∀ A B i j, i ≠ j → t A B i j = t B A j i := fun A B i j hij ↦ by
    simp only [ht]
    rw [update_of_ne hij.symm, update_of_ne hij, update_comm hij]
  have hdiag : ∀ A B i, t A B i i = α (update m i (B (A (m i)))) := fun A B i ↦ by
    simp only [ht]
    rw [update_self, update_idem]
  have e1 : ∑ i, ∑ j, t A B i j - ∑ i, ∑ j, t B A i j =
      ∑ i, ∑ j, (t A B i j - t B A j i) := by
    rw [Finset.sum_comm (f := fun i j ↦ t B A i j)]
    simp only [← Finset.sum_sub_distrib]
  have e2 : ∀ i, ∑ j, (t A B i j - t B A j i) =
      α (update m i (B (A (m i)))) - α (update m i (A (B (m i)))) := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · rw [hdiag, hdiag]
    · intro j _ hj
      rw [hsw A B i j (Ne.symm hj), sub_self]
    · intro h; exact absurd (Finset.mem_univ i) h
  have e3 : ∀ i, α (update m i ((B.comp A - A.comp B) (m i))) =
      α (update m i (B (A (m i)))) - α (update m i (A (B (m i)))) := fun i ↦ by
    have := ContinuousAlternatingMap.map_update_sub α m i (B (A (m i))) (A (B (m i)))
    simp
  rw [Finset.sum_congr rfl fun i _ ↦ e3 i, Finset.sum_sub_distrib]
  rw [show (∑ i, ∑ j, t A B i j) - ∑ i, ∑ j, t B A i j = _ from e1]
  rw [Finset.sum_congr rfl fun i _ ↦ e2 i, Finset.sum_sub_distrib]

theorem derivAct_sub (A B : V →L[ℝ] V) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    derivAct (A - B) α = derivAct A α - derivAct B α := by
  rw [sub_eq_add_neg, derivAct_add, derivAct_neg, ← sub_eq_add_neg]

/-- Antisymmetrization of the chart expression of the second covariant derivative. -/
theorem ricciChartAlg (a : V [⋀^Fin p]→L[ℝ] ℝ) (d1 : V →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ))
    (S : V → V → (V [⋀^Fin p]→L[ℝ] ℝ)) (hS : ∀ u v, S u v = S v u)
    (G : V →L[ℝ] (V →L[ℝ] V)) (hG : ∀ u v, G u v = G v u) (Dg : V → V → (V →L[ℝ] V)) (u v : V) :
    (S u v - derivAct (Dg u v) a - derivAct (G v) (d1 u) -
        derivAct (G u) (d1 v - derivAct (G v) a) - (d1 (G u v) - derivAct (G (G u v)) a)) -
      (S v u - derivAct (Dg v u) a - derivAct (G u) (d1 v) -
        derivAct (G v) (d1 u - derivAct (G u) a) - (d1 (G v u) - derivAct (G (G v u)) a)) =
    -derivAct (Dg u v - Dg v u + (G u).comp (G v) - (G v).comp (G u)) a := by
  rw [hG v u, hS v u]
  have hc := derivAct_derivAct_sub (G u) (G v) a
  rw [derivAct_sub] at hc
  rw [derivAct_sub, derivAct_add, derivAct_sub, derivAct_sub_right, derivAct_sub_right]
  rw [sub_eq_iff_eq_add] at hc
  rw [hc]
  abel

end RicciGeometry
