module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section
namespace ReifenbergCheegerColding

/-- An actual strict Lipschitz perturbation of identity is globally bijective,
with quantitative two-sided metric bounds. This constructs the inverse rather
than assuming it; differentiable consumers must prove the Lipschitz premise. -/
theorem exists_equiv_of_lipschitz_perturbation
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (g : E → E) (c : NNReal) (hc : c < 1) (hg : LipschitzWith c g) :
    ∃ e : E ≃ E, (∀ x, e x = x + g x) ∧
      (∀ x y, (1 - (c : ℝ)) * dist x y ≤ dist (e x) (e y)) ∧
      (∀ x y, dist (e x) (e y) ≤ (1 + (c : ℝ)) * dist x y) ∧
      ∀ y, dist (e.symm y) y = ‖g (e.symm y)‖ := by
  let f : E → E := fun x => x + g x
  have hlow (x y : E) : (1 - (c : ℝ)) * dist x y ≤ dist (f x) (f y) := by
    have heq : x - y = (f x - f y) - (g x - g y) := by dsimp only [f]; abel
    have hh : dist x y ≤ dist (f x) (f y) + dist (g x) (g y) := by
      simp only [dist_eq_norm]
      rw [heq]
      exact norm_sub_le _ _
    have hg' := hg.dist_le_mul x y
    nlinarith only [hh, hg']
  have hup (x y : E) : dist (f x) (f y) ≤ (1 + (c : ℝ)) * dist x y := by
    have heq : f x - f y = (x - y) + (g x - g y) := by dsimp only [f]; abel
    have hh : dist (f x) (f y) ≤ dist x y + dist (g x) (g y) := by
      simp only [dist_eq_norm]
      rw [heq]
      exact norm_add_le _ _
    have hg' := hg.dist_le_mul x y
    nlinarith only [hh, hg']
  have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
  have hinj : Function.Injective f := by
    intro x y hxy
    have hh := hlow x y
    rw [hxy, dist_self] at hh
    have hd : dist x y ≤ 0 := by nlinarith only [hh, hc']
    exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  have hsurj : Function.Surjective f := by
    intro y
    let T : E → E := fun x => y - g x
    have hT : ContractingWith c T := ⟨hc, LipschitzWith.of_dist_le_mul fun x z => by
      change dist (y - g x) (y - g z) ≤ (c : ℝ) * dist x z
      rw [dist_eq_norm]
      have heq : (y - g x) - (y - g z) = g z - g x := by abel
      rw [heq, ← dist_eq_norm, dist_comm]
      exact hg.dist_le_mul x z⟩
    let x := hT.fixedPoint T
    have hx : y - g x = x := hT.fixedPoint_isFixedPt
    refine ⟨x, ?_⟩
    change x + g x = y
    calc
      x + g x = (y - g x) + g x := congrArg (fun z => z + g x) hx.symm
      _ = y := sub_add_cancel y (g x)
  let e : E ≃ E := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e, fun _ => rfl, hlow, hup, ?_⟩
  intro y
  have hy : e.symm y + g (e.symm y) = y := e.apply_symm_apply y
  calc
    dist (e.symm y) y = dist (e.symm y) (e.symm y + g (e.symm y)) :=
      congrArg (dist (e.symm y)) hy.symm
    _ = ‖g (e.symm y)‖ := by
      rw [dist_eq_norm]
      have heq : e.symm y - (e.symm y + g (e.symm y)) = -g (e.symm y) := by abel
      rw [heq, norm_neg]

end ReifenbergCheegerColding
