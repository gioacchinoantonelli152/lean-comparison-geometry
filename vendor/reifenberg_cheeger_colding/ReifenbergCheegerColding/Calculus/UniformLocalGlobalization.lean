module

public import ReifenbergCheegerColding.Calculus.PrescribedCutoff
public import ReifenbergCheegerColding.Calculus.CutoffHomeomorph
public import ReifenbergCheegerColding.Calculus.CutoffBudgets
import Mathlib.Tactic.Positivity

public section
open Set
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- Unit-scale smooth globalization with constants fixed before the sets and
map. First-order data suffice for the constructed map; a second-order input
bound additionally controls that same map and its inverse. This uses operator
norms and does not assert the full scaled coordinate-norm source lemma. -/
theorem exists_uniform_local_cutoff_homeomorph (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ δ < 1 ∧
      ∀ U V : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded U → IsOpen V →
        (∀ x ∈ closure U, ∀ y ∉ V, η ≤ dist x y) →
        ∀ H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ ∞ H V → ∀ ε : ℝ, 0 ≤ ε → ε < δ →
          (∀ x ∈ V, ‖H x - x‖ ≤ ε ∧
            ‖fderiv ℝ H x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ ε) →
          ∃ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
            ContDiff ℝ ∞ (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
            ContDiff ℝ ∞ (h.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
            (∀ x ∈ closure U, h x = H x) ∧ (∀ x ∉ V, h x = x) ∧
            (∀ x ∈ V, H x = x → h x = x) ∧
            (∀ x, ‖h x - x‖ ≤ D * ε ∧
              ‖fderiv ℝ (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
                ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ D * ε ∧
              ‖h.symm x - x‖ ≤ D * ε ∧
              ‖fderiv ℝ (h.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
                ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ D * ε) ∧
            ((∀ x ∈ V, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ ε) →
              ∀ x, ‖fderiv ℝ (fderiv ℝ
                (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ D * ε ∧
                ‖fderiv ℝ (fderiv ℝ
                (h.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ D * ε) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C, hC, hcut⟩ := exists_cutoff_supported_in_separated_set n η hη
  have hδ : 0 < 1 / (2 * (C + 1)) := by positivity
  obtain ⟨_, hδone, hD, _⟩ := cutoff_inverse_budgets_le C 0 hC.le le_rfl hδ
  refine ⟨8 * (3 * C + 1), 1 / (2 * (C + 1)), hD, hδ, hδone, ?_⟩
  intro U V hU hV hsep H hH ε hε hsmall hbound
  obtain ⟨χ, hχ, hχrange, hplateau, hs, _, hχderiv⟩ := hcut U V hU hsep
  obtain ⟨_, _, _, hsmall', hzero, hfirst, hsecond, hinvfirst, hinvsecond⟩ :=
    cutoff_inverse_budgets_le C ε hC.le hε hsmall
  have hHlocal (x : E) (hx : x ∈ tsupport χ) : ContDiffAt ℝ ∞ H x :=
    hH.contDiffAt (hV.mem_nhds (hs hx))
  obtain ⟨h, hformula, hh, hhi, hoff, hagree, hfixed, hbounds⟩ :=
    exists_smooth_cutoff_homeomorph_with_first_derivative_bounds
      χ H C ε hε hsmall' hχ hHlocal hχrange
      (fun x => (hχderiv x).1) (fun x hx => hbound x (hs hx))
  refine ⟨h, hh, hhi, (fun x hx => hagree x (hplateau x hx)),
    (fun x hx => hoff x (fun hc => hx (hs hc))),
    (fun x _ hx => hfixed x hx), ?_, ?_⟩
  · intro x
    obtain ⟨hz, hf, hiz, hif⟩ := hbounds x
    exact ⟨hz.trans hzero, hf.trans hfirst, hiz.trans hzero, hif.trans hinvfirst⟩
  · intro hHsecond
    obtain ⟨g, gformula, _, _, _, _, _, gbounds⟩ :=
      exists_smooth_cutoff_homeomorph_with_second_derivative_bounds
        χ H C ε hε hsmall' hχ hHlocal hχrange hχderiv
        (fun x hx => ⟨(hbound x (hs hx)).1, (hbound x (hs hx)).2,
          hHsecond x (hs hx)⟩)
    have gh : g = h := by
      apply Homeomorph.ext
      intro x
      exact (gformula x).trans (hformula x).symm
    subst g
    intro x
    exact ⟨(gbounds x).2.2.1.trans hsecond, (gbounds x).2.2.2.2.2.trans hinvsecond⟩

end ReifenbergCheegerColding
