module

public import RicciGeometry.Covering.UniversalCoverMonodromy

/-!
# Universal cover: freeness of the monodromy and path lifting (auxiliary)

* `IsCoveringMap.joined_monodromy_mk`: a point of a fibre is joined by a path in the total space to
  its image under the monodromy of a path.
* `UCData.eq_refl_of_monodromy_eq`: a loop class at the base point of the universal cover bundle
  fixing a point of the fibre is trivial (freeness of the action).
* `UCData.eq_refl_of_monodromy_eq_of_proj`: the same at an arbitrary base point `y`, using the
  bijectivity of monodromy along a path from `x₀` to `y`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle
open scoped unitInterval

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A point of the fibre over `a` is joined in `E` to its image under the monodromy of a path
`a ⇝ b`: the lifted path. -/
theorem joined_monodromy_mk (cov : IsCoveringMap p) {a b : X} (γ : Path a b) (e : p ⁻¹' {a}) :
    Joined (e : E) (cov.monodromy (Path.Homotopic.Quotient.mk γ) e : E) := by
  rw [cov.coe_monodromy_mk]
  exact ⟨⟨cov.liftPath γ (e : E) (γ.source.trans e.2.symm),
    cov.liftPath_zero .., rfl⟩⟩

theorem joined_monodromy (cov : IsCoveringMap p) {a b : X} (q : Path.Homotopic.Quotient a b)
    (e : p ⁻¹' {a}) : Joined (e : E) (cov.monodromy q e : E) := by
  induction q using Path.Homotopic.Quotient.ind with | mk γ => exact cov.joined_monodromy_mk γ e

end IsCoveringMap

namespace RicciGeometry

universe u

namespace UCData

variable {M : Type u} [TopologicalSpace M] {D : UCData M} [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {x₀ : M}

/-- Freeness: a loop class at `x₀` whose monodromy fixes a point of the fibre is trivial. -/
theorem eq_refl_of_monodromy_eq (r : Path.Homotopic.Quotient x₀ x₀)
    (e : (D.core x₀).proj ⁻¹' {x₀})
    (h : (D.core_isCoveringMap x₀).monodromy r e = e) : r = Path.Homotopic.Quotient.refl x₀ := by
  obtain ⟨g, rfl⟩ := fibreIdent_surjective (D := D) e
  rw [monodromy_fibreIdent] at h
  have h1 : (loopElt r : UCFibre M x₀) * g = g := fibreIdent_injective h
  have h2 : (loopElt r : UCFibre M x₀) = 1 := mul_eq_right.1 h1
  have h3 : FundamentalGroup.fromPath r = (1 : FundamentalGroup M x₀) := h2
  have h4 := congrArg FundamentalGroup.toPath h3
  exact h4

/-- Freeness at an arbitrary base point `y`: a loop class at `y` whose monodromy fixes a point of the
fibre over `y` is trivial. -/
theorem eq_refl_of_monodromy_eq_of_proj {y : M} (q : Path.Homotopic.Quotient y y)
    (z : (D.core x₀).proj ⁻¹' {y})
    (h : (D.core_isCoveringMap x₀).monodromy q z = z) : q = Path.Homotopic.Quotient.refl y := by
  have cov := D.core_isCoveringMap x₀
  set δ : Path.Homotopic.Quotient x₀ y :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y) with hδ
  obtain ⟨e', he'⟩ := (cov.monodromy_bijective δ).2 z
  have hback : cov.monodromy δ.symm z = e' := by
    rw [← he', ← cov.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, cov.monodromy_refl]
    rfl
  have hr : cov.monodromy (δ.trans (q.trans δ.symm)) e' = e' := by
    rw [cov.monodromy_trans_apply, he', cov.monodromy_trans_apply, h, hback]
  have h0 := eq_refl_of_monodromy_eq _ e' hr
  have h3 : q.trans δ.symm = δ.symm := by
    have := pathQuotient_symm_trans_cancel δ (q.trans δ.symm)
    rw [h0, Path.Homotopic.Quotient.trans_refl] at this
    exact this.symm
  calc q = (q.trans δ.symm).trans δ := by
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
    _ = Path.Homotopic.Quotient.refl y := by rw [h3, Path.Homotopic.Quotient.symm_trans]

end UCData

end RicciGeometry
