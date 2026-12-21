module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Orthonormal bases adapted to a subspace

Every `r`-dimensional subspace `W` of an `n`-dimensional real inner product space has an
orthonormal basis `e : Fin n → E` whose first `r` vectors lie in `W` and whose remaining vectors
lie in `Wᗮ` (Definition 1.1 of the paper: an orthonormal basis of `W` extended to the space).
-/

@[expose] public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Existence of an orthonormal basis adapted to a subspace. -/
theorem exists_orthonormalBasis_adapted {n r : ℕ} (hn : finrank ℝ E = n)
    (W : Submodule ℝ E) (hW : finrank ℝ W = r) :
    ∃ e : OrthonormalBasis (Fin n) ℝ E,
      ∀ a : Fin n, (a.val < r → e a ∈ W) ∧ (r ≤ a.val → e a ∈ Wᗮ) := by
  classical
  have hrn : r ≤ n := hW ▸ hn ▸ Submodule.finrank_le W
  set f : OrthonormalBasis (Fin r) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  set s : Set (Fin n) := {a | a.val < r}
  let v : Fin n → E := fun a ↦ if h : a.val < r then (f ⟨a.val, h⟩ : E) else 0
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨c, hc⟩
    simp only [s, Set.mem_setOf_eq] at ha hc
    simp only [Set.domRestrict_apply, v, dif_pos ha, dif_pos hc]
    rw [← Submodule.coe_inner, orthonormal_iff_ite.mp f.orthonormal]
    simp only [Subtype.mk.injEq, Fin.ext_iff]
  obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simpa using hn)
  refine ⟨e, fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
  · rw [he a ha]; simp [v, dif_pos ha]
  · rw [Submodule.mem_orthogonal']
    intro w hw
    have hw' : (⟨w, hw⟩ : W) = ∑ i, ⟪f i, (⟨w, hw⟩ : W)⟫_ℝ • f i := (f.sum_repr' _).symm
    have hw'' : w = ∑ i, ⟪f i, (⟨w, hw⟩ : W)⟫_ℝ • (f i : E) := by
      simpa using congrArg Subtype.val hw'
    rw [hw'', inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_right]
    have hi : (i.val : ℕ) < r := i.isLt
    have hfi : (f i : E) = e ⟨i.val, lt_of_lt_of_le hi hrn⟩ := by
      rw [he _ (show (_ : ℕ) < r from hi)]; simp [v, dif_pos hi]
    rw [hfi, orthonormal_iff_ite.mp e.orthonormal, if_neg, mul_zero]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega

end IntermediateCurvature
