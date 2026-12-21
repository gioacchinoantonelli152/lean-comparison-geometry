module

public import RicciGeometry.Topology.SardLinear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Straightening a submersion onto `ℝ`

`exists_straightening`: if `u : E → ℝ` is `C^∞` on an open set `S` and `Du(x) ≠ 0`, then near `x`
there is a `C^∞` chart `H : V → W ⊆ ℝ × E'` (any `E'` with `dim E' = dim E - 1`) whose first
coordinate is `u`, with a `C^∞` inverse `G : W → V`. Built from Mathlib's inverse function theorem
(`ContDiffAt.toOpenPartialHomeomorph`, `OpenPartialHomeomorph.contDiffAt_symm`), restricting the
source to the open set where `DH` is invertible.
-/

@[expose] public section

namespace RicciGeometry

open Set Filter Module
open scoped Topology ContDiff

theorem exists_straightening {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (hdim : finrank ℝ E = finrank ℝ E' + 1) {u : E → ℝ} {S : Set E} (hS : IsOpen S)
    (hu : ContDiffOn ℝ ∞ u S) {x : E} (hx : x ∈ S) (hux : fderiv ℝ u x ≠ 0) :
    ∃ (V : Set E) (W : Set (ℝ × E')) (H : E → ℝ × E') (G : ℝ × E' → E),
      IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧ IsOpen W ∧ ContDiffOn ℝ ∞ G W ∧
      (∀ z ∈ V, (H z).1 = u z ∧ H z ∈ W ∧ G (H z) = z) ∧
      (∀ p ∈ W, G p ∈ V ∧ H (G p) = p) := by
  obtain ⟨Φ, hΦ⟩ := exists_equivProd_fst_eq (fderiv ℝ u x) hux hdim
  set L : E →L[ℝ] E' := (ContinuousLinearMap.snd ℝ ℝ E').comp (Φ : E →L[ℝ] ℝ × E')
  let H : E → ℝ × E' := fun z => (u z, L z)
  have hHS : ContDiffOn ℝ ∞ H S := hu.prodMk L.contDiff.contDiffOn
  have hHx : HasFDerivAt H (Φ : E →L[ℝ] ℝ × E') x := by
    have hu' : HasFDerivAt u (fderiv ℝ u x) x :=
      ((hu.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    convert hu'.prodMk L.hasFDerivAt using 1
    ext v <;> simp [hΦ, L]
  have hcd : ContDiffAt ℝ ∞ H x := hHS.contDiffAt (hS.mem_nhds hx)
  let P := hcd.toOpenPartialHomeomorph H hHx (by simp)
  have hfdc : ContinuousOn (fderiv ℝ H) S :=
    hHS.continuousOn_fderiv_of_isOpen hS (by exact_mod_cast le_top)
  set V := P.source ∩ (S ∩ fderiv ℝ H ⁻¹' range ((↑) : (E ≃L[ℝ] ℝ × E') → E →L[ℝ] ℝ × E'))
  have hVo : IsOpen V :=
    P.open_source.inter (hfdc.isOpen_inter_preimage hS ContinuousLinearEquiv.isOpen)
  have hxV : x ∈ V := ⟨hcd.mem_toOpenPartialHomeomorph_source hHx _, hx, Φ, hHx.fderiv.symm⟩
  refine ⟨V, P '' V, H, P.symm, hVo, hxV, fun z hz => hz.2.1,
    P.isOpen_image_of_subset_source hVo inter_subset_left, ?_, ?_, ?_⟩
  · rintro p ⟨z, hz, rfl⟩
    obtain ⟨e, he⟩ := hz.2.2
    have hz' : P.symm (P z) = z := P.left_inv hz.1
    have hHz : HasFDerivAt H (e : E →L[ℝ] ℝ × E') z := by
      rw [he]
      exact ((hHS.contDiffAt (hS.mem_nhds hz.2.1)).differentiableAt (by simp)).hasFDerivAt
    refine (P.contDiffAt_symm (f₀' := e) (P.map_source hz.1) ?_ ?_).contDiffWithinAt
    · rw [hz']; exact hHz
    · rw [hz']; exact hHS.contDiffAt (hS.mem_nhds hz.2.1)
  · intro z hz
    exact ⟨rfl, mem_image_of_mem P hz, P.left_inv hz.1⟩
  · rintro p ⟨z, hz, rfl⟩
    rw [P.left_inv hz.1]
    exact ⟨hz, rfl⟩

end RicciGeometry
