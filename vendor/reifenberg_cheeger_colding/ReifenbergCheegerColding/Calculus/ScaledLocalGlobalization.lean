module

public import ReifenbergCheegerColding.Calculus.UniformLocalGlobalization
public import ReifenbergCheegerColding.Calculus.HomeomorphDilation
import Mathlib.Tactic.NormNum

public section
open Set
open scoped ContDiff
namespace ReifenbergCheegerColding

/-- Positive-scale smooth globalization in operator norms, with constants fixed
before the scale, sets and map. The optional second-order estimates hold for
the same homeomorphism already constructed from first-order data. -/
theorem exists_scaled_local_cutoff_homeomorph (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ δ < 1 ∧
      ∀ t : ℝ, 0 < t →
      ∀ U V : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded U → IsOpen V →
        (∀ x ∈ closure U, ∀ y ∉ V, η * t ≤ dist x y) →
        ∀ H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ ∞ H V → ∀ ε : ℝ, 0 ≤ ε → ε < δ →
          (∀ x ∈ V, ‖H x - x‖ ≤ ε * t ∧
            ‖fderiv ℝ H x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ ε) →
          ∃ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
            ContDiff ℝ ∞ (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
            ContDiff ℝ ∞ (h.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
            (∀ x ∈ closure U, h x = H x) ∧ (∀ x ∉ V, h x = x) ∧
            (∀ x ∈ V, H x = x → h x = x) ∧
            (∀ x, ‖h x - x‖ ≤ D * ε * t ∧
              ‖fderiv ℝ (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
                ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ D * ε ∧
              ‖h.symm x - x‖ ≤ D * ε * t ∧
              ‖fderiv ℝ (h.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
                ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ D * ε) ∧
            ((∀ x ∈ V, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ ε / t) →
              ∀ x, ‖fderiv ℝ (fderiv ℝ
                (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ D * ε / t ∧
                ‖fderiv ℝ (fderiv ℝ
                (h.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) x‖ ≤ D * ε / t) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨D, δ, hD, hδ, hδone, hunit⟩ := exists_uniform_local_cutoff_homeomorph n η hη
  refine ⟨D, δ, hD, hδ, hδone, ?_⟩
  intro t ht U V hU hV hsep H hH ε hε hsmall hbound
  let d : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
  let U₀ : Set E := d ⁻¹' U
  let V₀ : Set E := d ⁻¹' V
  let H₀ : E → E := fun x => t⁻¹ • H (t • x)
  have hU₀ : Bornology.IsBounded U₀ := by
    have hb : Bornology.IsBounded (d.symm '' U) :=
      (lipschitzWith_smul t⁻¹).isBounded_image hU
    simpa only [d.image_symm] using hb
  have hV₀ : IsOpen V₀ := hV.preimage d.continuous
  have hsep₀ : ∀ x ∈ closure U₀, ∀ y ∉ V₀, η ≤ dist x y := by
    intro x hx y hy
    have hx' : d x ∈ closure U := by
      change x ∈ d ⁻¹' closure U
      rw [d.preimage_closure]
      exact hx
    have h := hsep (d x) hx' (d y) hy
    change η * t ≤ dist (t • x) (t • y) at h
    rw [dist_smul₀, Real.norm_of_nonneg ht.le] at h
    exact le_of_mul_le_mul_left (by simpa only [mul_comm η t] using h) ht
  have hH₀ : ContDiffOn ℝ ∞ H₀ V₀ := by
    exact (hH.comp (contDiff_id.const_smul t).contDiffOn
      (fun _ hx => hx)).const_smul t⁻¹
  have hHtwo (x : E) (hx : x ∈ V₀) : ContDiffAt ℝ 2 H (t • x) :=
    (hH.contDiffAt (hV.mem_nhds hx)).of_le (by norm_num)
  have hbound₀ : ∀ x ∈ V₀, ‖H₀ x - x‖ ≤ ε ∧
      ‖fderiv ℝ H₀ x - ContinuousLinearMap.id ℝ E‖ ≤ ε := by
    intro x hx
    obtain ⟨hz, hf, _⟩ := norm_normalized_map_derivatives H t ht x (hHtwo x hx)
    refine ⟨?_, ?_⟩
    · change ‖t⁻¹ • H (t • x) - x‖ ≤ ε
      rw [hz]
      calc
        t⁻¹ * ‖H (t • x) - t • x‖ ≤ t⁻¹ * (ε * t) :=
          mul_le_mul_of_nonneg_left (hbound (t • x) hx).1 (inv_nonneg.mpr ht.le)
        _ = ε := by
          rw [mul_comm ε t, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    · change ‖fderiv ℝ (fun y => t⁻¹ • H (t • y)) x -
          ContinuousLinearMap.id ℝ E‖ ≤ ε
      rw [hf]
      exact (hbound (t • x) hx).2
  obtain ⟨h, hh, hhi, hagree, hoff, hfixed, hbudgets, hsecond⟩ :=
    hunit U₀ V₀ hU₀ hV₀ hsep₀ H₀ hH₀ ε hε hsmall hbound₀
  obtain ⟨g, hformula, _, hg, hgi, hscale, hiscale⟩ :=
    exists_dilated_smooth_homeomorph h t ht hh hhi
  have hmem (x : E) (hx : x ∈ V) : t⁻¹ • x ∈ V₀ := by
    change t • (t⁻¹ • x) ∈ V
    simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using hx
  refine ⟨g, hg, hgi, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx₀ : t⁻¹ • x ∈ closure U₀ := by
      change t⁻¹ • x ∈ closure (d ⁻¹' U)
      rw [← d.preimage_closure]
      change t • (t⁻¹ • x) ∈ closure U
      simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using hx
    rw [hformula x, hagree _ hx₀]
    change t • (t⁻¹ • H (t • (t⁻¹ • x))) = H x
    simp only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  · intro x hx
    have hx₀ : t⁻¹ • x ∉ V₀ := by
      intro hx₀
      apply hx
      change t • (t⁻¹ • x) ∈ V at hx₀
      simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using hx₀
    rw [hformula x, hoff _ hx₀]
    simp only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  · intro x hx hfix
    have hfix₀ : H₀ (t⁻¹ • x) = t⁻¹ • x := by
      change t⁻¹ • H (t • (t⁻¹ • x)) = t⁻¹ • x
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, hfix]
    rw [hformula x, hfixed _ (hmem x hx) hfix₀]
    simp only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  · intro x
    obtain ⟨hz, hf, hiz, hif⟩ := hbudgets (t⁻¹ • x)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hscale x).1]
      simpa only [mul_comm t (D * ε)] using mul_le_mul_of_nonneg_left hz ht.le
    · rw [(hscale x).2.1]
      exact hf
    · rw [(hiscale x).1]
      simpa only [mul_comm t (D * ε)] using mul_le_mul_of_nonneg_left hiz ht.le
    · rw [(hiscale x).2.1]
      exact hif
  · intro hHsecond
    have hHsecond₀ : ∀ x ∈ V₀, ‖fderiv ℝ (fderiv ℝ H₀) x‖ ≤ ε := by
      intro x hx
      obtain ⟨_, _, hs⟩ := norm_normalized_map_derivatives H t ht x (hHtwo x hx)
      change ‖fderiv ℝ (fderiv ℝ (fun y => t⁻¹ • H (t • y))) x‖ ≤ ε
      rw [hs]
      simpa only [mul_comm] using (le_div_iff₀ ht).mp (hHsecond (t • x) hx)
    intro x
    obtain ⟨hf, hi⟩ := hsecond hHsecond₀ (t⁻¹ • x)
    constructor
    · rw [(hscale x).2.2]
      simpa only [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr ht.le)
    · rw [(hiscale x).2.2]
      simpa only [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr ht.le)

end ReifenbergCheegerColding
