module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Smooth Gram-Schmidt for a smooth family of inner products

For an open `U ⊆ E` and a `C^∞` family `G : U → (E →L E →L ℝ)` of symmetric positive definite
bilinear forms and a sequence `b : ℕ → E` with `b k ∉ span (b '' Iio k)` for `k < N`, the
Gram-Schmidt recursion produces `C^∞` maps `a k : E → E` (`k < N`) with
`G y (a j y) (a k y) = δ_{jk}` on `U` (`exists_smooth_gramSchmidt`).
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Step

variable {U : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- The unnormalised Gram-Schmidt vector `b - ∑_{j<m} G(b, a_j) a_j`. -/
def gsVec (G : E → E →L[ℝ] E →L[ℝ] ℝ) (a : ℕ → E → E) (b : E) (m : ℕ) (y : E) : E :=
  b - ∑ j ∈ Finset.range m, G y b (a j y) • a j y

theorem contDiffOn_gsVec (hG : ContDiffOn ℝ ∞ G U) {a : ℕ → E → E}
    (ha : ∀ k, ContDiffOn ℝ ∞ (a k) U) (b : E) (m : ℕ) :
    ContDiffOn ℝ ∞ (gsVec G a b m) U := by
  unfold gsVec
  refine contDiffOn_const.sub (ContDiffOn.sum fun j _ ↦ ?_)
  exact (((hG.clm_apply contDiffOn_const).clm_apply (ha j))).smul (ha j)

theorem inner_gsVec_eq_zero {y : E} {a : ℕ → E → E} {m : ℕ}
    (horth : ∀ j < m, ∀ k < m, G y (a j y) (a k y) = if j = k then 1 else 0) {k : ℕ} (hk : k < m)
    (b : E) : G y (gsVec G a b m y) (a k y) = 0 := by
  unfold gsVec
  rw [map_sub, sub_apply, map_sum, sum_apply]
  have : ∀ j ∈ Finset.range m, (G y (G y b (a j y) • a j y)) (a k y) =
      if j = k then G y b (a j y) else 0 := by
    intro j hj
    rw [map_smul, smul_apply, horth j (Finset.mem_range.1 hj) k hk]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range m) k, if_pos (Finset.mem_range.2 hk),
    sub_self]

end Step

/-- **Smooth Gram-Schmidt.** -/
theorem exists_smooth_gramSchmidt {U : Set E} (hU : IsOpen U) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hsymm : ∀ y ∈ U, ∀ u w, G y u w = G y w u)
    (hpos : ∀ y ∈ U, ∀ u : E, u ≠ 0 → 0 < G y u u) (b : ℕ → E) (N : ℕ)
    (hb : ∀ k < N, b k ∉ Submodule.span ℝ (b '' Iio k)) :
    ∃ a : ℕ → E → E, (∀ k, ContDiffOn ℝ ∞ (a k) U) ∧
      (∀ y ∈ U, ∀ j < N, ∀ k < N, G y (a j y) (a k y) = if j = k then 1 else 0) ∧
      (∀ y ∈ U, ∀ k < N, a k y ∈ Submodule.span ℝ (b '' Iic k)) := by
  classical
  have key : ∀ m ≤ N, ∃ a : ℕ → E → E, (∀ k, ContDiffOn ℝ ∞ (a k) U) ∧
      (∀ y ∈ U, ∀ j < m, ∀ k < m, G y (a j y) (a k y) = if j = k then 1 else 0) ∧
      (∀ y ∈ U, ∀ k < m, a k y ∈ Submodule.span ℝ (b '' Iic k)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ _ ↦ 0, fun _ ↦ contDiffOn_const, by simp, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨a, ha, horth, hspan⟩ := ih (Nat.le_of_succ_le hm)
      have hmN : m < N := hm
      have hv : ∀ y ∈ U, gsVec G a (b m) m y ≠ 0 := by
        intro y hy h0
        refine hb m hmN ?_
        have h1 : b m = ∑ j ∈ Finset.range m, G y (b m) (a j y) • a j y := by
          have := h0; unfold gsVec at this; exact sub_eq_zero.1 this
        rw [h1]
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
        have hj' : j < m := Finset.mem_range.1 hj
        exact (Submodule.span_mono (image_mono fun i (hi : i ∈ Iic j) ↦ (lt_of_le_of_lt hi hj' : i ∈ Iio m)))
          (hspan y hy j hj')
      set v := gsVec G a (b m) m with hvdef
      have hvc : ContDiffOn ℝ ∞ v U := contDiffOn_gsVec hG ha _ _
      have hwc : ContDiffOn ℝ ∞ (fun y ↦ G y (v y) (v y)) U :=
        ((hG.clm_apply hvc).clm_apply hvc)
      have hwpos : ∀ y ∈ U, 0 < G y (v y) (v y) := fun y hy ↦ hpos y hy _ (hv y hy)
      have hcc : ContDiffOn ℝ ∞ (fun y ↦ (√(G y (v y) (v y)))⁻¹) U := by
        refine ContDiffOn.inv ?_ (fun y hy ↦ (Real.sqrt_pos.2 (hwpos y hy)).ne')
        intro y hy
        exact ((hwc y hy).contDiffAt (hU.mem_nhds hy)).sqrt (hwpos y hy).ne' |>.contDiffWithinAt
      refine ⟨Function.update a m (fun y ↦ (√(G y (v y) (v y)))⁻¹ • v y), ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k = m
        · subst hk; rw [Function.update_self]; exact hcc.smul hvc
        · rw [Function.update_of_ne hk]; exact ha k
      · intro y hy j hj k hk
        have hupd : ∀ i, i ≠ m → Function.update a m (fun y ↦ (√(G y (v y) (v y)))⁻¹ • v y) i = a i :=
          fun i hi ↦ Function.update_of_ne hi _ _
        have hortv : ∀ k < m, G y (v y) (a k y) = 0 := fun k hk ↦
          inner_gsVec_eq_zero (fun j hj k hk ↦ horth y hy j hj k hk) hk _
        have hnn : (√(G y (v y) (v y)))⁻¹ ^ 2 * G y (v y) (v y) = 1 := by
          rw [inv_pow, Real.sq_sqrt (hwpos y hy).le]
          exact inv_mul_cancel₀ (hwpos y hy).ne'
        by_cases hjm : j = m <;> by_cases hkm : k = m
        · subst hjm; subst hkm
          simp only [Function.update_self, map_smul, smul_apply, smul_eq_mul,
            if_true]
          rw [← hnn]; ring
        · subst hjm
          have hk' : k < j := by omega
          rw [Function.update_self, hupd k hkm]
          simp [hortv k hk', Ne.symm hkm]
        · subst hkm
          have hj' : j < k := by omega
          rw [Function.update_self, hupd j hjm, hsymm y hy]
          simp [hortv j hj', hjm]
        · rw [hupd j hjm, hupd k hkm]
          exact horth y hy j (by omega) k (by omega)
      · intro y hy k hk
        by_cases hkm : k = m
        · subst hkm
          rw [Function.update_self]
          refine Submodule.smul_mem _ _ ?_
          unfold gsVec at hvdef
          refine Submodule.sub_mem _ (Submodule.subset_span ⟨k, mem_Iic.2 le_rfl, rfl⟩)
            (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_)
          have hj' : j < k := Finset.mem_range.1 hj
          exact (Submodule.span_mono (image_mono fun i (hi : i ∈ Iic j) ↦ (hi.trans hj'.le : i ∈ Iic k)))
            (hspan y hy j hj')
        · rw [Function.update_of_ne hkm]
          exact hspan y hy k (by omega)
  exact key N le_rfl

end RicciGeometry
