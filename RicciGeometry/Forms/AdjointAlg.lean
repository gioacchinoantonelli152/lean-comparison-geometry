module

public import RicciGeometry.Forms.Algebra
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Algebra behind the adjointness of `d` and `δ`

* `adjSumBilinDual`: basis independence of `Σ_i Φ(E^i, E_i)` for a basis and its metric dual.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace RicciGeometry

section FrameAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {N : Type*} [AddCommGroup N] [Module ℝ N]

/-- Basis independence of `Σ_i Φ(E^i, E_i)` for a basis `B` of `V` and its metric dual `D`. -/
theorem adjSumBilinDual (B : Module.Basis ι ℝ V) {D : ι → V}
    (hD : ∀ i w, ⟪D i, w⟫ = B.repr w i) (e : OrthonormalBasis κ ℝ V)
    (Φ : V →ₗ[ℝ] V →ₗ[ℝ] N) :
    ∑ i, Φ (D i) (B i) = ∑ k, Φ (e k) (e k) := by
  classical
  have hexp : ∀ u : V, u = ∑ k, ⟪e k, u⟫ • e k := fun u ↦ (e.sum_repr' u).symm
  have key : ∀ k l : κ, ∑ i, ⟪e k, D i⟫ * ⟪e l, B i⟫ = if l = k then 1 else 0 := by
    intro k l
    have h1 : e k = ∑ i, ⟪D i, e k⟫ • B i := by
      conv_lhs => rw [← B.sum_repr (e k)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hD]
    have h2 : ⟪e l, e k⟫ = ∑ i, ⟪D i, e k⟫ * ⟪e l, B i⟫ := by
      conv_lhs => rw [h1]
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]
    rw [orthonormal_iff_ite.mp e.orthonormal] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (e k)]
  have step : ∀ i, Φ (D i) (B i) =
      ∑ k, ∑ l, (⟪e k, D i⟫ * ⟪e l, B i⟫) • Φ (e k) (e l) := by
    intro i
    conv_lhs => rw [hexp (D i), hexp (B i)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]
  simp_rw [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, key]
  simp

theorem derivAct_zero_right {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℕ}
    (A : W →L[ℝ] W) : derivAct A (0 : W [⋀^Fin p]→L[ℝ] ℝ) = 0 := by
  ext w; rw [derivAct_apply]; simp

end FrameAlgebra

end RicciGeometry
