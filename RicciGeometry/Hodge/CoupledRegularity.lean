module

public import IntermediateCurvature.PDE.Poisson

/-!
# Coupled elliptic systems from IC's scalar `H^k` bootstrap

For `N` components `u_I` solving
`div (A ∇u_I) = div F_I` in IC's weak sense (`IsWeakSolutionDivOn`), where the right-hand sides
`F_I` depend on the *other* components, the scalar bootstrap `IsWeakSolutionDivOn.memWLoc_inner`
runs componentwise; the coupling enters only through the hypothesis `hstep` (the `F_I` gain one
derivative over the `∇u_J`).  `coupling_memWLoc` checks this hypothesis for the first-order
part `F_I = Σ_J u_J b_{IJ}` (the rewriting `B·∇u_J = div (B u_J) - (div B) u_J`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- If the gradient components of a weak solution are in `H^k_loc`, then `u ∈ H^{k+1}_loc`. -/
theorem memWLoc_succ_of_isWeakSolutionDivOn {Ω : Set V} {A : V → V →L[ℝ] V}
    {F : V → V} {u : V → ℝ} {G : V → V} (hu : IsWeakSolutionDivOn Ω A F u G) {k : ℕ}
    (hG : ∀ e, MemWLoc Ω 2 k (fun x ↦ ⟪G x, e⟫)) : MemWLoc Ω 2 (k + 1) u :=
  ⟨hu.2.1, fun v ↦ ⟨_, hu.1 v, hG v⟩⟩

/-- **Coupled bootstrap.**  `N` weak solutions of `div (A ∇u_I) = div F_I` whose right-hand
sides gain one derivative over the gradients of the components are all in every `H^k_loc`
(gradient components), by the scalar theorem applied per component. -/
theorem coupled_memWLoc {N : ℕ} {Ω : Set V} (hΩ : IsOpen Ω) {A : V → V →L[ℝ] V}
    (hA : ContDiffOn ℝ ∞ A Ω)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {F : Fin N → V → V} {u : Fin N → V → ℝ} {G : Fin N → V → V}
    (hu : ∀ I, IsWeakSolutionDivOn Ω A (F I) (u I) (G I))
    (hstep : ∀ k : ℕ, (∀ J e, MemWLoc Ω 2 k (fun x ↦ ⟪G J x, e⟫)) →
      ∀ I e, MemWLoc Ω 2 (k + 1) (fun x ↦ ⟪F I x, e⟫)) :
    ∀ (k : ℕ) I e, MemWLoc Ω 2 k (fun x ↦ ⟪G I x, e⟫)
  | 0, I, e => (hu I).2.2.1.inner_const e
  | k + 1, I, e =>
    (hu I).memWLoc_inner hΩ hA hell (k + 1) (fun e' ↦ hstep k (fun J e'' ↦
      coupled_memWLoc hΩ hA hell hu hstep k J e'') I e') e

/-- The first-order coupling `F_I = Σ_J u_J • b_{IJ}` (`b_{IJ}` smooth vector fields, coming from
`B_{IJ} u_J` in `B·∇u_J = div (B u_J) - (div B) u_J`) gains one derivative over the gradients
of the `u_J`. -/
theorem coupling_memWLoc {N : ℕ} {Ω : Set V} (hΩ : IsOpen Ω) {k : ℕ}
    {A : V → V →L[ℝ] V} {F : Fin N → V → V} {u : Fin N → V → ℝ} {G : Fin N → V → V}
    (hu : ∀ I, IsWeakSolutionDivOn Ω A (F I) (u I) (G I))
    (b : Fin N → Fin N → V → V) (hb : ∀ I J e, ContDiffOn ℝ ∞ (fun x ↦ ⟪b I J x, e⟫) Ω)
    (hF : ∀ I x, F I x = ∑ J, u J x • b I J x)
    (hG : ∀ J e, MemWLoc Ω 2 k (fun x ↦ ⟪G J x, e⟫)) (I : Fin N) (e : V) :
    MemWLoc Ω 2 (k + 1) (fun x ↦ ⟪F I x, e⟫) := by
  have h : (fun x ↦ ⟪F I x, e⟫) = fun x ↦ ∑ J, ⟪b I J x, e⟫ * u J x := by
    funext x
    rw [hF, sum_inner]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [real_inner_smul_left]; ring
  rw [h]
  exact MemWLoc.finsetSum _ fun J _ ↦
    (memWLoc_succ_of_isWeakSolutionDivOn (hu J) (hG J)).mul_contDiffOn hΩ (hb I J e)

end RicciGeometry
