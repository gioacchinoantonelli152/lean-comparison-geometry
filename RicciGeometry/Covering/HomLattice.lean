module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The hom lattice

If `Hom(G, ℝ)` has `ℝ`-rank at least `b`, there are `γ_1, …, γ_b ∈ G` such that the products
`γ_1^{k_1} ⋯ γ_b^{k_b}` are pairwise distinct for distinct `k ∈ ℤ^b`
(`exists_pow_prod_injective`).  The map `Φ : G → ℝ^b` given by `b` independent homomorphisms has
image spanning `ℝ^b`; choose `γ_j` with `Φ(γ_j)` a basis; apply `Φ` to the product.
-/

@[expose] public section

noncomputable section

universe u

namespace RicciGeometry

/-- A homomorphism `Additive G →+ ℝ` is additive along list products. -/
theorem hom_ofMul_list_prod {G : Type*} [Group G] (φ : Additive G →+ ℝ) (l : List G) :
    φ (Additive.ofMul l.prod) = (l.map fun g => φ (Additive.ofMul g)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.prod_cons, ofMul_mul, map_add, ih, List.map_cons, List.sum_cons]

/-- Evaluation of a homomorphism on `γ_1^{k_1} ⋯ γ_b^{k_b}`. -/
theorem hom_ofMul_ofFn_zpow_prod {G : Type*} [Group G] (φ : Additive G →+ ℝ) {b : ℕ}
    (γ : Fin b → G) (k : Fin b → ℤ) :
    φ (Additive.ofMul (List.ofFn fun j => γ j ^ k j).prod) =
      ∑ j, (k j : ℝ) * φ (Additive.ofMul (γ j)) := by
  rw [hom_ofMul_list_prod, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ofMul_zpow, map_zsmul]

/-- **Step 4 (lattice).**  If `Hom(G, ℝ)` has `ℝ`-rank at least `b`, there are `γ_1, …, γ_b ∈ G` such
that `k ↦ γ_1^{k_1} ⋯ γ_b^{k_b}` is injective on `ℤ^b`. -/
theorem exists_pow_prod_injective {G : Type u} [Group G] (b : ℕ)
    (hb : (b : Cardinal.{u}) ≤ Module.rank ℝ (Additive G →+ ℝ)) :
    ∃ γ : Fin b → G, Function.Injective
      (fun k : Fin b → ℤ => (List.ofFn fun j => γ j ^ k j).prod) := by
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.mp hb
  let e : s ≃ Fin b := s.equivFinOfCardEq hs
  let φ : Fin b → (Additive G →+ ℝ) := fun j => (e.symm j : Additive G →+ ℝ)
  have hφ : LinearIndependent ℝ φ := hli.comp e.symm e.symm.injective
  let w : G → (Fin b → ℝ) := fun g j => φ j (Additive.ofMul g)
  have hspan : Submodule.span ℝ (Set.range w) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hker⟩ := (Submodule.span ℝ (Set.range w)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr hne)
    apply hf0
    have key : ∑ i, f (fun j => if i = j then 1 else 0) • φ i = 0 := by
      ext a
      have h0 : f (w (Additive.toMul a)) = 0 := hker (Submodule.subset_span ⟨_, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at h0
      simp only [w, smul_eq_mul] at h0
      have h1 : ∑ i, φ i a * f (fun j => if i = j then 1 else 0) = 0 := h0
      simp [mul_comm]
      exact h1
    have hc := Fintype.linearIndependent_iff.mp hφ _ key
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [hc]
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℝ (Set.range w)
  let bs : Module.Basis B ℝ (Fin b → ℝ) :=
    Module.Basis.mk hBli (by rw [Subtype.range_coe, hBspan, hspan])
  let σ : B ≃ Fin b := bs.indexEquiv (Pi.basisFun ℝ (Fin b))
  choose γ hγ using fun j : Fin b => hBsub (σ.symm j).2
  have hw : LinearIndependent ℝ (fun j => w (γ j)) := by
    have := bs.linearIndependent.comp σ.symm σ.symm.injective
    convert this using 1
    ext1 j
    simp [hγ j, bs]
  refine ⟨γ, fun k k' hkk => ?_⟩
  have hv : ∀ i, ∑ j, (k j : ℝ) * φ i (Additive.ofMul (γ j)) =
      ∑ j, (k' j : ℝ) * φ i (Additive.ofMul (γ j)) := fun i => by
    rw [← hom_ofMul_ofFn_zpow_prod, ← hom_ofMul_ofFn_zpow_prod]
    exact congrArg (fun g => φ i (Additive.ofMul g)) hkk
  have hcomb : ∑ j, ((k j : ℝ) - k' j) • w (γ j) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, sub_mul,
      Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hv i)
  have := Fintype.linearIndependent_iff.mp hw _ hcomb
  funext j
  have := this j
  exact_mod_cast sub_eq_zero.mp this

end RicciGeometry
