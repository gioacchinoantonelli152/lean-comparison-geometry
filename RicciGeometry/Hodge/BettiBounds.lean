module

public import RicciGeometry.Hodge.Vanishing
public import RicciGeometry.Hodge.DeRhamH0

/-!
# Total Betti number bound (Cor 5.13)

Lecture notes, Section 5 (Ex 5.12, Cor 5.13).  `M` closed and connected.

* `bettiNumber_zero_le_one` (no Hodge input): `b_0 ≤ 1` on a connected manifold.
* `bettiNumber_le_choose_of_weitz_nonneg`: `b_p ≤ (n choose p)` for every `p`, from
  `⟨R_p a, a⟩ ≥ 0` for `1 ≤ p ≤ n - 1` (`R_n = 0` handles `p = n`; for `p > n` there are no forms).
* `sum_bettiNumber_le_two_pow` (Cor 5.13): `∑_{p=0}^n b_p ≤ 2ⁿ`, and
  `bettiNumber_one_eq_of_sum_eq`: equality forces `b_1 = n`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Module exteriorPower
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Closed

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [CompactSpace M] [ConnectedSpace M]

/-- On a connected manifold `b_0 ≤ 1` (locally constant functions are constant). -/
theorem bettiNumber_zero_le_one : bettiNumber (𝔼 n) M 0 ≤ 1 := by
  show Module.rank ℝ (deRhamZero (𝔼 n) M) ≤ 1
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let g : LocallyConstant M ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f x
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp }
  have hg : Function.Injective g := by
    intro f f' h
    refine LocallyConstant.ext fun y ↦ ?_
    have h1 : f y = f x := f.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ y) (mem_univ x)
    have h2 : f' y = f' x := f'.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ y) (mem_univ x)
    rw [h1, h2]; exact h
  let e := (deRhamZeroEquivLocallyConstant (𝔼 n) M).toLinearMap
  have hinj : Function.Injective (g ∘ₗ e) := fun a b hab ↦
    (deRhamZeroEquivLocallyConstant (𝔼 n) M).injective (hg hab)
  have hA : Module.Finite ℝ (deRhamZero (𝔼 n) M) := Module.Finite.of_injective _ hinj
  rw [← Module.finrank_eq_rank]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at this
  exact_mod_cast this

/-- In degree `p > n` the quadratic form of `R_p` vanishes (there are no nonzero `p`-covectors). -/
theorem formInner_weitz_eq_zero_of_lt {p : ℕ} (hp : n < p) (x : M) (a : FormAt (𝔼 n) p x) :
    formInner (weitz p a) a = 0 := by
  have h : finrank ℝ (⋀[ℝ]^p (TangentSpace 𝓘(ℝ, 𝔼 n) x)) = 0 := by
    rw [exteriorPower.finrank_eq, finrank_tangentSpace_euclidean]
    exact Nat.choose_eq_zero_of_lt hp
  haveI : Subsingleton (⋀[ℝ]^p (TangentSpace 𝓘(ℝ, 𝔼 n) x)) := Module.finrank_zero_iff.1 h
  show ⟪formToVec (weitz p a), formToVec a⟫ = 0
  rw [Subsingleton.elim (formToVec (weitz p a)) 0, inner_zero_left]

/-- **Cor 5.13, degreewise**: if `⟨R_p a, a⟩ ≥ 0` for every `1 ≤ p ≤ n - 1`, then `b_p ≤ (n choose p)`
for every `p` (conditional on the Hodge input). -/
theorem bettiNumber_le_choose_of_weitz_nonneg (hH : HodgeRepresentativeInput n M)
    (hR : ∀ p : ℕ, 1 ≤ p → p ≤ n - 1 →
      ∀ (x : M) (a : FormAt (𝔼 n) p x), 0 ≤ formInner (weitz p a) a) (p : ℕ) :
    bettiNumber (𝔼 n) M p ≤ (Nat.choose n p : Cardinal) := by
  cases p with
  | zero => simpa using bettiNumber_zero_le_one (n := n) (M := M)
  | succ q =>
    refine bettiNumber_succ_le_choose_of_weitz_nonneg hH q fun x a ↦ ?_
    rcases lt_trichotomy (q + 1) n with h | h | h
    · exact hR (q + 1) (by omega) (by omega) x a
    · subst h
      exact (formInner_weitz_top x a).ge
    · exact (formInner_weitz_eq_zero_of_lt h x a).ge

/-- **Cor 5.13** (conditional on the Hodge input): if `⟨R_p a, a⟩ ≥ 0` for every `1 ≤ p ≤ n - 1`
then `∑_{p=0}^n b_p(M) ≤ 2ⁿ`. -/
theorem sum_bettiNumber_le_two_pow (hH : HodgeRepresentativeInput n M)
    (hR : ∀ p : ℕ, 1 ≤ p → p ≤ n - 1 →
      ∀ (x : M) (a : FormAt (𝔼 n) p x), 0 ≤ formInner (weitz p a) a) :
    ∑ p ∈ Finset.range (n + 1), bettiNumber (𝔼 n) M p ≤ 2 ^ n := by
  calc ∑ p ∈ Finset.range (n + 1), bettiNumber (𝔼 n) M p
      ≤ ∑ p ∈ Finset.range (n + 1), (Nat.choose n p : Cardinal) :=
        Finset.sum_le_sum fun p _ ↦ bettiNumber_le_choose_of_weitz_nonneg hH hR p
    _ = ((∑ p ∈ Finset.range (n + 1), Nat.choose n p : ℕ) : Cardinal) := by rw [Nat.cast_sum]
    _ = 2 ^ n := by rw [Nat.sum_range_choose]; simp

/-- **Cor 5.13, equality case** (conditional on the Hodge input): under the same hypotheses, if
`∑_{p=0}^n b_p(M) = 2ⁿ` then `b_1(M) = n`. -/
theorem bettiNumber_one_eq_of_sum_eq (hH : HodgeRepresentativeInput n M)
    (hR : ∀ p : ℕ, 1 ≤ p → p ≤ n - 1 →
      ∀ (x : M) (a : FormAt (𝔼 n) p x), 0 ≤ formInner (weitz p a) a)
    (hsum : ∑ p ∈ Finset.range (n + 1), bettiNumber (𝔼 n) M p = 2 ^ n) :
    bettiNumber (𝔼 n) M 1 = n := by
  have hle := bettiNumber_le_choose_of_weitz_nonneg hH hR
  have hfin : ∀ p, bettiNumber (𝔼 n) M p < Cardinal.aleph0 := fun p ↦
    (hle p).trans_lt (Cardinal.natCast_lt_aleph0)
  have hm : ∀ p, ((bettiNumber (𝔼 n) M p).toNat : Cardinal) = bettiNumber (𝔼 n) M p :=
    fun p ↦ Cardinal.cast_toNat_of_lt_aleph0 (hfin p)
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have h := hle 1
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < 1)] at h
    simpa using h
  · have hmle : ∀ p ∈ Finset.range (n + 1), (bettiNumber (𝔼 n) M p).toNat ≤ Nat.choose n p :=
      fun p _ ↦ by
        have := hle p
        rw [← hm p] at this
        exact_mod_cast this
    have h1 : ∑ p ∈ Finset.range (n + 1), bettiNumber (𝔼 n) M p =
        ((∑ p ∈ Finset.range (n + 1), (bettiNumber (𝔼 n) M p).toNat : ℕ) : _) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun p _ ↦ (hm p).symm
    have hs : ∑ p ∈ Finset.range (n + 1), (bettiNumber (𝔼 n) M p).toNat = 2 ^ n := by
      exact_mod_cast h1.symm.trans hsum
    have heq := (Finset.sum_eq_sum_iff_of_le hmle).1 (hs.trans (Nat.sum_range_choose n).symm)
      1 (Finset.mem_range.2 (by omega))
    rw [← hm 1, heq, Nat.choose_one_right]

end Closed

end RicciGeometry
