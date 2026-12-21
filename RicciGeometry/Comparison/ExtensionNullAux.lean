module

public import RicciGeometry.Comparison.ExtensionCountAux

/-!
# Approximate extendability and the exceptional limsup set (auxiliary)

Auxiliary file of `RicciGeometry.Comparison.ExtensionNull`.

* `hasExtension_of_le`: in a geodesic space, `HasExtension p z η` gives `HasExtension p z η'` for
  `0 ≤ η' ≤ η`;
* `IsApproxExtendable p z`: for all `ε, ε' > 0` and all small `r > 0` some `y` with
  `d(z, y) ≤ ε r` has an extension by `r / ε'`;
* `extNullLimsup o a b τ = ⋂_j ⋃_{k ≥ j} deepNoExtSet o a b (2^{-k}) τ`;
* `isApproxExtendable_of_not_mem`: the corrected Step 3 of Prop 3.5 of De Philippis-Gigli
  (`2^{-i} ≤ ε ε' / 2`): a point of the annulus `2a ≤ d(o, ·) ≤ b - a` outside every
  `extNullLimsup o a b (2^{-i})` is approximately extendable.
-/

@[expose] public section

noncomputable section

open Set Metric Filter

namespace RicciGeometry

open IntermediateCurvature

section Geodesic

variable {C : Type*} [MetricSpace C]

/-- In a geodesic space an `η`-extension gives an `η'`-extension for `0 ≤ η' ≤ η`. -/
theorem hasExtension_of_le (hC : IsGeodesicSpace C) {p z : C} {η η' : ℝ} (hη' : 0 ≤ η')
    (hle : η' ≤ η) (h : HasExtension p z η) : HasExtension p z η' := by
  have hη : 0 ≤ η := hη'.trans hle
  rw [hasExtension_iff_dist hη] at h
  rw [hasExtension_iff_dist hη']
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hC z v
  rw [h2] at hγ hγ1
  have hm : η' ∈ Icc (0 : ℝ) η := ⟨hη', hle⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) η := ⟨le_rfl, hη⟩
  have h2η : η ∈ Icc (0 : ℝ) η := ⟨hη, le_rfl⟩
  have e1 : dist z (γ η') = η' := by
    have := hγ 0 h0 η' hm
    rw [hγ0] at this
    rw [this, zero_sub, abs_neg, abs_of_nonneg hη']
  have e2 : dist (γ η') v = η - η' := by
    have := hγ η' hm η h2η
    rw [hγ1] at this
    rw [this, abs_of_nonpos (by linarith)]; ring
  have t1 := dist_triangle p z (γ η')
  have t2 := dist_triangle p (γ η') v
  exact ⟨γ η', by linarith, e1⟩

end Geodesic

section Defs

variable {X : Type*} [MetricSpace X]

/-- **Approximate extendability** of `z` from `p`: for all `ε, ε' > 0` and all sufficiently small
`r > 0` there is `y` with `d(z, y) ≤ ε r` that can be extended away from `p` by `r / ε'`. -/
def IsApproxExtendable (p z : X) : Prop :=
  ∀ ε ε' : ℝ, 0 < ε → 0 < ε' → ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
    ∃ y, dist z y ≤ ε * r ∧ HasExtension p y (r / ε')

/-- `⋂_j ⋃_{k ≥ j} deepNoExtSet o a b (2^{-k}) τ`. -/
def extNullLimsup (o : X) (a b τ : ℝ) : Set X :=
  ⋂ j : ℕ, ⋃ k ≥ j, deepNoExtSet o a b ((1 / 2 : ℝ) ^ k) τ

theorem mem_extNullLimsup {o z : X} {a b τ : ℝ} :
    z ∈ extNullLimsup o a b τ ↔ ∀ j : ℕ, ∃ k ≥ j, z ∈ deepNoExtSet o a b ((1 / 2 : ℝ) ^ k) τ := by
  simp [extNullLimsup]

/-- **Corrected Step 3.** In a geodesic space, a point of the annulus `2a ≤ d(o, ·) ≤ b - a`
outside `extNullLimsup o a b (2^{-i})` for every `i` is approximately extendable from `o`. -/
theorem isApproxExtendable_of_not_mem (hX : IsGeodesicSpace X) {o z : X} {a b : ℝ} (ha : 0 < a)
    (h1 : 2 * a ≤ dist o z) (h2 : dist o z ≤ b - a)
    (hz : z ∉ ⋃ i : ℕ, extNullLimsup o a b ((1 / 2 : ℝ) ^ i)) : IsApproxExtendable o z := by
  have hb : 0 ≤ b := by linarith [dist_nonneg (x := o) (y := z)]
  intro ε ε' hε hε'
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (show 0 < ε * ε' / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set τ : ℝ := (1 / 2 : ℝ) ^ i with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hzi : z ∉ extNullLimsup o a b τ := fun hh ↦ hz (mem_iUnion.2 ⟨i, hh⟩)
  rw [mem_extNullLimsup] at hzi
  push Not at hzi
  -- `j₀` with `(1/2)^j₀ ≤ a`
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one ha (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨j, hj⟩ := hzi
  set J : ℕ := max j j₀ with hJ
  have hext : ∀ k : ℕ, J ≤ k → ∃ u, dist z u ≤ τ * (1 / 2 : ℝ) ^ k ∧
      HasExtension o u ((1 / 2 : ℝ) ^ k) := by
    intro k hk
    have hkj : j ≤ k := (le_max_left _ _).trans hk
    have hkj₀ : j₀ ≤ k := (le_max_right _ _).trans hk
    have hηk : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ j₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hkj₀
    have hη0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have hnd := hj k hkj
    rw [mem_deepNoExtSet] at hnd
    push Not at hnd
    obtain ⟨u, hu1, hu2⟩ := hnd
    refine ⟨u, hu1, ?_⟩
    have hτη : τ * (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k := by nlinarith
    have hzu : dist z u < a := by linarith
    have t1 := dist_triangle o z u
    have t2 := dist_triangle o u z
    rw [mem_noExtSet_iff_dist hb hη0.le] at hu2
    rw [hasExtension_iff_dist hη0.le]
    by_contra hne
    exact hu2 ⟨by linarith [dist_comm z u], by linarith, hne⟩
  refine ⟨ε' * (1 / 2 : ℝ) ^ J, by positivity, fun r hr hrJ ↦ ?_⟩
  set t : ℝ := r / ε' with ht
  have ht0 : 0 < t := by positivity
  have htJ : t < (1 / 2 : ℝ) ^ J := by
    rw [ht, div_lt_iff₀ hε']; linarith
  have ht1 : t ≤ 1 := htJ.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 1 / t by
    rw [le_div_iff₀ ht0]; linarith) (show (1 : ℝ) < 2 by norm_num)
  have hhalf : ∀ m : ℕ, (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := fun m ↦ by simp
  have hk1' : t ≤ (1 / 2 : ℝ) ^ k := by
    rw [hhalf, le_inv_comm₀ ht0 (by positivity)]
    simpa [one_div] using hk1
  have hk2' : (1 / 2 : ℝ) ^ (k + 1) < t := by
    rw [hhalf, inv_lt_comm₀ (by positivity) ht0]
    simpa [one_div] using hk2
  have hkJ : J ≤ k := by
    by_contra hlt
    have : (1 / 2 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  obtain ⟨u, hu1, hu2⟩ := hext k hkJ
  refine ⟨u, ?_, hasExtension_of_le hX ht0.le hk1' hu2⟩
  have hτ' : τ ≤ ε * ε' / 2 := hi.le
  have hp : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by rw [pow_succ]; ring
  have hη0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hrt : r = t * ε' := by rw [ht]; field_simp
  calc dist z u ≤ τ * (1 / 2 : ℝ) ^ k := hu1
    _ ≤ (ε * ε' / 2) * (1 / 2 : ℝ) ^ k := by gcongr
    _ ≤ ε * r := by rw [hrt]; nlinarith [mul_pos hε hε']

end Defs

end RicciGeometry
