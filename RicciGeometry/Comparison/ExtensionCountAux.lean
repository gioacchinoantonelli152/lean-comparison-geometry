module

public import RicciGeometry.Comparison.CutWindowVolume
public import RicciGeometry.Comparison.CollapsedRicciLimit

/-!
# Extensions in geodesic and proper metric spaces (auxiliary)

Auxiliary file of `RicciGeometry.Comparison.ExtensionCount`.

* `hasExtension_of_hasExtension_two_mul`: in a geodesic space, a `2η`-extension gives an
  `η`-extension (take the midpoint of a segment from `z` to the extension point);
* `noExtSet_subset_two_mul`: hence `noExtSet p a b η ⊆ noExtSet p a b (2 η)`;
* `deepNoExtSet p a b η τ`: the points all of whose `τ η`-neighbours lie in `noExtSet p a b η`;
* `exists_pos_forall_not_approxExtension`: in a proper space, if no point of a closed ball has
  an exact extension by `θ`, then no point of it has an `ε`-approximate one, for some `ε > 0`
  (compactness);
* `abs_dist_sub_dist_le_ext`: the elementary distance comparison used in the transfer.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace RicciGeometry

open IntermediateCurvature

section Geodesic

variable {C : Type*} [MetricSpace C]

/-- In a geodesic space, `HasExtension p z (2 η) → HasExtension p z η` (`0 ≤ η`). -/
theorem hasExtension_of_hasExtension_two_mul (hC : IsGeodesicSpace C) {p z : C} {η : ℝ}
    (hη : 0 ≤ η) (h : HasExtension p z (2 * η)) : HasExtension p z η := by
  rw [hasExtension_iff_dist (by positivity)] at h
  rw [hasExtension_iff_dist hη]
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hC z v
  rw [h2] at hγ hγ1
  have hη2 : η ∈ Icc (0 : ℝ) (2 * η) := ⟨hη, by linarith⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * η) := ⟨le_rfl, by linarith⟩
  have h2η : 2 * η ∈ Icc (0 : ℝ) (2 * η) := ⟨by linarith, le_rfl⟩
  have e1 : dist z (γ η) = η := by
    have := hγ 0 h0 η hη2
    rw [hγ0] at this
    rw [this, zero_sub, abs_neg, abs_of_nonneg hη]
  have e2 : dist (γ η) v = η := by
    have := hγ η hη2 (2 * η) h2η
    rw [hγ1] at this
    rw [this, show η - 2 * η = -η by ring, abs_neg, abs_of_nonneg hη]
  have t1 := dist_triangle p z (γ η)
  have t2 := dist_triangle p (γ η) v
  exact ⟨γ η, by linarith, e1⟩

/-- `noExtSet` is monotone in `η` in a geodesic space: no `η`-extension means no `2η`-extension. -/
theorem noExtSet_subset_two_mul (hC : IsGeodesicSpace C) {p : C} {a b η : ℝ} (hη : 0 ≤ η) :
    noExtSet p a b η ⊆ noExtSet p a b (2 * η) :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun h ↦ h3 (hasExtension_of_hasExtension_two_mul hC hη h)⟩

/-- The **deep** part of `noExtSet p a b η` at scale `τ`: every `u` with `d(z, u) ≤ τ η` lies in
`noExtSet p a b η`. -/
def deepNoExtSet (p : C) (a b η τ : ℝ) : Set C :=
  {z | ∀ u, dist z u ≤ τ * η → u ∈ noExtSet p a b η}

theorem mem_deepNoExtSet {p z : C} {a b η τ : ℝ} :
    z ∈ deepNoExtSet p a b η τ ↔ ∀ u, dist z u ≤ τ * η → u ∈ noExtSet p a b η :=
  Iff.rfl

end Geodesic

/-- Elementary: `|d(a, b) − d(c, d)| ≤ d(a, c) + d(b, d)`. -/
theorem abs_dist_sub_dist_le_ext {Z : Type*} [MetricSpace Z] (a b c d : Z) :
    |dist a b - dist c d| ≤ dist a c + dist b d := by
  rw [abs_le]
  have h1 := dist_triangle4 a c d b
  have h2 := dist_triangle4 c a b d
  rw [dist_comm d b] at h1
  constructor <;> linarith [dist_comm a c, dist_comm b d]

section Proper

variable {C : Type*} [MetricSpace C] [ProperSpace C]

/-- **Compactness.** If no point of the closed ball `B̄_r(z)` of a proper space has an exact
`θ`-extension from `o` (`0 ≤ θ`), then for some `ε > 0` no point of it has an `ε`-approximate
one. -/
theorem exists_pos_forall_not_approxExtension (o z : C) {r θ : ℝ}
    (h : ∀ x ∈ closedBall z r, ¬ ∃ y, dist o y = dist o x + θ ∧ dist x y = θ) :
    ∃ ε > 0, ∀ x ∈ closedBall z r, ∀ y, |dist o y - dist o x - θ| ≤ ε →
      |dist x y - θ| ≤ ε → False := by
  by_contra hcon0
  have hcon : ∀ ε > 0, ∃ x ∈ closedBall z r, ∃ y, |dist o y - dist o x - θ| ≤ ε ∧
      |dist x y - θ| ≤ ε := fun ε hε ↦ by
    by_contra hn
    exact hcon0 ⟨ε, hε, fun x hx y h1 h2 ↦ hn ⟨x, hx, y, h1, h2⟩⟩
  have hc : ∀ k : ℕ, ∃ q : C × C, q.1 ∈ closedBall z r ∧
      |dist o q.2 - dist o q.1 - θ| ≤ 1 / ((k : ℝ) + 1) ∧ |dist q.1 q.2 - θ| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨x, hx, y, h1, h2⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨(x, y), hx, h1, h2⟩
  choose q hq1 hq2 hq3 using hc
  have hy : ∀ k, (q k).2 ∈ closedBall z (r + (θ + 1)) := by
    intro k
    have hk : 1 / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have h3 := abs_le.1 (hq3 k)
    have h4 := dist_triangle z (q k).1 (q k).2
    have hk1 := mem_closedBall.1 (hq1 k)
    rw [mem_closedBall]
    linarith [dist_comm z (q k).1, dist_comm z (q k).2]
  have hS : IsCompact (closedBall z r ×ˢ closedBall z (r + (θ + 1))) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hS.tendsto_subseq (x := q) fun k ↦ ⟨hq1 k, hy k⟩
  have t0 : Tendsto (fun k : ℕ ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have c1 : Continuous fun q : C × C ↦ |dist o q.2 - dist o q.1 - θ| := by fun_prop
  have c2 : Continuous fun q : C × C ↦ |dist q.1 q.2 - θ| := by fun_prop
  have e1 : |dist o a.2 - dist o a.1 - θ| ≤ 0 :=
    le_of_tendsto_of_tendsto' ((c1.tendsto a).comp hlim) t0 fun k ↦ hq2 (φ k)
  have e2 : |dist a.1 a.2 - θ| ≤ 0 :=
    le_of_tendsto_of_tendsto' ((c2.tendsto a).comp hlim) t0 fun k ↦ hq3 (φ k)
  have e1' := abs_nonpos_iff.1 e1
  have e2' := abs_nonpos_iff.1 e2
  exact h a.1 ha.1 ⟨a.2, by linarith, by linarith⟩

end Proper

end RicciGeometry
