module

public import Mathlib.Analysis.SpecificLimits.Basic

public section
open Filter
open scoped Topology

namespace ReifenbergCheegerColding

/-- A pointwise sequence with a uniform dyadic increment bound has a unique
limit map, with the same uniform geometric tail estimate. No topology on the
parameter carrier is needed. -/
theorem existsUnique_limit_of_dyadic_increment
    {X Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    (f : ℕ → X → Z) (A : ℝ)
    (hstep : ∀ i x, dist (f (i + 1) x) (f i x) ≤ A * (1 / 2 : ℝ) ^ i) :
    ∃! F : X → Z,
      (∀ x, Tendsto (fun i => f i x) atTop (𝓝 (F x))) ∧
      ∀ i x, dist (F x) (f i x) ≤ 2 * A * (1 / 2 : ℝ) ^ i := by
  classical
  have hforward (x : X) (i : ℕ) :
      dist (f i x) (f (i + 1) x) ≤ A * (1 / 2 : ℝ) ^ i := by
    rw [dist_comm]
    exact hstep i x
  have hex : ∀ x, ∃ z, Tendsto (fun i => f i x) atTop (𝓝 z) := by
    intro x
    exact cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 2) A (by norm_num) (hforward x))
  choose F hF using hex
  refine ⟨F, ⟨hF, ?_⟩, ?_⟩
  · intro i x
    calc
      dist (F x) (f i x) = dist (f i x) (F x) := dist_comm _ _
      _ ≤ A * (1 / 2 : ℝ) ^ i / (1 - 1 / 2) :=
        dist_le_of_le_geometric_of_tendsto (1 / 2) A (by norm_num)
          (hforward x) (hF x) i
      _ = 2 * A * (1 / 2 : ℝ) ^ i := by ring
  · intro G hG
    funext x
    exact tendsto_nhds_unique (hG.1 x) (hF x)

/-- The initial jump may have a separate bound, as in source (5.62).
All later dyadic increments give a uniform tail from index one onward. -/
theorem existsUnique_limit_of_dyadic_increment_from_one
    {X Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    (f : ℕ → X → Z) (A B : ℝ)
    (hzero : ∀ x, dist (f 1 x) (f 0 x) ≤ B)
    (hstep : ∀ i, 1 ≤ i → ∀ x,
      dist (f (i + 1) x) (f i x) ≤ A * (1 / 2 : ℝ) ^ i) :
    ∃! F : X → Z,
      (∀ x, Tendsto (fun i => f i x) atTop (𝓝 (F x))) ∧
      (∀ i, 1 ≤ i → ∀ x, dist (F x) (f i x) ≤ 2 * A * (1 / 2 : ℝ) ^ i) ∧
      ∀ x, dist (F x) (f 0 x) ≤ A + B := by
  have hshift : ∀ i x,
      dist (f ((i + 1) + 1) x) (f (i + 1) x) ≤ (A / 2) * (1 / 2 : ℝ) ^ i := by
    intro i x
    calc
      dist (f ((i + 1) + 1) x) (f (i + 1) x) ≤ A * (1 / 2 : ℝ) ^ (i + 1) :=
        hstep (i + 1) (Nat.le_add_left 1 i) x
      _ = (A / 2) * (1 / 2 : ℝ) ^ i := by rw [pow_succ]; ring
  obtain ⟨F, ⟨hF, htail⟩, _⟩ :=
    existsUnique_limit_of_dyadic_increment (fun i => f (i + 1)) (A / 2) hshift
  have hlim : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (F x)) :=
    fun x => (tendsto_add_atTop_iff_nat 1).mp (hF x)
  refine ⟨F, ⟨hlim, ?_, ?_⟩, ?_⟩
  · intro i hi x
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    calc
      dist (F x) (f (j + 1) x) ≤ 2 * (A / 2) * (1 / 2 : ℝ) ^ j := htail j x
      _ = 2 * A * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  · intro x
    calc
      dist (F x) (f 0 x) ≤ dist (F x) (f 1 x) + dist (f 1 x) (f 0 x) :=
        dist_triangle _ _ _
      _ ≤ 2 * (A / 2) * (1 / 2 : ℝ) ^ 0 + B := add_le_add (htail 0 x) (hzero x)
      _ = A + B := by ring
  · intro G hG
    funext x
    exact tendsto_nhds_unique (hG.1 x) (hlim x)

end ReifenbergCheegerColding
