module

public import RicciGeometry.Metric.RayLine

/-!
# A line from two unbounded sets separated by a compact set (auxiliary to Exercise 12.4)

In a proper geodesic metric space `X`, if `K` is compact, `E₁, E₂` are unbounded and every
preconnected set meeting both meets `K`, then `X` has a line.  Proof: minimizing geodesics from
`x_j ∈ E₁` to `y_j ∈ E₂` (both going to infinity) cross `K`; re-center at the crossing point and take a
cluster point (`exists_cluster_approx`, `cluster_dist_eq`).
-/

@[expose] public section

noncomputable section

open Filter Topology Set Metric
open IntermediateCurvature

namespace RicciGeometry

/-- Clamping `t + s` to `[0, d]` moves `t ∈ [0, d]` by at most `|s|`. -/
theorem abs_clamp_sub_le {d t s : ℝ} (ht : t ∈ Icc 0 d) :
    |max 0 (min d (t + s)) - t| ≤ |s| := by
  obtain ⟨h0, h1⟩ := ht
  rw [abs_le]
  have := neg_abs_le s
  have := le_abs_self s
  rcases le_total d (t + s) with h | h
  · rw [min_eq_left h, max_eq_right (h0.trans h1)]; constructor <;> linarith
  · rw [min_eq_right h]
    rcases le_total 0 (t + s) with h' | h'
    · rw [max_eq_right h']; constructor <;> linarith
    · rw [max_eq_left h']; constructor <;> linarith

theorem exists_isLine_of_separated {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : IsGeodesicSpace X) {K : Set X} (hK : IsCompact K) (E₁ E₂ : Set X) (x₀ : X)
    (h₁ : ∀ R : ℝ, ∃ x ∈ E₁, R ≤ dist x₀ x) (h₂ : ∀ R : ℝ, ∃ x ∈ E₂, R ≤ dist x₀ x)
    (hsep : ∀ x ∈ E₁, ∀ y ∈ E₂, ∀ A : Set X, IsPreconnected A → x ∈ A → y ∈ A →
      (A ∩ K).Nonempty) :
    ∃ η : ℝ → X, IsLine η := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x₀
  choose x hxE hxd using fun j : ℕ ↦ h₁ ((j : ℝ) + max R 0)
  choose y hyE hyd using fun j : ℕ ↦ h₂ ((j : ℝ) + max R 0)
  choose σ hσ0 hσ1 hσ2 using fun j : ℕ ↦ hX (x j) (y j)
  have hcont : ∀ j, ContinuousOn (σ j) (Icc 0 (dist (x j) (y j))) := fun j ↦ by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht ↦ ?_).continuousOn
    rw [hσ2 j s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq]
  have hcross : ∀ j, ∃ t ∈ Icc 0 (dist (x j) (y j)), σ j t ∈ K := fun j ↦ by
    have hd : (0 : ℝ) ∈ Icc 0 (dist (x j) (y j)) := ⟨le_rfl, dist_nonneg⟩
    have hd' : dist (x j) (y j) ∈ Icc 0 (dist (x j) (y j)) := ⟨dist_nonneg, le_rfl⟩
    obtain ⟨z, ⟨t, ht, rfl⟩, hzK⟩ := hsep (x j) (hxE j) (y j) (hyE j) _
      (isPreconnected_Icc.image _ (hcont j)) ⟨0, hd, hσ0 j⟩ ⟨_, hd', hσ1 j⟩
    exact ⟨t, ht, hzK⟩
  choose t ht hK' using hcross
  have hrange : ∀ j : ℕ, (j : ℝ) ≤ t j ∧ (j : ℝ) ≤ dist (x j) (y j) - t j := fun j ↦ by
    have hmR := le_max_left R 0
    have hm0 := le_max_right R 0
    have hz := mem_closedBall.1 (hR (hK' j))
    constructor
    · have := hσ2 j 0 ⟨le_rfl, dist_nonneg⟩ (t j) (ht j)
      rw [hσ0] at this
      have e : dist (x j) (σ j (t j)) = t j := by rw [this]; simp [abs_of_nonneg (ht j).1]
      have := dist_triangle (x j) (σ j (t j)) x₀
      have := hxd j
      rw [dist_comm x₀ (x j)] at this
      linarith
    · have := hσ2 j (t j) (ht j) _ ⟨dist_nonneg, le_rfl⟩
      rw [hσ1] at this
      have e : dist (σ j (t j)) (y j) = dist (x j) (y j) - t j := by
        rw [this, abs_of_nonpos (by linarith [(ht j).2])]; ring
      have := dist_triangle x₀ (σ j (t j)) (y j)
      have := hyd j
      linarith [dist_comm x₀ (σ j (t j)), dist_comm x₀ (y j)]
  set f : ℕ → ℝ → X := fun j s ↦ σ j (max 0 (min (dist (x j) (y j)) (t j + s))) with hf
  have hmem : ∀ j s, max 0 (min (dist (x j) (y j)) (t j + s)) ∈ Icc 0 (dist (x j) (y j)) :=
    fun j s ↦ ⟨le_max_left _ _, max_le dist_nonneg (min_le_left _ _)⟩
  have hfK : ∀ j s, f j s ∈ cthickening |s| K := fun j s ↦ by
    refine mem_cthickening_of_dist_le _ _ _ K (hK' j) ?_
    rw [hσ2 j _ (hmem j s) _ (ht j)]
    exact abs_clamp_sub_le (ht j)
  obtain ⟨η, -, hη⟩ := exists_cluster_approx (fun s : ℝ ↦ cthickening |s| K)
    (fun s ↦ hK.cthickening) f hfK
  refine ⟨η, fun s s' ↦ ?_⟩
  refine cluster_dist_eq hη s s' _ ⟨⌈|s| + |s'|⌉₊, fun j hj ↦ ?_⟩
  have hj' : |s| + |s'| ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have ⟨a1, a2⟩ := hrange j
  have key : ∀ u : ℝ, |u| ≤ j → max 0 (min (dist (x j) (y j)) (t j + u)) = t j + u := fun u hu ↦ by
    have := neg_abs_le u
    have := le_abs_self u
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  simp only [hf]
  rw [key s (by linarith [abs_nonneg s']), key s' (by linarith [abs_nonneg s]),
    hσ2 j _ ?_ _ ?_]
  · congr 1; ring
  · rw [← key s (by linarith [abs_nonneg s'])]; exact hmem j s
  · rw [← key s' (by linarith [abs_nonneg s])]; exact hmem j s'

end RicciGeometry
