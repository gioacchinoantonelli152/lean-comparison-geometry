module

public import RicciGeometry.Metric.RayLine
public import RicciGeometry.Splitting.CGBusemann

/-!
# Cluster points of segments are rays

One Tychonoff cluster-point argument (`exists_cluster_approx`) serves three statements used in
Lecture 13:

* `exists_isRay_cluster` — the generic lemma: a sequence of maps `a j : [0, ∞) → X` from a common
  base point, which are `d(a j s, x₀) ≤ s`, lie in a closed set `K`, and are isometric on `[0, D j]`
  with `D j → ∞`, has a cluster map `η` which is a ray from `x₀` in `K`, approximated on finite
  sets by `a j`.
* `exists_isRay_of_segments_in_closed` — arbitrarily long segments from `x₀` inside a closed set `K`
  give a ray from `x₀` inside `K` (Prop 13.6 (2)).
* `exists_isRay_busemann_sub` — Step 1 of Lemma 13.4: for a ray `γ` in a proper geodesic space and
  any `x`, there is a ray `σ` from `x` with `b_γ(σ t) = b_γ(x) - t`.
-/

@[expose] public section

noncomputable section

open scoped NNReal
open Filter Topology Set Metric

namespace RicciGeometry

section Cluster

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- **Generic ray-cluster lemma.** -/
theorem exists_isRay_cluster (x₀ : X) {K : Set X} (hK : IsClosed K) (a : ℕ → ℝ≥0 → X) (D : ℕ → ℝ)
    (hD : ∀ T : ℝ, ∃ J : ℕ, ∀ j, J ≤ j → T ≤ D j)
    (haK : ∀ j s, a j s ∈ K) (hle : ∀ j (s : ℝ≥0), dist (a j s) x₀ ≤ s)
    (hiso : ∀ j (s t : ℝ≥0), (s : ℝ) ≤ D j → (t : ℝ) ≤ D j → dist (a j s) (a j t) = |(s : ℝ) - t|) :
    ∃ η : ℝ≥0 → X, η 0 = x₀ ∧ IsRay η ∧ (∀ s, η s ∈ K) ∧
      ∀ (S : Finset ℝ≥0) (ε : ℝ), 0 < ε → ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∀ s ∈ S, dist (η s) (a j s) < ε := by
  classical
  obtain ⟨η, hηC, hη⟩ := exists_cluster_approx (fun s : ℝ≥0 ↦ closedBall x₀ (s : ℝ) ∩ K)
    (fun s ↦ (isCompact_closedBall _ _).inter_right hK) a
    (fun j s ↦ ⟨by simpa [dist_comm] using hle j s, haK j s⟩)
  have hη0 : η 0 = x₀ := by simpa using (hηC 0).1
  refine ⟨η, hη0, fun s t ↦ ?_, fun s ↦ (hηC s).2, hη⟩
  obtain ⟨J, hJ⟩ := hD (max (s : ℝ) t)
  refine cluster_dist_eq hη s t _ ⟨J, fun j hj ↦ ?_⟩
  have h := hJ j hj
  exact hiso j s t ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)

/-- Arbitrarily long segments from `x₀` inside a closed set `K` give a ray from `x₀` inside `K`. -/
theorem exists_isRay_of_segments_in_closed {K : Set X} (hK : IsClosed K) (x₀ : X)
    (h : ∀ R : ℝ, ∃ (D : ℝ) (σ : ℝ → X), R ≤ D ∧ σ 0 = x₀ ∧ (∀ s ∈ Icc 0 D, σ s ∈ K) ∧
      ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, dist (σ s) (σ t) = |s - t|) :
    ∃ γ : ℝ≥0 → X, γ 0 = x₀ ∧ IsRay γ ∧ ∀ t, γ t ∈ K := by
  choose D σ hRD h0 hK' hiso using fun j : ℕ ↦ h j
  have hD0 : ∀ j, 0 ≤ D j := fun j ↦ (Nat.cast_nonneg j).trans (hRD j)
  have hmin : ∀ j (s : ℝ≥0), min (s : ℝ) (D j) ∈ Icc 0 (D j) := fun j s ↦
    ⟨le_min s.2 (hD0 j), min_le_right _ _⟩
  have hle : ∀ j (s : ℝ≥0), dist (σ j (min (s : ℝ) (D j))) x₀ ≤ s := by
    intro j s
    have := hiso j _ (hmin j s) 0 ⟨le_rfl, hD0 j⟩
    rw [h0 j] at this
    rw [this, sub_zero, abs_of_nonneg (hmin j s).1]
    exact min_le_left _ _
  have hI : ∀ j (s t : ℝ≥0), (s : ℝ) ≤ D j → (t : ℝ) ≤ D j →
      dist (σ j (min (s : ℝ) (D j))) (σ j (min (t : ℝ) (D j))) = |(s : ℝ) - t| := by
    intro j s t hs ht
    rw [hiso j _ (hmin j s) _ (hmin j t), min_eq_left hs, min_eq_left ht]
  obtain ⟨η, h0η, hη, hηK, -⟩ := exists_isRay_cluster x₀ hK (fun j s ↦ σ j (min (s : ℝ) (D j)))
    D (fun T ↦ ⟨⌈T⌉₊, fun j hj ↦ (Nat.le_ceil T).trans ((by exact_mod_cast hj : (⌈T⌉₊ : ℝ) ≤ j).trans
      (hRD j))⟩)
    (fun j s ↦ hK' j _ (hmin j s)) hle hI
  exact ⟨η, h0η, hη, hηK⟩

end Cluster

section Busemann

open IntermediateCurvature

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- **Lemma 13.4, Step 1** (metric form, p. 71): for a ray `γ` in a proper geodesic space and any
`x`, there is a ray `σ` from `x` with `b_γ(σ t) = b_γ(x) - t`. -/
theorem exists_isRay_busemann_sub (hX : IsGeodesicSpace X) {γ : ℝ≥0 → X} (hγ : IsRay γ) (x : X) :
    ∃ σ : ℝ≥0 → X, IsRay σ ∧ σ 0 = x ∧ ∀ t : ℝ≥0, busemann γ (σ t) = busemann γ x - t := by
  classical
  choose σ hσ0 hσ1 hσ2 using fun j : ℕ ↦ hX x (γ j)
  set D : ℕ → ℝ := fun j ↦ dist x (γ j) with hDdef
  have hD0 : ∀ j, 0 ≤ D j := fun j ↦ dist_nonneg
  have hDj : ∀ j : ℕ, (j : ℝ) - dist x (γ 0) ≤ D j := by
    intro j
    have h1 := dist_triangle (γ 0) x (γ j)
    have h2 := hγ.dist_zero (j : ℝ≥0)
    rw [dist_comm] at h2
    rw [dist_comm (γ 0) x] at h1
    simp only [NNReal.coe_natCast] at h2
    simp only [hDdef]
    linarith
  have hmin : ∀ j (s : ℝ≥0), min (s : ℝ) (D j) ∈ Icc 0 (D j) := fun j s ↦
    ⟨le_min s.2 (hD0 j), min_le_right _ _⟩
  have hle : ∀ j (s : ℝ≥0), dist (σ j (min (s : ℝ) (D j))) x ≤ s := by
    intro j s
    have := hσ2 j _ (hmin j s) 0 ⟨le_rfl, hD0 j⟩
    rw [hσ0 j] at this
    rw [this, sub_zero, abs_of_nonneg (hmin j s).1]
    exact min_le_left _ _
  have hI : ∀ j (s t : ℝ≥0), (s : ℝ) ≤ D j → (t : ℝ) ≤ D j →
      dist (σ j (min (s : ℝ) (D j))) (σ j (min (t : ℝ) (D j))) = |(s : ℝ) - t| := by
    intro j s t hs ht
    rw [hσ2 j _ (hmin j s) _ (hmin j t), min_eq_left hs, min_eq_left ht]
  obtain ⟨η, h0η, hη, -, happrox⟩ := exists_isRay_cluster x isClosed_univ
    (fun j s ↦ σ j (min (s : ℝ) (D j))) D
    (fun T ↦ ⟨⌈T + dist x (γ 0)⌉₊, fun j hj ↦ by
      have := (Nat.le_ceil (T + dist x (γ 0))).trans (by exact_mod_cast hj : (⌈T + dist x (γ 0)⌉₊ : ℝ) ≤ j)
      linarith [hDj j]⟩)
    (fun j s ↦ mem_univ _) hle hI
  refine ⟨η, hη, h0η, fun t ↦ ?_⟩
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  have hU := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_busemann hγ (isCompact_closedBall x (t : ℝ))) (ε / 3) hε3
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hU)
  obtain ⟨j, hj, hd⟩ := happrox {t} (ε / 3) hε3 (max J₁ ⌈(t : ℝ) + dist x (γ 0)⌉₊)
  have hd := hd t (by simp)
  have htD : (t : ℝ) ≤ D j := by
    have h1 := (Nat.le_ceil ((t : ℝ) + dist x (γ 0))).trans
      (by exact_mod_cast (le_max_right _ _).trans hj : (⌈(t : ℝ) + dist x (γ 0)⌉₊ : ℝ) ≤ j)
    linarith [hDj j]
  have hat : σ j (min (t : ℝ) (D j)) = σ j t := by rw [min_eq_left htD]
  rw [hat] at hd
  have hy : σ j t ∈ closedBall x (t : ℝ) := by
    have := hσ2 j t ⟨t.2, htD⟩ 0 ⟨le_rfl, hD0 j⟩
    rw [hσ0 j] at this
    rw [mem_closedBall, this, sub_zero]; exact (abs_of_nonneg t.2).le
  have hx : x ∈ closedBall x (t : ℝ) := mem_closedBall_self t.2
  have hb1 := hJ₁ j ((le_max_left _ _).trans hj) (σ j t) hy
  have hb2 := hJ₁ j ((le_max_left _ _).trans hj) x hx
  have hap : busemannApprox γ (j : ℝ≥0) (σ j t) = busemannApprox γ (j : ℝ≥0) x - t := by
    rw [busemannApprox_eq, busemannApprox_eq]
    have h3 := hσ2 j t ⟨t.2, htD⟩ _ ⟨hD0 j, le_rfl⟩
    rw [hσ1 j] at h3
    rw [h3, abs_of_nonpos (by linarith)]
    simp only [hDdef]
    ring
  have hl := (lipschitzWith_busemann hγ).dist_le_mul (η t) (σ j t)
  simp only [NNReal.coe_one, one_mul] at hl
  have hl' : dist (busemann γ (η t)) (busemann γ (σ j t)) < ε / 3 := lt_of_le_of_lt hl hd
  rw [Real.dist_eq, abs_lt] at hb1 hb2 hl'
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, hl'.1, hl'.2]

end Busemann

end RicciGeometry
