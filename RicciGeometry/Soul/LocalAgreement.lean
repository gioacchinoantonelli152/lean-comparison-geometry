module

public import RicciGeometry.Soul.LocalAgreementAux

/-!
# Local agreement `C ∩ U = Q ∩ U`; Lemma 13.7, items 1 and 2

Lecture notes, Lemma 13.7, pp. 74-75.

* `exists_inter_subset_of_setDim` -- item 2 for `Q`: for a totally convex `C`, an embedded
  `k`-submanifold `Q ⊆ C` with `k = dim C` and `p ∈ Q`, there is an open `U ∋ p` with
  `C ∩ U ⊆ Q` (so `C ∩ U = Q ∩ U`). Proof: otherwise points `y_j ∈ C \ Q` accumulate at `p`; for
  `y` close to `p` a closest point of `Q` exists in the interior of a compact parameter ball, and
  `false_of_closest_point` gives the contradiction (cone over `Q`);
* `exists_relInt_inter_eq` -- Lemma 13.7 (2): `ri C ∩ U = C ∩ U` near each `x ∈ ri C`;
* `isEmbeddedSubmanifold_relInt` -- Lemma 13.7 (1): `ri C` is an embedded `dim C`-submanifold.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Lemma 13.7 (2) for a top-dimensional submanifold `Q`.** If `C` is totally convex,
`Q ⊆ C` is an embedded `dim C`-submanifold and `p ∈ Q`, then `C ∩ U ⊆ Q` for some open `U ∋ p`. -/
theorem exists_inter_subset_of_setDim {C Q : Set M} (hC : IsTotallyConvex (n := n) C)
    (hQC : Q ⊆ C) (hQ : IsEmbeddedSubmanifold (n := n) (setDim (n := n) C) Q) {p : M}
    (hp : p ∈ Q) : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ C ∩ U ⊆ Q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: points are open
    have hopen : IsOpen ({p} : Set M) :=
      isOpen_of_isEmbeddedSubmanifold_dim (isEmbeddedSubmanifold_singleton (n := 0) p)
    refine ⟨{p}, hopen, rfl, ?_⟩
    rintro x ⟨-, hx⟩
    rw [mem_singleton_iff.1 hx]; exact hp
  obtain ⟨U₁, W, φ, hl, hpU⟩ := hQ p hp
  obtain ⟨-, hW, hφ, -, himg, hemb⟩ := id hl
  obtain ⟨w₀, hw₀W, hw₀p⟩ : p ∈ φ '' W := himg ▸ ⟨hp, hpU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW w₀ hw₀W
  set r : ℝ := ε / 2 with hr
  have hrpos : 0 < r := by positivity
  have hBW : closedBall w₀ r ⊆ W := fun w hw ↦ hball (by
    rw [Metric.mem_ball]; have := mem_closedBall.1 hw; linarith)
  have hcont : ContinuousOn φ W := hφ.continuousOn
  -- the sphere `S` avoids `p` under `φ`
  have hKc : IsCompact (φ '' sphere w₀ r) :=
    (isCompact_sphere w₀ r).image_of_continuousOn (hcont.mono ((sphere_subset_closedBall).trans hBW))
  have hpK : p ∉ φ '' sphere w₀ r := by
    rintro ⟨s, hs, hsp⟩
    have hsW : s ∈ W := hBW (sphere_subset_closedBall hs)
    have : (⟨s, hsW⟩ : W) = ⟨w₀, hw₀W⟩ := hemb.injective (by
      show φ s = φ w₀
      rw [hsp, hw₀p])
    have hs0 : s = w₀ := congrArg Subtype.val this
    rw [hs0, mem_sphere, dist_self] at hs
    linarith
  obtain ⟨δ, hδ, hδK⟩ := Metric.nhds_basis_eball.mem_iff.1
    (hKc.isClosed.isOpen_compl.mem_nhds hpK)
  by_contra hno
  push Not at hno
  obtain ⟨y, ⟨hyC, hyρ⟩, hyQ⟩ := not_subset.1 (hno (Metric.eball p (δ / 2)) Metric.isOpen_eball
    (Metric.mem_eball_self (ENNReal.half_pos hδ.ne')))
  have hyd : edist y p < δ / 2 := hyρ
  -- minimize `d(y, φ ·)` on the closed parameter ball
  have hBc : IsCompact (closedBall w₀ r) := isCompact_closedBall w₀ r
  have hfc : ContinuousOn (fun w ↦ edist y (φ w)) (closedBall w₀ r) :=
    (continuous_const.edist continuous_id).comp_continuousOn (hcont.mono hBW)
  obtain ⟨w₁, hw₁B, hw₁min⟩ := hBc.exists_isMinOn ⟨w₀, mem_closedBall_self hrpos.le⟩ hfc
  have hw₁r : dist w₁ w₀ < r := by
    refine lt_of_le_of_ne (mem_closedBall.1 hw₁B) fun heq ↦ ?_
    have hw₁S : w₁ ∈ sphere w₀ r := heq
    have h1 : δ ≤ edist (φ w₁) p := by
      by_contra hlt
      exact hδK (show φ w₁ ∈ Metric.eball p δ from not_le.1 hlt) ⟨w₁, hw₁S, rfl⟩
    have h2 : edist y (φ w₁) ≤ edist y p := by
      have := hw₁min (mem_closedBall_self hrpos.le)
      change edist y (φ w₁) ≤ edist y (φ w₀) at this
      rwa [hw₀p] at this
    have h3 : edist (φ w₁) p ≤ edist (φ w₁) y + edist y p := edist_triangle _ _ _
    have h4 : edist (φ w₁) p ≤ edist y p + edist y p := by
      rw [edist_comm (φ w₁) y] at h3
      exact h3.trans ((add_le_add_left h2 _).trans_eq (add_comm _ _))
    have h5 : edist y p + edist y p < δ / 2 + δ / 2 := ENNReal.add_lt_add hyd hyd
    rw [ENNReal.add_halves] at h5
    exact absurd (h1.trans h4) (not_le.2 h5)
  have hw₁W : w₁ ∈ W := hBW hw₁B
  have hmin : ∀ᶠ w in 𝓝 w₁, edist y (φ w₁) ≤ edist y (φ w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show w₁ ∈ ball w₀ r from hw₁r)] with w hw
    exact hw₁min (ball_subset_closedBall hw)
  exact false_of_closest_point hn hC hQC hl rfl hyC hyQ hw₁W hmin

section Items

variable {C : Set M}

/-- **Lemma 13.7 (2).** Near each `x ∈ ri C`, the sets `ri C` and `C` agree. -/
theorem exists_relInt_inter_eq (_hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (_hcpt : IsCompact C) (x : M) (hx : x ∈ relInt (n := n) C) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ relInt (n := n) C ∩ U = C ∩ U := by
  obtain ⟨Q, ⟨hQC, hQ⟩, hxQ⟩ := hx
  obtain ⟨U, hU, hxU, hUQ⟩ := exists_inter_subset_of_setDim htc hQC hQ hxQ
  refine ⟨U, hU, hxU, Subset.antisymm ?_ ?_⟩
  · exact inter_subset_inter_left _ (relInt_subset C)
  · intro z hz
    exact ⟨subset_relInt_of_isEmbeddedSubmanifold hQC hQ (hUQ hz), hz.2⟩

/-- **Lemma 13.7 (1).** `ri C` is a smooth embedded `dim C`-dimensional submanifold. -/
theorem isEmbeddedSubmanifold_relInt (_hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (_hcpt : IsCompact C) :
    IsEmbeddedSubmanifold (n := n) (setDim (n := n) C) (relInt (n := n) C) := by
  refine isEmbeddedSubmanifold_of_local fun p hp ↦ ?_
  obtain ⟨Q, ⟨hQC, hQ⟩, hpQ⟩ := id hp
  obtain ⟨U, hU, hpU, hUQ⟩ := exists_inter_subset_of_setDim htc hQC hQ hpQ
  refine ⟨Q, U, hU, hpU, hQ, Subset.antisymm ?_ ?_⟩
  · intro z hz
    exact ⟨hUQ ⟨relInt_subset C hz.1, hz.2⟩, hz.2⟩
  · intro z hz
    exact ⟨subset_relInt_of_isEmbeddedSubmanifold hQC hQ hz.1, hz.2⟩

end Items

end RicciGeometry
