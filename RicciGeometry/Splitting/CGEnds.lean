module

public import RicciGeometry.Splitting.CGEndsAux
public import RicciGeometry.Splitting.CGCorollary1217

/-!
# Ends (Definition 12.1), Exercise 12.4 and Exercise 12.14 (lecture notes pp. 64, 67)

Printed: "Definition 12.1. Let `M` be a differentiable manifold, and let `K ⊂ M` be compact. An *end of `M`
with respect to `K`* is a connected component `E` of `M ∖ K` such that `Ē` is noncompact."
"Exercise 12.2. Take a compact exhaustion `K_j ↑ M`. Show that `#{ends of M} := lim_j #{ends of M wrt K_j}`
is independent of the exhaustion."  "Exercise 12.4. If `(M, g)` is complete and has two ends, then it
has a line."  "Exercise 12.14. There is no complete noncompact manifold with `Ric > 0` and two ends."

Readings.
* `IsEndWrt K E`: `E` is the connected component (`connectedComponentIn Kᶜ x`, `x ∉ K`) of the open set
  `M ∖ K` and `closure E` is not compact.  `K` is arbitrary in the definition (compact where used).
* `numEnds K` for a compact exhaustion `K` (Mathlib's `CompactExhaustion`) is the supremum over `j` of
  `numEndsWrt (K j)` in `ℕ∞`; the counts are nondecreasing in `j` (so the supremum is the printed
  limit).  `HasTwoEnds M` : some compact exhaustion has `numEnds = 2`.  Exercise 12.2 (independence) is
  not used: `HasTwoEnds` is the weakest reading (the stronger `∀`-reading implies it, as
  exhaustions exist on a connected manifold).  Only `2 ≤ numEndsWrt (K j)` for one `j` is used.
* `M` connected (author's convention of 2026-11-29).  `Ric > 0` is the pointwise hypothesis of Corollary 12.17.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Ends

variable {X : Type*} [TopologicalSpace X]

/-- **Definition 12.1**: `E` is an end of `X` with respect to `K`: a connected component of `X ∖ K`
with noncompact closure. -/
def IsEndWrt (K E : Set X) : Prop :=
  (∃ x ∈ Kᶜ, E = connectedComponentIn Kᶜ x) ∧ ¬ IsCompact (closure E)

/-- The number of ends of `X` with respect to `K` (in `ℕ∞`). -/
def numEndsWrt (K : Set X) : ℕ∞ := {E : Set X | IsEndWrt K E}.encard

/-- The number of ends of `X`, computed along a compact exhaustion `K_j ↑ X` (Exercise 12.2): the
supremum (= limit, the counts being nondecreasing) of the numbers of ends with respect to `K_j`. -/
def numEnds (K : CompactExhaustion X) : ℕ∞ := ⨆ j, numEndsWrt (K j)

/-- `X` has two ends: some compact exhaustion has exactly two ends. -/
def HasTwoEnds (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ K : CompactExhaustion X, numEnds K = 2

theorem exists_two_le_numEndsWrt_of_hasTwoEnds (h : HasTwoEnds X) :
    ∃ K : Set X, IsCompact K ∧ 2 ≤ numEndsWrt K := by
  obtain ⟨K, hK⟩ := h
  by_contra hcon
  push Not at hcon
  have : numEnds K ≤ 1 := iSup_le fun j ↦ by
    have := hcon (K j) (K.isCompact j)
    generalize numEndsWrt (K j) = x at this ⊢
    induction x using ENat.recTopCoe with
    | top => simp at this
    | coe k => norm_cast at this ⊢; omega
  rw [hK] at this
  norm_num at this

/-- Preconnected sets meeting two distinct components of `X ∖ K` meet `K`. -/
theorem preconnected_meets_of_components {K : Set X} {a b : X}
    (hne : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    ∀ x ∈ connectedComponentIn Kᶜ a, ∀ y ∈ connectedComponentIn Kᶜ b, ∀ A : Set X,
      IsPreconnected A → x ∈ A → y ∈ A → (A ∩ K).Nonempty := by
  intro x hx y hy A hA hxA hyA
  by_contra hcon
  have hAK : A ⊆ Kᶜ := fun z hz hzK ↦ hcon ⟨z, hz, hzK⟩
  have h1 := hA.subset_connectedComponentIn hxA hAK hyA
  apply hne
  rw [connectedComponentIn_eq hx, connectedComponentIn_eq hy,
    connectedComponentIn_eq h1]

end Ends

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

include n

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- A set with noncompact closure is unbounded for the metric `MetricOf M`. -/
theorem exists_far_of_not_isCompact_closure {E : Set M} (hE : ¬ IsCompact (closure E)) (x₀ : M) :
    ∀ R : ℝ, ∃ x ∈ E, R ≤ dist (toMetricOf x₀) (toMetricOf x) := by
  have : ProperSpace (MetricOf M) := properSpace_metricOf 𝓘(ℝ, 𝔼 n) M
  intro R
  by_contra h
  push Not at h
  let E' : Set (MetricOf M) := E
  have hE' : ¬ IsCompact (closure E') := hE
  apply hE'
  have hsub : E' ⊆ closedBall (toMetricOf x₀) R := fun x hx ↦
    mem_closedBall.2 (by rw [dist_comm]; exact (h (ofMetricOf x) hx).le)
  exact (isCompact_closedBall (toMetricOf x₀) R).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall)

/-- **Exercise 12.4**, supporting form: if `M ∖ K` has two distinct ends for a compact `K`, then
`M` has a line. -/
theorem exists_isGeodesicLine_of_two_le_numEndsWrt {K : Set M} (hK : IsCompact K)
    (h : 2 ≤ numEndsWrt K) : ∃ γ : ℝ → M, IsGeodesicLine (n := n) γ := by
  have h1 : 1 < ({E : Set M | IsEndWrt K E}).encard := lt_of_lt_of_le (by norm_num) h
  obtain ⟨E₁, E₂, ⟨⟨a, -, rfl⟩, hn₁⟩, ⟨⟨b, -, rfl⟩, hn₂⟩, hne⟩ := Set.one_lt_encard_iff.1 h1
  have : ProperSpace (MetricOf M) := properSpace_metricOf 𝓘(ℝ, 𝔼 n) M
  have hgeo : IsGeodesicSpace (MetricOf M) := (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 n) M).exists_shortestPath
  obtain ⟨η, hη⟩ := exists_isLine_of_separated (X := MetricOf M) hgeo (K := K) hK
    (connectedComponentIn Kᶜ a) (connectedComponentIn Kᶜ b) (toMetricOf a)
    (exists_far_of_not_isCompact_closure (n := n) hn₁ a)
    (exists_far_of_not_isCompact_closure (n := n) hn₂ a)
    (preconnected_meets_of_components hne)
  refine ⟨fun t ↦ ofMetricOf (η t), ?_⟩
  rw [isGeodesicLine_iff]; exact hη

/-- **Exercise 12.4** (p. 64): a complete (connected) manifold with two ends has a line. -/
theorem exists_isGeodesicLine_of_hasTwoEnds (h : HasTwoEnds M) :
    ∃ γ : ℝ → M, IsGeodesicLine (n := n) γ := by
  obtain ⟨K, hK, h2⟩ := exists_two_le_numEndsWrt_of_hasTwoEnds h
  exact exists_isGeodesicLine_of_two_le_numEndsWrt hK h2

/-- **Exercise 12.14** (p. 67): there is no complete (connected) noncompact manifold with `Ric > 0`
and two ends.  (`Ric > 0` as in Corollary 12.17: for every point, orthonormal basis and `v ≠ 0`,
`0 < ∑ i, ⟨R(v, e_i) e_i, v⟩`; it gives `Ric ≥ 0`.) -/
theorem not_hasTwoEnds_of_ricci_pos (_hnc : ¬ CompactSpace M)
    (hpos : ∀ (p : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) p),
      v ≠ 0 → 0 < ∑ i, ⟪riemannCurvature p v (e i) (e i), v⟫) :
    ¬ HasTwoEnds M := by
  intro h2
  obtain ⟨γ, hγ⟩ := exists_isGeodesicLine_of_hasTwoEnds (n := n) h2
  have hRic : RicciGE n M 0 := by
    intro x e v
    by_cases hv : v = 0
    · subst hv; simp
    · simpa using (hpos x e v hv).le
  exact corollary_12_17_a hRic (γ 0) (hpos (γ 0)) ⟨γ, hγ⟩

end RicciGeometry
