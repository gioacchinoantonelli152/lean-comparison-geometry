module

public import RicciGeometry.Splitting.CGFamily
public import RicciGeometry.Splitting.CGRay
public import IntermediateCurvature.Paper.Split
public import IntermediateCurvature.Splitting.Lemma41Const

/-!
# Auxiliary lemmas for the compactness of the level set of a splitting family

* `isGeodesicSpace_of_lipschitz`: a geodesic space with a `1`-Lipschitz map onto `Y` which has
  "short lifts" of pairs makes `Y` geodesic (the projection onto `N` of a segment of `N ×_{l²} 𝔼 d`);
* `IsSplittingFamily.exists_isometryEquiv_metricOf`: the splitting isometry of
  `IsSplittingFamily.exists_isometryEquiv`, transported to `MetricOf M` and the level set as a subset
  of `MetricOf M`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A `1`-Lipschitz image of a geodesic space is geodesic provided every pair of image points has
lifts that are no farther apart. -/
theorem isGeodesicSpace_of_lipschitz {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : IsGeodesicSpace X) (f : X → Y) (hf : LipschitzWith 1 f)
    (h : ∀ y₁ y₂ : Y, ∃ p₁ p₂ : X, f p₁ = y₁ ∧ f p₂ = y₂ ∧ dist p₁ p₂ ≤ dist y₁ y₂) :
    IsGeodesicSpace Y := by
  intro y₁ y₂
  obtain ⟨p₁, p₂, h1, h2, hd⟩ := h y₁ y₂
  have hle : dist y₁ y₂ ≤ dist p₁ p₂ := by
    rw [← h1, ← h2]; simpa using hf.dist_le_mul p₁ p₂
  have hD : dist p₁ p₂ = dist y₁ y₂ := le_antisymm hd hle
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := hX p₁ p₂
  rw [hD] at hσ1 hσ
  set D := dist y₁ y₂ with hDdef
  refine ⟨fun t ↦ f (σ t), by simp [hσ0, h1], by simp [hσ1, h2], ?_⟩
  have h0 : f (σ 0) = y₁ := by rw [hσ0, h1]
  have h1' : f (σ D) = y₂ := by rw [hσ1, h2]
  have key : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, s ≤ t → dist (f (σ s)) (f (σ t)) = |s - t| := by
    intro s hs t ht hst
    have hup : dist (f (σ s)) (f (σ t)) ≤ |s - t| := by
      have := hf.dist_le_mul (σ s) (σ t)
      rw [hσ s hs t ht] at this
      simpa using this
    have hs0 : dist y₁ (f (σ s)) ≤ s := by
      have := hf.dist_le_mul (σ 0) (σ s)
      rw [h0, hσ 0 ⟨le_rfl, by linarith [hs.1, hs.2]⟩ s hs] at this
      simpa [abs_of_nonneg hs.1] using this
    have ht0 : dist (f (σ t)) y₂ ≤ D - t := by
      have := hf.dist_le_mul (σ t) (σ D)
      rw [h1', hσ t ht D ⟨by linarith [ht.1, ht.2], le_rfl⟩] at this
      simpa [abs_of_nonpos (by linarith [ht.2] : t - D ≤ 0)] using this
    have htri := dist_triangle4 y₁ (f (σ s)) (f (σ t)) y₂
    rw [abs_of_nonpos (by linarith : s - t ≤ 0)] at hup ⊢
    linarith
  intro s hs t ht
  rcases le_total s t with hst | hst
  · exact key s hs t ht hst
  · rw [dist_comm, abs_sub_comm]; exact key t ht s hs hst

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- The splitting isometry on `MetricOf M`: `MetricOf M ≃ᵢ N ×_{l²} 𝔼 d`, where `N` is the level set
`{u = 0}` as a subset of the metric space `MetricOf M`; the `𝔼 d` component is `x ↦ (u_i x)_i`. -/
theorem IsSplittingFamily.exists_isometryEquiv_metricOf (hRic : RicciGE n M 0) {d : ℕ}
    {u : Fin d → M → ℝ} (hu : IsSplittingFamily (n := n) u) :
    ∃ f : MetricOf M ≃ᵢ WithLp 2 ({x : MetricOf M | ∀ i, u i (ofMetricOf x) = 0} × 𝔼 d),
      ∀ x, (f x).snd = WithLp.toLp 2 (fun i ↦ u i (ofMetricOf x)) := by
  obtain ⟨e, he⟩ := hu.exists_isometryEquiv hRic
  let ψ : WithLp 2 ({x : M | ∀ i, u i x = 0} × 𝔼 d) ≃ᵢ
      WithLp 2 ({x : MetricOf M | ∀ i, u i (ofMetricOf x) = 0} × 𝔼 d) :=
    IsometryEquiv.refl _
  exact ⟨⟨e.toEquiv.trans ψ.toEquiv, fun p q ↦ e.isometry p q⟩, he⟩

end RicciGeometry
