module

public import RicciGeometry.Splitting.CGCoverCompactAux
public import RicciGeometry.Splitting.CGFamilyLine
public import RicciGeometry.Metric.ProductLineIso
public import RicciGeometry.Metric.RayLine
public import RicciGeometry.Covering.CoverComplete
public import RicciGeometry.Covering.DeckIsometry
public import RicciGeometry.Covering.FundamentalGroupFinite
public import RicciGeometry.Covering.LocalIsometryCurvature

/-!
# Compactness of the level set of a maximal splitting family on a universal cover

Let `pr : M' → M` be a Riemannian cover of a compact
connected `M` with `Ric ≥ 0`, `M'` simply connected, and `u` a splitting family on `M'` with no
geodesic line in `N = {u = 0}`.  Then `N` is compact.

Proof (in `X = MetricOf M'`, `N ⊆ X` with the induced metric, `f : X ≃ᵢ N ×_{l²} 𝔼 d`):
`N` contains no metric line (a line of `N` is a line of `X`, hence a geodesic line by
`isGeodesicLine_iff`); `N` is proper (closed in `X`) and geodesic (projection of segments of `X`);
if `N` is not compact it contains a ray, the cocompact-line lemma with the deck isometries and the
fundamental set yields a line `η` of `X`; deck isometries preserve slices (`isometryEquiv_prod_snd_eq`),
so the `𝔼 d` coordinate of `η` is constant, contradicting the classification of lines of
`N ×_{l²} 𝔼 d` (`isLine_prod_eq`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M']

/-- A deck isometry of `M'`, as an isometry of the metric space `MetricOf M'`. -/
def deckToMetricOf [ConnectedSpace M'] (T : M' ≃ᵢ M') : MetricOf M' ≃ᵢ MetricOf M' :=
  ⟨T.toEquiv, fun p q ↦ T.isometry p q⟩

/-- **Compactness of the level set of a maximal splitting family on a universal cover of a compact
manifold.**  `pr : M' → M` is a Riemannian cover of a compact connected `M` with `Ric ≥ 0`, `M'`
simply connected, `u` a splitting family on `M'` whose level set `N = {u = 0}` contains no geodesic
line (the maximality clause of `exists_maximal_splittingFamily`).  Then `N` is compact. -/
theorem IsRiemannianCover.isCompact_levelSet_of_maximal [CompactSpace M] [ConnectedSpace M]
    [SimplyConnectedSpace M'] {pr : M' → M} (hpr : IsRiemannianCover (n := n) pr)
    (hRic : RicciGE n M 0) {d : ℕ} {u : Fin d → M' → ℝ} (hu : IsSplittingFamily (n := n) u)
    (hmax : ¬ ∃ γ : ℝ → M', IsGeodesicLine (n := n) γ ∧ ∀ t i, u i (γ t) = 0) :
    IsCompact {x : M' | ∀ i, u i x = 0} := by
  classical
  have : Nonempty M' := nonempty_of_simplyConnectedSpace M'
  have : ConnectedSpace M' := connectedSpace_of_simplyConnectedSpace M'
  have : CompleteSpace M' := hpr.completeSpace
  have hRic' : RicciGE n M' 0 :=
    LocalIsometry.ricciGE_of_inner_mfderiv hpr.inner_mfderiv hpr.isLocalDiffeomorph.contMDiff hRic
  have : ProperSpace (MetricOf M') := properSpace_metricOf 𝓘(ℝ, 𝔼 n) M'
  have hgeo : IsGeodesicSpace (MetricOf M') :=
    (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 n) M').isGeodesicSpace
  set S : Set (MetricOf M') := {x | ∀ i, u i (ofMetricOf x) = 0} with hS
  obtain ⟨f, hf⟩ : ∃ f : MetricOf M' ≃ᵢ WithLp 2 (S × 𝔼 d),
      ∀ x, (f x).snd = WithLp.toLp 2 (fun i ↦ u i (ofMetricOf x)) :=
    hu.exists_isometryEquiv_metricOf hRic'
  -- `N` contains no metric line
  have hN : ∀ γ : ℝ → S, ¬ IsLine γ := by
    intro γ hγ
    refine hmax ⟨fun t ↦ ofMetricOf (γ t).1, ?_, fun t i ↦ (γ t).2 i⟩
    rw [isGeodesicLine_iff]
    intro s t
    have := hγ s t
    rw [Subtype.dist_eq] at this
    exact this
  -- `N` is proper
  have hclosed : IsClosed S := by
    have : S = ⋂ i, (fun x : MetricOf M' ↦ u i (ofMetricOf x)) ⁻¹' {0} := by
      ext x; simp [hS]
    rw [this]
    exact isClosed_iInter fun i ↦ (isClosed_singleton).preimage (hu.1 i).continuous
  have : ProperSpace S := ProperSpace.of_isClosed hclosed
  -- `N` is geodesic
  have hgeoS : IsGeodesicSpace S := by
    refine isGeodesicSpace_of_lipschitz hgeo (fun x ↦ (f x).fst)
      (LipschitzWith.of_dist_le_mul fun a b ↦ ?_) fun y₁ y₂ ↦ ?_
    · have := dist_fst_le_withLp_two (f a) (f b)
      simpa using this.trans_eq (f.dist_eq a b)
    · refine ⟨f.symm (WithLp.toLp 2 (y₁, 0)), f.symm (WithLp.toLp 2 (y₂, 0)), by simp, by simp, ?_⟩
      rw [f.symm.dist_eq]
      have := prod_dist_sq_of_L2 (WithLp.toLp 2 (y₁, (0 : 𝔼 d))) (WithLp.toLp 2 (y₂, (0 : 𝔼 d)))
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self] at this
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [this]; ring_nf; rfl)
  by_contra hnc
  have hSnc : ¬ CompactSpace S := fun hc ↦ hnc (by
    have := isCompact_iff_compactSpace.2 hc
    exact this)
  obtain ⟨y₀⟩ : Nonempty S := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    exact hSnc inferInstance
  obtain ⟨γS, -, hray⟩ := exists_isRay_of_not_compactSpace hgeoS hSnc y₀
  set γ : ℝ≥0 → MetricOf M' := fun s ↦ (γS s).1 with hγdef
  have hγ : IsRay γ := fun s t ↦ by
    have := hray s t
    rw [Subtype.dist_eq] at this
    exact this
  -- fundamental set and deck isometries
  obtain ⟨K', hK'0, hKsurj⟩ := hpr.exists_isCompact_surjOn_of_connected
  have hK' : IsCompact (K' : Set (MetricOf M')) := hK'0
  set G : Set (MetricOf M' ≃ᵢ MetricOf M') :=
    {g | ∃ T : M' ≃ᵢ M', (∀ x, pr (T x) = pr x) ∧ g = deckToMetricOf T} with hG
  have hGK : ∀ x : MetricOf M', ∃ g ∈ G, g x ∈ (K' : Set (MetricOf M')) := by
    intro x
    obtain ⟨y, hy, hpy⟩ := hKsurj (pr (ofMetricOf x))
    obtain ⟨T, hT, hTx⟩ := hpr.exists_deck_isometryEquiv (e₁ := ofMetricOf x) (e₂ := y) hpy.symm
    exact ⟨deckToMetricOf T, ⟨T, hT, rfl⟩, by
      show T (ofMetricOf x) ∈ K'
      rw [hTx]; exact hy⟩
  obtain ⟨η, hη, happrox⟩ := exists_isLine_of_isRay_cocompact (X := MetricOf M') (K := K')
    hK' G hGK hγ
  -- deck isometries preserve the level slices
  have hslice : ∀ g ∈ G, ∀ s t : ℝ≥0, (f (g (γ s))).snd = (f (g (γ t))).snd := by
    rintro g ⟨T, -, rfl⟩ s t
    have h := isometryEquiv_prod_snd_eq hN (f.symm.trans ((deckToMetricOf T).trans f))
      (p := f (γ s)) (q := f (γ t)) (by
        rw [hf, hf]
        congr 1
        ext i
        simp [(γS s).2 i, (γS t).2 i, γ])
    simpa using h
  -- the image of `η` is a line of `N ×_{l²} 𝔼 d`
  have hline : IsLine (fun t ↦ f (η t)) := fun s t ↦ by rw [f.dist_eq, hη s t]
  obtain ⟨y, a, v, hv, hc⟩ := isLine_prod_eq hN hline
  have hsnd : ∀ t : ℝ, (f (η t)).snd = a + t • v := fun t ↦ by rw [hc t]; rfl
  obtain ⟨j, -, g, hgG, hd⟩ := happrox {0, 1} (1 / 4) (by norm_num) 0
  have d1 := hd 1 (by simp)
  have d0 := hd 0 (by simp)
  have e1 := dist_snd_le_withLp_two (f (η 1)) (f (g (γ (Real.toNNReal (1 + j)))))
  have e0 := dist_snd_le_withLp_two (f (η 0)) (f (g (γ (Real.toNNReal (0 + j)))))
  rw [f.dist_eq, dist_comm] at e1 e0
  have hs := hslice g hgG (Real.toNNReal (1 + j)) (Real.toNNReal (0 + j))
  have key : dist (a + (1 : ℝ) • v) (a + (0 : ℝ) • v) ≤ 1 / 2 := by
    rw [← hsnd, ← hsnd]
    have t1 := dist_triangle (f (η 1)).snd (f (g (γ (Real.toNNReal (1 + j))))).snd
      (f (η 0)).snd
    rw [hs] at t1 e1
    have c0 := dist_comm (f (g (γ (Real.toNNReal (0 + j))))).snd (f (η 0)).snd
    have c1 := dist_comm (f (η 1)).snd (f (g (γ (Real.toNNReal (0 + j))))).snd
    linarith
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel_left, dist_eq_norm, hv] at key
  norm_num at key

end RicciGeometry
