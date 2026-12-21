module

public import RicciGeometry.Soul.DistBdConcaveCore
public import RicciGeometry.Soul.DimensionReductionAux
public import RicciGeometry.Soul.ExpPreimageOpen
public import RicciGeometry.Soul.InwardVector
public import RicciGeometry.Soul.PropagationAux
public import RicciGeometry.Analysis.ConcaveSupport

/-!
# Globalization of the concavity of `d(·, bd C)` (Lemma 13.7, Rem 13.3)

* `GeodesicsLocallyMinimizing` -- internal hypothesis: along every geodesic, short sub-segments
  around a given parameter are minimizing (uniformly in the window);
* `distBdConcaveFacts_of_locallyMinimizing` -- `DistBdConcaveFacts C` for every nonempty compact
  totally convex `C` with `bd C ≠ ∅` under `K ≥ 0`, given that hypothesis.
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

/-- Internal hypothesis: for every geodesic `γ = geodesic x v` and every parameter `t₀` there is a
window `(t₀ - ε, t₀ + ε)` on which all sub-segments of `γ` are minimizing. -/
def GeodesicsLocallyMinimizing (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) (t₀ : ℝ), ∃ ε : ℝ, 0 < ε ∧
    ∀ a b : ℝ, t₀ - ε < a → a ≤ b → b < t₀ + ε →
      edist (geodesic x v a) (geodesic x v b) =
        ENNReal.ofReal ((b - a) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v)

section Complete

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] {C : Set M}

/-- Re-based sub-segment of a geodesic: `γ_{γ(a), (b-a) γ'(a)} (σ) = γ(a + (b-a) σ)`. -/
theorem exists_rebase_geodesic (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) (a b : ℝ) :
    ∃ w : TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x v a),
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x v a)) _ w =
        |b - a| * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v ∧
      ∀ σ : ℝ, geodesic (geodesic x v a) w σ = geodesic x v (a + (b - a) * σ) := by
  set w₀ : 𝔼 n := (geodesicFlow (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) a).2 with hw₀
  have hn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x v a)) _ w₀ =
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v := tnorm_geodesicFlow (E := 𝔼 n) x v a
  refine ⟨(b - a) • w₀, ?_, fun σ ↦ ?_⟩
  · rw [tnorm_smul (E := 𝔼 n) (geodesic x v a) (b - a) w₀, hn]
  · exact (geodesic_smul (E := 𝔼 n) (p := geodesic x v a) (v := w₀) (c := b - a) (t := σ)
      (mem_geodesicDomain_univ _ _ _)).trans
      (geodesic_geodesicFlow (q := (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M))
        (mem_geodesicDomain_univ (E := 𝔼 n) x v a) (mem_geodesicDomain_univ (E := 𝔼 n) x v _))

/-- Midpoint-type inequality on a short sub-segment `[a, b]` of a geodesic whose open interior and
endpoints lie in `ri C`. -/
theorem distRelBd_chord_le (hK : NonnegSectionalCurvature n M) (hne : C.Nonempty)
    (htc : IsTotallyConvex (n := n) C) (hcpt : IsCompact C)
    (hbd : (relBd (n := n) C).Nonempty) {x : M} {v : TangentSpace 𝓘(ℝ, 𝔼 n) x} {a b : ℝ}
    (hab : a ≤ b) (ha : geodesic x v a ∈ relInt (n := n) C)
    (hb : geodesic x v b ∈ relInt (n := n) C)
    (hmin : edist (geodesic x v a) (geodesic x v b) =
      ENNReal.ofReal ((b - a) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) * distRelBd (n := n) C (geodesic x v a) + s * distRelBd (n := n) C (geodesic x v b) ≤
      distRelBd (n := n) C (geodesic x v (a + s * (b - a))) := by
  obtain ⟨w, hwn, hw⟩ := exists_rebase_geodesic x v a b
  have h1 : geodesic (geodesic x v a) w 1 = geodesic x v b := by
    rw [hw]; congr 1; ring
  have hsg : geodesic (geodesic x v a) w s = geodesic x v (a + s * (b - a)) := by
    rw [hw]; congr 1; ring
  have hcore := distBd_concave_core hK hcpt (isClosed_relBd hne htc hcpt) hbd
    (relTangent (n := n) C)
    (fun p hp ↦ isOpen_expMap_preimage_relInt hne htc hcpt (relBd_subset C hp))
    (fun p _ w' t hw' ht h ↦ Submodule.subset_span ⟨hw', t, ht, h⟩)
    (fun p hp ↦ exists_inward_vector hne htc hcpt hp) w ha (h1 ▸ hb)
    (by rw [h1, hmin, hwn, abs_of_nonneg (sub_nonneg.2 hab)]) hs
  rw [h1, hsg] at hcore
  exact hcore

/-- **Global concavity of `ρ_C = d(·, bd C)` on `C`** (Lemma 13.7, last item),
conditional on the local minimality of geodesics. -/
theorem distBdConcaveFacts_of_locallyMinimizing (hloc : GeodesicsLocallyMinimizing n M)
    (hK : NonnegSectionalCurvature n M) (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) (hbd : (relBd (n := n) C).Nonempty) : DistBdConcaveFacts (n := n) C := by
  intro x v hx h1
  rcases geodesic_relInt_dichotomy hne htc hcpt hx h1 with hA | hB
  · have hcont : Continuous fun s : ℝ ↦ distRelBd (n := n) C (geodesic x v s) :=
      (continuous_distRelBd hbd).comp (continuous_geodesic_curve (n := n) x v)
    refine concaveOn_of_locally_concaveOn (convex_Icc (0 : ℝ) 1).ordConnected
      hcont.continuousOn fun t₀ ht₀ ↦ ?_
    rw [interior_Icc] at ht₀
    obtain ⟨ε₀, hε₀, hwin⟩ := hloc x v t₀
    set ε := min ε₀ (min t₀ (1 - t₀)) with hε
    have hεpos : 0 < ε := lt_min hε₀ (lt_min ht₀.1 (by linarith [ht₀.2]))
    have hε1 : ε ≤ ε₀ := min_le_left _ _
    have hε2 : ε ≤ t₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hε3 : ε ≤ 1 - t₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hsub : Ioo (t₀ - ε) (t₀ + ε) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨ε, hεpos, hsub.trans Ioo_subset_Icc_self, ?_⟩
    -- the chord inequality for ordered pairs
    have key : ∀ a ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ b ∈ Ioo (t₀ - ε) (t₀ + ε), a ≤ b →
        ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) * distRelBd (n := n) C (geodesic x v a) +
          s * distRelBd (n := n) C (geodesic x v b) ≤
        distRelBd (n := n) C (geodesic x v (a + s * (b - a))) := fun a ha b hb hab s hs ↦
      distRelBd_chord_le hK hne htc hcpt hbd hab (hA a (hsub ha)) (hA b (hsub hb))
        (hwin a b (by linarith [ha.1, hε1]) hab (by linarith [hb.2, hε1])) hs
    refine ⟨convex_Ioo _ _, fun a ha b hb α β hα hβ hαβ ↦ ?_⟩
    simp only [smul_eq_mul]
    rcases le_total a b with hab | hba
    · have := key a ha b hb hab β ⟨hβ, by linarith⟩
      have hα' : α = 1 - β := by linarith
      subst hα'
      have e : (1 - β) * a + β * b = a + β * (b - a) := by ring
      rw [e]; exact this
    · have := key b hb a ha hba α ⟨hα, by linarith⟩
      have hβ' : β = 1 - α := by linarith
      subst hβ'
      have e : α * a + (1 - α) * b = b + α * (a - b) := by ring
      rw [e]; linarith
  · have h0 : ∀ s ∈ Icc (0 : ℝ) 1, distRelBd (n := n) C (geodesic x v s) = 0 := fun s hs ↦
      distRelBd_eq_zero_of_mem_relBd (hB s hs)
    have : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (0 : ℝ)) :=
      concaveOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1)
    exact this.congr fun s hs ↦ (h0 s hs).symm

end Complete

end RicciGeometry
