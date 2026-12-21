module

public import RicciGeometry.Soul.RelTangentLocal
public import RicciGeometry.Soul.TotallyGeodesic
public import RicciGeometry.Liouville.GeodesicFlow

/-!
# Rays in `ri C`: continuation past an endpoint (auxiliary lemmas)

Lecture notes, Lemma 13.7, p. 77 ("`exp_p⁻¹(N)` is open in `T_pC`").

* `mem_submanifoldTangent_of_ray` -- if `z ∈ N` and `exp_z(s u) ∈ N` for `0 ≤ s < η`, then
  `u ∈ T_zN`;
* `expMap_smul_mem_relInt_of_mem` -- if `p ∈ C` and `exp_p v ∈ ri C`, then `exp_p(t v) ∈ ri C` for
  `0 < t ≤ 1` (item 4 / the dichotomy);
* `exists_ray_mem_relInt_continue` -- if `exp_p(t w) ∈ ri C` for `t ∈ (τ - η, τ]`, then also for
  `t ∈ (τ, τ + ε)` (reversal at `exp_p(τ w)`, tangency, and item 3).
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **A ray that starts in an embedded submanifold and stays in it for a short time is tangent
to it.** -/
theorem mem_submanifoldTangent_of_ray {k : ℕ} {N : Set M}
    (hN : IsEmbeddedSubmanifold (n := n) k N) {z : M} (hz : z ∈ N) {u : 𝔼 n} {η : ℝ}
    (hη : 0 < η) (h : ∀ s ∈ Ico (0 : ℝ) η, expMap (E := 𝔼 n) z (s • u : 𝔼 n) ∈ N) :
    u ∈ submanifoldTangent (n := n) k N z := by
  obtain ⟨U₁, W, φ, hl, hzU₁⟩ := hN z hz
  have hmem : z ∈ φ '' W := by
    have := hl.2.2.2.2.1
    exact this ▸ ⟨hz, hzU₁⟩
  obtain ⟨w₀, hw₀, rfl⟩ := hmem
  have hccont : Continuous fun t : ℝ ↦ expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n) :=
    (continuous_expMap_fiber (E := 𝔼 n) (φ w₀)).comp (continuous_id.smul continuous_const)
  have hU₁ev : ∀ᶠ t in 𝓝 (0 : ℝ), expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n) ∈ U₁ :=
    hccont.continuousAt.eventually_mem (by
      show U₁ ∈ 𝓝 (expMap (E := 𝔼 n) (φ w₀) ((0 : ℝ) • u : 𝔼 n))
      have h0 : expMap (E := 𝔼 n) (φ w₀) ((0 : ℝ) • u : 𝔼 n) = φ w₀ := by
        simp only [zero_smul]; exact expMap_zero _
      rw [h0]
      exact hl.1.mem_nhds hzU₁)
  have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∃ w ∈ W, φ w = expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n) := by
    filter_upwards [Ico_mem_nhdsGE hη, hU₁ev.filter_mono nhdsWithin_le_nhds]
      with t ht htU
    have : expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n) ∈ φ '' W := by
      rw [hl.2.2.2.2.1]; exact ⟨h t ht, htU⟩
    obtain ⟨w, hwW, hw⟩ := this
    exact ⟨w, hwW, hw⟩
  rw [submanifoldTangent_eq_range hl hw₀]
  exact mem_range_mfderiv_of_eventually_mem hl hw₀ hev

section Convex

variable [ConnectedSpace M] {C : Set M}

/-- **Rays from `p ∈ C` towards a point of `ri C` stay in `ri C`.** -/
theorem expMap_smul_mem_relInt_of_mem (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} (hp : p ∈ C) {v : 𝔼 n}
    (hv : expMap (E := 𝔼 n) p v ∈ relInt (n := n) C) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    expMap (E := 𝔼 n) p (t • v : 𝔼 n) ∈ relInt (n := n) C := by
  have h1 : geodesic p (v : TangentSpace 𝓘(ℝ, 𝔼 n) p) 1 ∈ relInt (n := n) C := by
    have := expMap_smul_eq (E := 𝔼 n) p v 1
    rw [one_smul] at this
    rw [← this]; exact hv
  rw [expMap_smul_eq]
  rcases geodesic_relInt_dichotomy hne htc hcpt (v := (v : TangentSpace 𝓘(ℝ, 𝔼 n) p)) hp
      (relInt_subset C h1) with hd | hd
  · rcases ht.2.eq_or_lt with h | h
    · rw [h]; exact h1
    · exact hd t ⟨ht.1, h⟩
  · exact absurd h1 (hd 1 ⟨zero_le_one, le_rfl⟩).2

/-- **Continuation of a ray in `ri C` past its last time.** If `exp_p(t w) ∈ ri C` for
`t ∈ (τ - η, τ]`, then `exp_p(t w) ∈ ri C` also for `t ∈ (τ, τ + ε)`, some `ε > 0`. -/
theorem exists_ray_mem_relInt_continue (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) {p : M} {w : 𝔼 n} {τ η : ℝ} (hη : 0 < η)
    (h : ∀ t ∈ Ioc (τ - η) τ, expMap (E := 𝔼 n) p (t • w : 𝔼 n) ∈ relInt (n := n) C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo τ (τ + ε), expMap (E := 𝔼 n) p (t • w : 𝔼 n) ∈ relInt (n := n) C := by
  set N := relInt (n := n) C with hNdef
  have hτ : τ ∈ Ioc (τ - η) τ := ⟨by linarith, le_rfl⟩
  have hzN : geodesic p (w : TangentSpace 𝓘(ℝ, 𝔼 n) p) τ ∈ N := by
    rw [← expMap_smul_eq]; exact h τ hτ
  set ξ0 : TangentBundle 𝓘(ℝ, 𝔼 n) M := ⟨p, w⟩ with hξ0
  set fl := geodesicFlow ξ0 τ with hfl
  have hflp : fl.1 = geodesic p (w : TangentSpace 𝓘(ℝ, 𝔼 n) p) τ := rfl
  -- the reversed ray
  have hrev : ∀ s : ℝ, expMap (E := 𝔼 n) fl.1 (s • (-(fl.2 : 𝔼 n)) : 𝔼 n) =
      expMap (E := 𝔼 n) p ((τ - s) • w : 𝔼 n) := by
    intro s
    exact (expMap_smul_eq (E := 𝔼 n) fl.1 (-(fl.2 : 𝔼 n)) s).trans
      ((geodesic_reverse (E := 𝔼 n) ξ0 τ s).trans
        (expMap_smul_eq (E := 𝔼 n) p w (τ - s)).symm)
  have hu : (-(fl.2 : 𝔼 n)) ∈ submanifoldTangent (n := n) (setDim (n := n) C) N fl.1 := by
    refine mem_submanifoldTangent_of_ray (isEmbeddedSubmanifold_relInt hne htc hcpt)
      (by rw [hflp]; exact hzN) hη fun s hs ↦ ?_
    refine (hrev s).symm ▸ ?_
    exact h _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨E, hE, -⟩ := exists_submodule_submanifoldTangent
    (isEmbeddedSubmanifold_relInt hne htc hcpt) (show fl.1 ∈ N by rw [hflp]; exact hzN)
  have huE : (-(fl.2 : 𝔼 n)) ∈ E := by
    have : (-(fl.2 : 𝔼 n)) ∈ (E : Set (𝔼 n)) := by rw [hE]; exact hu
    exact this
  have hwT : (fl.2 : 𝔼 n) ∈ submanifoldTangent (n := n) (setDim (n := n) C) N fl.1 := by
    rw [← hE]
    have hwE : (fl.2 : 𝔼 n) ∈ E := (Submodule.neg_mem_iff E).1 huE
    exact hwE
  have hgeo := isTotallyGeodesicSet_relInt hne htc hcpt fl.1 (by rw [hflp]; exact hzN) _ hwT
  obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff.1 hgeo
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have h2 : geodesic fl.1 (fl.2 : TangentSpace 𝓘(ℝ, 𝔼 n) fl.1) (t - τ) ∈ N :=
    hεN (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [ht.1])]; linarith [ht.2])
  have h3 : geodesic fl.1 (fl.2 : TangentSpace 𝓘(ℝ, 𝔼 n) fl.1) (t - τ) =
      geodesic p (w : TangentSpace 𝓘(ℝ, 𝔼 n) p) t := by
    have h3' := congrArg (fun q : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ q.1)
      (geodesicFlow_add (n := n) ξ0 τ (t - τ))
    simp only [add_sub_cancel] at h3'
    exact h3'
  rw [expMap_smul_eq, ← h3]
  exact h2

end Convex

end RicciGeometry
