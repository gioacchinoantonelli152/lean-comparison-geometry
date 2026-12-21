module

public import RicciGeometry.Soul.ConeMapEmbed
public import RicciGeometry.Soul.ClosestPoint
public import RicciGeometry.Soul.SubmanifoldOpen
public import IntermediateCurvature.Analysis.LaplacianComparison
public import IntermediateCurvature.Geometry.ConjugateSymm

/-!
# No point of `C` near a closest point off a top-dimensional submanifold

Lecture notes, Lemma 13.7, pp. 74-75 (item 2: `C ∩ U = Q ∩ U`).

* `false_of_closest_point` -- let `C` be totally convex, `Q ⊆ C` an embedded `k`-submanifold with
  `k = dim C`, `φ` a local parametrization of `Q`, `y ∈ C \ Q`, and `w₁` a local minimum of
  `w ↦ d(y, φ w)`. Then `False` (`n ≥ 1`, `M` connected).

Proof: a minimizing geodesic from `x₁ = φ w₁` to `y` (Hopf-Rinow); its midpoint `q ∈ C` is the apex
of a cone: `x₁` is still a closest point of `Q` to `q`, and `D exp_q` is injective at the reversed
vector (endpoint non-conjugacy along a reversed minimizing segment), so the cone engine produces a
`(k+1)`-submanifold in `C`, contradicting `k = dim C`.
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

/-- **A closest point of a top-dimensional submanifold to a point of `C` outside it is impossible.**
Let `C` be totally convex, `Q ⊆ C` an embedded `k`-submanifold with local parametrization `φ` on
`W`, `k = dim C`, `y ∈ C \ Q`, `w₁ ∈ W`, and `w₁` a local minimum of `w ↦ d(y, φ w)`. Then
`False` (for `n ≥ 1`). -/
theorem false_of_closest_point {C Q U : Set M} {k : ℕ} {W : Set (𝔼 k)} {φ : (𝔼 k) → M}
    (hn : 0 < n) (hC : IsTotallyConvex (n := n) C) (hQC : Q ⊆ C)
    (hl : IsLocalParam (n := n) k Q U W φ) (hk : setDim (n := n) C = k)
    {y : M} (hy : y ∈ C) (hyQ : y ∉ Q) {w₁ : 𝔼 k} (hw₁ : w₁ ∈ W)
    (hmin : ∀ᶠ w in 𝓝 w₁, edist y (φ w₁) ≤ edist y (φ w)) : False := by
  obtain ⟨hU, hW, hφ, hinj, himg, -⟩ := hl
  set x₁ : M := φ w₁ with hx₁
  have hx₁Q : x₁ ∈ Q := (himg ▸ (mem_image_of_mem φ hw₁) : x₁ ∈ Q ∩ U).1
  have hx₁C : x₁ ∈ C := hQC hx₁Q
  have hne : x₁ ≠ y := fun h ↦ hyQ (h ▸ hx₁Q)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℝ (𝔼 n) = m + 1 :=
    ⟨n - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
  -- a minimizing vector from `x₁` to `y`
  obtain ⟨v, hvseg, hexp⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) x₁ y
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hne ((expMap_zero (E := 𝔼 n) x₁).symm.trans hexp)
  set s : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₁) _ v with hs
  have hspos : 0 < s := lt_of_le_of_ne (tnorm_nonneg x₁ v)
    (Ne.symm ((tnorm_eq_zero x₁).not.mpr hv0))
  set ν : 𝔼 n := s⁻¹ • v with hνdef
  have hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x₁) _ ν = 1 := by
    rw [hνdef, tnorm_smul, abs_of_pos (inv_pos.mpr hspos), ← hs, inv_mul_cancel₀ hspos.ne']
  have hsν : (s • ν : 𝔼 n) = v := by
    rw [hνdef, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  have hsegν : (s • ν : 𝔼 n) ∈ segDom (𝔼 n) x₁ := hsν ▸ hvseg
  have ht₀ : s / 2 ∈ Ioo 0 s := ⟨by linarith, by linarith⟩
  obtain ⟨hθ, hxq, hsegq, hqy⟩ := reverse_facts (E := 𝔼 n) hν hsegν ht₀
  have hinjq := injective_dExp_reverse (E := 𝔼 n) hm hν hsegν ht₀
  set q : M := (geodesicFlow (⟨x₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) (s / 2)).1 with hq
  set θ : 𝔼 n := -(geodesicFlow (⟨x₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) (s / 2)).2 with hθdef
  have hqexp : q = expMap (E := 𝔼 n) x₁ ((s / 2) • ν : 𝔼 n) := (expMap_smul_eq x₁ ν (s / 2)).symm
  -- `q ∈ C` (total convexity along the segment from `x₁` to `y`)
  have hqC : q ∈ C := by
    have h1 : geodesic x₁ v 1 = y := by
      rw [← expMap_smul_eq, one_smul]; exact hexp
    have hc := hC x₁ v hx₁C (mem_geodesicDomain_univ x₁ v 1) (by rw [h1]; exact hy)
      (s / 2 / s) ⟨by positivity, by rw [div_le_one hspos]; linarith⟩
    rw [hqexp, show ((s / 2) • ν : 𝔼 n) = ((s / 2 / s) • v : 𝔼 n) by
      rw [hνdef, smul_smul, ← div_eq_mul_inv], expMap_smul_eq]
    exact hc
  -- distances
  have hdyx : edist y x₁ = ENNReal.ofReal s := by
    rw [edist_comm]
    have h : edist x₁ (expMap (E := 𝔼 n) x₁ v) = ENNReal.ofReal s := hvseg
    rwa [hexp] at h
  have hyexp : y = expMap (E := 𝔼 n) x₁ (s • ν : 𝔼 n) := by rw [hsν]; exact hexp.symm
  have hdqy : edist y q = ENNReal.ofReal (s - s / 2) := by
    rw [edist_comm, hyexp]; exact hqy
  have hdqx : edist q x₁ = ENNReal.ofReal (s / 2) := by
    have h : edist q (expMap (E := 𝔼 n) q ((s / 2) • θ : 𝔼 n)) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ ((s / 2) • θ : 𝔼 n)) := hsegq
    have hxq' : expMap (E := 𝔼 n) q ((s / 2) • θ : 𝔼 n) = x₁ := hxq
    rwa [hxq', tnorm_unit_smul q hθ ht₀.1.le] at h
  have hφv : φ w₁ = expMap (E := 𝔼 n) q ((s / 2) • θ : 𝔼 n) := hxq.symm
  have hnorm : edist q (φ w₁) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ ((s / 2) • θ : 𝔼 n)) := by
    rw [tnorm_unit_smul q hθ ht₀.1.le]; exact hdqx
  have hminq : ∀ᶠ w in 𝓝 w₁, edist q (φ w₁) ≤ edist q (φ w) := by
    filter_upwards [hmin] with w hw
    have h1 : ENNReal.ofReal s ≤ edist y (φ w) := by rw [← hdyx]; exact hw
    have h2 : edist y (φ w) ≤ edist y q + edist q (φ w) := edist_triangle _ _ _
    have h3 : ENNReal.ofReal (s - s / 2) + ENNReal.ofReal (s / 2) ≤
        ENNReal.ofReal (s - s / 2) + edist q (φ w) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith), show s - s / 2 + s / 2 = s by ring]
      rw [hdqy] at h2
      exact h1.trans h2
    have h4 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h3
    show edist q x₁ ≤ _
    rw [hdqx]; exact h4
  have hφat : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w₁ := hφ.contMDiffAt (hW.mem_nhds hw₁)
  have hs2 : (s / 2) • θ ≠ (0 : 𝔼 n) := by
    intro h0
    have := tnorm_unit_smul q hθ ht₀.1.le
    rw [h0] at this
    have h00 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (0 : 𝔼 n) = 0 := (tnorm_eq_zero q).2 rfl
    linarith [ht₀.1]
  have hR := dExp_radial_not_mem_range_of_closest hinjq hs2 hφat hφv hnorm hminq
  have hWev : ∀ᶠ w in 𝓝 w₁, w ∈ W := hW.mem_nhds hw₁
  obtain ⟨Q', V, ε, W', hQ'C, hQ', hε, hW', hw₁W', -, -, hray⟩ :=
    exists_coneSubmanifold hC hqC hinjq
      (φ := φ) (w₀ := w₁) (hWev.mono fun w hw ↦ hφ.contMDiffAt (hW.mem_nhds hw))
      hφv (hWev.mono fun w hw ↦ hQC (himg ▸ mem_image_of_mem φ hw : φ w ∈ Q ∩ U).1)
      (hinj w₁ hw₁) hR
  have hQ'ne : Q'.Nonempty :=
    ⟨_, hray w₁ hw₁W' (1 - ε / 2) ⟨by linarith, by linarith⟩⟩
  have hle := le_setDim hQ'C hQ'ne hQ'
  omega

end RicciGeometry
