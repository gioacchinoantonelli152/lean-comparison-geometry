module

public import RicciGeometry.Soul.TotallyGeodesicAux
public import RicciGeometry.Soul.LocalAgreement

/-!
# `ri C` is totally geodesic: Lemma 13.7, item 3

Lecture notes, Lemma 13.7 (3), p. 75.

* `isTotallyGeodesicSet_of_local` -- let `C` be totally convex and `N ⊆ C` an embedded
  `k`-submanifold such that `C ∩ U ⊆ N` near every point of `N`. Then `N` is totally geodesic.
* `isTotallyGeodesicSet_relInt` -- Lemma 13.7 (3), first half: `ri C` is totally geodesic.

Proof: with `χ = V ∘ φ`, `V` a local
inverse of `exp_p` at `0` and `φ` a parametrization of `N` at `p`, every `χ(w)` is tangent to `N`
(`mem_range_mfderiv_of_segment`: the segment `exp_p(λ χ(w))` lies in `C ∩ U ⊆ N`); thus `χ` maps
into the `k`-dimensional space `T_pN` with injective differential `D`, so by the inverse function
theorem for `P ∘ χ` (`P` a left inverse of `D`) its image contains `D(B)`, `B` a neighbourhood of
`0`; hence `exp_p(t v) ∈ N` for `v ∈ T_pN` and small `t`.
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

/-- **A locally `C`-saturated embedded submanifold of a totally convex set is totally geodesic.** -/
theorem isTotallyGeodesicSet_of_local {C N : Set M} {k : ℕ} (hC : IsTotallyConvex (n := n) C)
    (hNC : N ⊆ C) (hN : IsEmbeddedSubmanifold (n := n) k N)
    (hloc : ∀ p ∈ N, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ C ∩ U ⊆ N) :
    IsTotallyGeodesicSet (n := n) k N := by
  intro p hp v hv
  obtain ⟨U₁, W, φ, hl, hpU₁⟩ := hN p hp
  obtain ⟨hU₁, hW, hφ, hinj, himg, -⟩ := id hl
  obtain ⟨w₀, hw₀W, hw₀p⟩ : p ∈ φ '' W := himg ▸ ⟨hp, hpU₁⟩
  subst hw₀p
  set D : (𝔼 k) →L[ℝ] (𝔼 n) := (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w₀ : (𝔼 k) →L[ℝ] (𝔼 n)) with hD
  rw [submanifoldTangent_eq_range hl hw₀W] at hv
  obtain ⟨ξ, hξ⟩ : ∃ ξ : 𝔼 k, D ξ = v := hv
  obtain ⟨U, hU, hpU, hUN⟩ := hloc _ hp
  set p : M := φ w₀ with hp'
  have hWev : ∀ᶠ w in 𝓝 w₀, w ∈ W := hW.mem_nhds hw₀W
  have hφat : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w₀ := hφ.contMDiffAt (hW.mem_nhds hw₀W)
  -- the local inverse of `exp_p` at `0`
  have hdExp0 : dExp (E := 𝔼 n) p (0 : 𝔼 n) = ContinuousLinearMap.id ℝ (𝔼 n) :=
    mfderiv_expMap_zero p
  have hinj0 : Injective (dExp (E := 𝔼 n) p (0 : 𝔼 n)) := by
    rw [hdExp0]; exact injective_id
  obtain ⟨V, hVs, hVv, hVr, -⟩ := exists_expMap_localInverse_nhds (n := n) (q := p) hinj0
  have e0 : expMap (E := 𝔼 n) p (0 : 𝔼 n) = p := expMap_zero p
  rw [e0] at hVs hVv hVr
  have heq : ∀ᶠ w in 𝓝 w₀, expMap (E := 𝔼 n) p (V (φ w)) = φ w :=
    hφat.continuousAt.eventually hVr
  have hχs : ∀ᶠ w in 𝓝 w₀, ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ (fun w ↦ V (φ w)) w := by
    filter_upwards [hWev, hφat.continuousAt.eventually hVs] with w hw1 hw2
    exact ContMDiffAt.comp w hw2 (hφ.contMDiffAt (hW.mem_nhds hw1))
  have hχ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ (fun w ↦ V (φ w)) w₀ := hχs.self_of_nhds
  have hχc : ContDiffAt ℝ ∞ (fun w ↦ V (φ w)) w₀ := contMDiffAt_iff_contDiffAt.1 hχ
  have hA : HasFDerivAt (fun w ↦ V (φ w)) (fderiv ℝ (fun w ↦ V (φ w)) w₀) w₀ :=
    (hχc.differentiableAt (by simp)).hasFDerivAt
  set A := fderiv ℝ (fun w ↦ V (φ w)) w₀ with hAdef
  have hexp := hasMFDerivAt_expMap_fiber (E := 𝔼 n)
    (mem_expDomain_of_completeSpace (E := 𝔼 n) p (V (φ w₀)))
  have hAm : HasMFDerivAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) (fun w ↦ V (φ w)) w₀ A :=
    hasMFDerivAt_iff_hasFDerivAt.2 hA
  have hcomp := HasMFDerivAt.comp w₀ hexp hAm
  have hcomp' : HasMFDerivAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w₀ ((dExp p (V (φ w₀))).comp A) :=
    hcomp.congr_of_eventuallyEq (heq.mono fun w hw ↦ hw.symm)
  have hVp : V (φ w₀) = 0 := hVv
  have hAD : A = D := by
    have h1 := hcomp'.mfderiv
    rw [hVp, hdExp0] at h1
    exact h1.symm
  -- left inverse and the inverse function theorem for `G = P ∘ χ`
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := D) (hinj w₀ hw₀W)
  set G : (𝔼 k) → (𝔼 k) := fun w ↦ P (V (φ w)) with hG
  have hGc : ContDiffAt ℝ ∞ G w₀ := P.contDiff.contDiffAt.comp w₀ hχc
  have hGd : HasFDerivAt G (P.comp D) w₀ := by
    have := P.hasFDerivAt.comp w₀ hA
    rwa [hAD] at this
  have hPD : P.comp D = ((ContinuousLinearEquiv.refl ℝ (𝔼 k) : (𝔼 k) ≃L[ℝ] (𝔼 k)) :
      (𝔼 k) →L[ℝ] (𝔼 k)) := ContinuousLinearMap.ext hP
  rw [hPD] at hGd
  let R := hGc.toOpenPartialHomeomorph G hGd (by simp)
  have hw₀R : w₀ ∈ R.source := hGc.mem_toOpenPartialHomeomorph_source hGd (by simp)
  have hRG : ∀ w, R w = G w := fun _ ↦ rfl
  have hG0 : R w₀ = 0 := by rw [hRG]; simp only [hG, hVp, map_zero]
  -- the radius
  have hpUU : p ∈ U ∩ U₁ := ⟨hpU, hpU₁⟩
  have hnb : ∀ᶠ u in 𝓝 (0 : 𝔼 n), expMap (E := 𝔼 n) p u ∈ U ∩ U₁ := by
    refine (continuous_expMap_fiber (E := 𝔼 n) p).continuousAt.eventually_mem ?_
    rw [e0]; exact (hU.inter hU₁).mem_nhds hpUU
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hnb
  have hχ0 : V (φ w₀) = 0 := hVp
  have hgood : ∀ᶠ w in 𝓝 w₀, w ∈ W ∧ expMap (E := 𝔼 n) p (V (φ w)) = φ w ∧
      V (φ w) ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, 𝔼 n) p) ρ := by
    have h3 : ∀ᶠ w in 𝓝 w₀, V (φ w) ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, 𝔼 n) p) ρ :=
      hχ.continuousAt.eventually_mem (by rw [hχ0]; exact Metric.ball_mem_nhds (0 : TangentSpace 𝓘(ℝ, 𝔼 n) p) hρ)
    exact hWev.and (heq.and h3)
  -- every `χ(w)` near `w₀` is tangent to `N`
  have htan : ∀ w, (w ∈ W ∧ expMap (E := 𝔼 n) p (V (φ w)) = φ w ∧
      V (φ w) ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, 𝔼 n) p) ρ) → V (φ w) ∈ Set.range D := by
    rintro w ⟨hwW, hwe, hwb⟩
    refine mem_range_mfderiv_of_segment hC hNC hl hw₀W hUN (u := V (φ w)) ?_ ?_
    · intro t ht
      have h1 := (mem_ball_zero_iff (E := TangentSpace 𝓘(ℝ, 𝔼 n) p)).1 hwb
      have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (t • V (φ w) : 𝔼 n) =
          |t| * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (V (φ w)) := tnorm_smul p t _
      have hlt : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (t • V (φ w) : 𝔼 n) < ρ := by
        rw [h2, abs_of_nonneg ht.1]
        nlinarith [@norm_nonneg (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (V (φ w)), ht.2]
      exact hball ((mem_ball_zero_iff (E := TangentSpace 𝓘(ℝ, 𝔼 n) p)).2 hlt)
    · rw [hwe]
      have : φ w ∈ N ∩ U₁ := himg ▸ mem_image_of_mem φ hwW
      exact this.1
  -- the image of `G` contains a neighbourhood of `0`
  have hmem : {w | w ∈ W ∧ expMap (E := 𝔼 n) p (V (φ w)) = φ w ∧
      V (φ w) ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, 𝔼 n) p) ρ} ∩ R.source ∈ 𝓝 w₀ :=
    Filter.inter_mem hgood (R.open_source.mem_nhds hw₀R)
  have hB : R '' ({w | w ∈ W ∧ expMap (E := 𝔼 n) p (V (φ w)) = φ w ∧
      V (φ w) ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, 𝔼 n) p) ρ} ∩ R.source) ∈ 𝓝 (0 : 𝔼 k) := by
    have := Filter.image_mem_map (m := ⇑R) hmem
    rwa [R.map_nhds_eq hw₀R, hG0] at this
  have hkey : ∀ᶠ a in 𝓝 (0 : 𝔼 k), expMap (E := 𝔼 n) p (D a) ∈ N := by
    filter_upwards [hB] with a ha
    obtain ⟨w, ⟨hwgood, -⟩, hwa⟩ := ha
    obtain ⟨b, hb⟩ := htan w hwgood
    have hab : a = b := by
      rw [← hwa, hRG]
      show P (V (φ w)) = b
      rw [← hb]; exact hP b
    have hχw : V (φ w) = D a := by rw [hab]; exact hb.symm
    rw [← hχw, hwgood.2.1]
    have : φ w ∈ N ∩ U₁ := himg ▸ mem_image_of_mem φ hwgood.1
    exact this.1
  -- conclude
  have hcs : Continuous (fun t : ℝ ↦ t • ξ) := continuous_id.smul continuous_const
  have htend : Tendsto (fun t : ℝ ↦ t • ξ) (𝓝 0) (𝓝 (0 : 𝔼 k)) := by
    have := hcs.tendsto 0
    simpa using this
  filter_upwards [htend.eventually hkey] with t ht
  have hgeo : expMap (E := 𝔼 n) p (D (t • ξ)) = geodesic p (D ξ) t := by
    rw [map_smul]; exact expMap_smul_eq p (D ξ) t
  rw [← hξ]
  show geodesic p (D ξ) t ∈ N
  rw [← hgeo]
  exact ht

section Items

variable [ConnectedSpace M] {C : Set M}

/-- **Lemma 13.7 (3), first half.** `ri C` is totally geodesic. -/
theorem isTotallyGeodesicSet_relInt (hne : C.Nonempty) (htc : IsTotallyConvex (n := n) C)
    (hcpt : IsCompact C) :
    IsTotallyGeodesicSet (n := n) (setDim (n := n) C) (relInt (n := n) C) := by
  refine isTotallyGeodesicSet_of_local htc (relInt_subset C)
    (isEmbeddedSubmanifold_relInt hne htc hcpt) fun p hp ↦ ?_
  obtain ⟨U, hU, hpU, heq⟩ := exists_relInt_inter_eq hne htc hcpt p hp
  refine ⟨U, hU, hpU, fun z hz ↦ ?_⟩
  rw [← heq] at hz
  exact hz.1

end Items

end RicciGeometry
