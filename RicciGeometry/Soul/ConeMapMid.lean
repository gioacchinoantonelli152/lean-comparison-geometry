module

public import RicciGeometry.Soul.ConeMapEmbed

/-!
# The cone over a submanifold, at an interior point of a ray

Lecture notes, Lemma 13.7 item 4 (p. 75): the cone `exp_q(λ exp_q⁻¹(H))`, `0 < λ < 1`, has rank `k`
along the geodesic `c((r, t))`.

* `exists_coneSubmanifold_mid` -- as `exists_coneSubmanifold`, but the embedded `(j+1)`-submanifold
  `Q ⊆ C` is the cone near a parameter `s₀ ∈ (0, 1)` of the rays (not near the endpoint `s = 1`),
  and contains `exp_z(s₀ v)`. It needs `D exp_z` injective at `v` and at `s₀ v`.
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

/-- **The cone near an interior ray parameter.** Let `C` be totally convex, `z ∈ C`, `φ : 𝔼 j → M`
`C^∞` near `w₀` with values in `C` near `w₀`, `φ w₀ = exp_z v`, `D φ(w₀)` injective,
`D exp_z(v)[v] ∉ range Dφ(w₀)`, `D exp_z` injective at `v` and at `s₀ v` (`0 < s₀ < 1`). Then there is
an embedded `(j+1)`-submanifold `Q ⊆ C` containing `exp_z(s₀ v)`. -/
theorem exists_coneSubmanifold_mid {C : Set M} (hC : IsTotallyConvex (n := n) C) {z : M} (hz : z ∈ C)
    {j : ℕ} {v : 𝔼 n} (hv : Injective (dExp z v)) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hv' : Injective (dExp z (s₀ • v : 𝔼 n))) {φ : (𝔼 j) → M} {w₀ : 𝔼 j}
    (hφ : ∀ᶠ w in 𝓝 w₀, ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ φ w)
    (hφv : φ w₀ = expMap (E := 𝔼 n) z v) (hφC : ∀ᶠ w in 𝓝 w₀, φ w ∈ C)
    (hinj : Injective (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀))
    (hR : (dExp z v v : 𝔼 n) ∉
      Set.range (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ : (𝔼 j) →L[ℝ] (𝔼 n))) :
    ∃ Q : Set M, Q ⊆ C ∧ IsEmbeddedSubmanifold (n := n) (j + 1) Q ∧
      expMap (E := 𝔼 n) z (s₀ • v : 𝔼 n) ∈ Q := by
  obtain ⟨V, hVs, hVv, hVr, -⟩ := exists_expMap_localInverse_nhds (n := n) (q := z) hv
  rw [← hφv] at hVs hVv hVr
  have hφ0 : ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ φ w₀ := hφ.self_of_nhds
  have heq : ∀ᶠ w in 𝓝 w₀, expMap (E := 𝔼 n) z (V (φ w)) = φ w :=
    hφ0.continuousAt.eventually hVr
  have hVs' : ∀ᶠ w in 𝓝 w₀, ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (fun w ↦ V (φ w)) w := by
    filter_upwards [hφ, hφ0.continuousAt.eventually hVs] with w hw1 hw2
    exact ContMDiffAt.comp w hw2 hw1
  have hf : ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (fun w ↦ V (φ w)) w₀ := hVs'.self_of_nhds
  have hΨs : ∀ᶠ w in 𝓝 w₀, ∀ s : ℝ,
      ContMDiffAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (coneMap z V φ) (s, w) := by
    filter_upwards [hVs'] with w hw s using contMDiffAt_coneMap hw s
  have hA : HasFDerivAt (fun w ↦ V (φ w)) (fderiv ℝ (fun w ↦ V (φ w)) w₀) w₀ :=
    ((contMDiffAt_iff_contDiffAt.1 hf).differentiableAt (by simp)).hasFDerivAt
  set A := fderiv ℝ (fun w ↦ V (φ w)) w₀ with hAdef
  have hgen := hasMFDerivAt_coneMap (z := z) (V := V) (φ := φ) hA s₀
  have hexp := hasMFDerivAt_expMap_fiber (E := 𝔼 n)
    (mem_expDomain_of_completeSpace (E := 𝔼 n) z (V (φ w₀)))
  have hAm : HasMFDerivAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) (fun w ↦ V (φ w)) w₀ A :=
    hasMFDerivAt_iff_hasFDerivAt.2 hA
  have hcomp := HasMFDerivAt.comp w₀ hexp hAm
  have hcomp' : HasMFDerivAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ ((dExp z (V (φ w₀))).comp A) :=
    hcomp.congr_of_eventuallyEq (heq.mono fun w hw ↦ hw.symm)
  have hL : (dExp z v).comp A = mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ := by
    rw [← hVv]; exact hcomp'.mfderiv.symm
  rw [hVv] at hgen
  -- injectivity of the differential of the cone map at `(s₀, w₀)`
  have hDinj : Injective ((dExp z (s₀ • v : 𝔼 n)).comp
      ((ContinuousLinearMap.fst ℝ ℝ (𝔼 j)).smulRight v +
        s₀ • A.comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 j)))) := by
    have hs0 : s₀ ≠ 0 := hs₀.1.ne'
    rw [injective_iff_map_eq_zero]
    rintro ⟨μ, ξ⟩ h0
    have h1 : μ • v + s₀ • A ξ = 0 := by
      have h2 : dExp z (s₀ • v : 𝔼 n) (μ • v + s₀ • A ξ) = 0 := h0
      exact hv' (h2.trans (map_zero _).symm)
    have hμ : μ = 0 := by
      by_contra hμ
      apply hR
      refine ⟨-(μ⁻¹ * s₀) • ξ, ?_⟩
      have hv2 : v = A ((-(μ⁻¹ * s₀)) • ξ) := by
        have : μ • v = -(s₀ • A ξ) := eq_neg_of_add_eq_zero_left h1
        calc v = μ⁻¹ • (μ • v) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
          _ = μ⁻¹ • (-(s₀ • A ξ)) := by rw [this]
          _ = A ((-(μ⁻¹ * s₀)) • ξ) := by
            rw [map_smul, smul_neg, smul_smul, neg_smul]
      have : (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ : (𝔼 j) →L[ℝ] (𝔼 n))
          ((-(μ⁻¹ * s₀)) • ξ) = dExp z v v := by
        rw [← hL]
        change dExp z v (A ((-(μ⁻¹ * s₀)) • ξ)) = _
        rw [← hv2]
      exact this
    subst hμ
    have h2 : s₀ • A ξ = 0 := by simpa using h1
    have h3 : A ξ = 0 := (smul_eq_zero.1 h2).resolve_left hs0
    have h4 : mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ ξ = 0 := by
      rw [← hL]
      change dExp z v (A ξ) = 0
      exact (congrArg (dExp z v) h3).trans (map_zero _)
    have h5 : ξ = 0 := hinj (h4.trans (map_zero _).symm)
    rw [h5]
    rfl
  -- the identification `𝔼 (j+1) ≃ ℝ × 𝔼 j`
  let Θ : (𝔼 (j + 1)) ≃L[ℝ] (ℝ × 𝔼 j) := ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
  set a : 𝔼 (j + 1) := Θ.symm (s₀, w₀) with ha
  have hΘa : Θ a = (s₀, w₀) := Θ.apply_symm_apply _
  set ψ : (𝔼 (j + 1)) → M := (coneMap z V φ) ∘ Θ with hψdef
  have hΘsm : ContMDiff 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, ℝ × 𝔼 j) ∞ Θ :=
    (Θ : (𝔼 (j + 1)) →L[ℝ] (ℝ × 𝔼 j)).contMDiff
  have hψs : ∀ᶠ b in 𝓝 a, ContMDiffAt 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) ∞ ψ b := by
    have hev : ∀ᶠ p in 𝓝 (s₀, w₀),
        ContMDiffAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (coneMap z V φ) p := by
      have := (continuous_snd.tendsto (s₀, w₀)).eventually hΨs
      filter_upwards [this] with p hp
      exact hp p.1
    rw [← hΘa] at hev
    filter_upwards [Θ.continuousAt.eventually hev] with b hb
    exact ContMDiffAt.comp b hb (hΘsm b)
  have hψd : HasMFDerivAt 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) ψ a
      (((dExp z (s₀ • v : 𝔼 n)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (𝔼 j)).smulRight v +
          s₀ • A.comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 j)))).comp
        (Θ : (𝔼 (j + 1)) →L[ℝ] (ℝ × 𝔼 j))) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) (coneMap z V φ) (Θ a)
        ((dExp z (s₀ • v : 𝔼 n)).comp
          ((ContinuousLinearMap.fst ℝ ℝ (𝔼 j)).smulRight v +
            s₀ • A.comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 j)))) := by
      rw [hΘa]; exact hgen
    have h2 : HasMFDerivAt 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, ℝ × 𝔼 j) Θ a
        (Θ : (𝔼 (j + 1)) →L[ℝ] (ℝ × 𝔼 j)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 Θ.hasFDerivAt
    exact h1.comp a h2
  have hψinj : Injective (mfderiv 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) ψ a) := by
    rw [hψd.mfderiv]
    exact hDinj.comp Θ.injective
  obtain ⟨W₁, hW₁o, haW₁, hW₁c, hW₁i, hW₁e⟩ :=
    exists_isOpen_isEmbedding_of_injective_mfderiv hψs hψinj
  have hbox : Θ '' W₁ ∈ 𝓝 (s₀, w₀) := by
    have := (Θ.toHomeomorph.isOpenMap W₁ hW₁o).mem_nhds ⟨a, haW₁, hΘa⟩
    exact this
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ := mem_nhds_prod_iff.1 hbox
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.1 hU₁
  have hgood : ∀ᶠ w in 𝓝 w₀, w ∈ V₁ ∧ φ w ∈ C ∧ expMap (E := 𝔼 n) z (V (φ w)) = φ w :=
    (show ∀ᶠ w in 𝓝 w₀, w ∈ V₁ from hV₁).and (hφC.and heq)
  obtain ⟨W, hWsub, hWo, hw₀W⟩ := _root_.mem_nhds_iff.1 hgood
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min ε' (min s₀ (1 - s₀)) := ⟨_, rfl⟩
  have hε1 : ε ≤ ε' := hεdef ▸ min_le_left _ _
  have hε2 : ε ≤ s₀ := hεdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ 1 - s₀ := hεdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hεpos : 0 < ε := hεdef ▸ lt_min hε' (lt_min hs₀.1 (by linarith [hs₀.2]))
  have hIoo : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), s ∈ U₁ := fun s hs ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  have hSo : IsOpen (Θ ⁻¹' (Ioo (s₀ - ε) (s₀ + ε) ×ˢ W)) :=
    (isOpen_Ioo.prod hWo).preimage Θ.continuous
  have hSW : Θ ⁻¹' (Ioo (s₀ - ε) (s₀ + ε) ×ˢ W) ⊆ W₁ := by
    intro b hb
    have h1 : Θ b ∈ U₁ ×ˢ V₁ := ⟨hIoo _ hb.1, (hWsub hb.2).1⟩
    obtain ⟨b', hb', hb'e⟩ := hUV h1
    exact (Θ.injective hb'e) ▸ hb'
  have hmemC : ∀ t ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ w ∈ W, coneMap z V φ (t, w) ∈ C := by
    intro t ht w hw
    obtain ⟨-, hwC, hwe⟩ := hWsub hw
    have h0 : 0 ≤ t := by linarith [ht.1]
    have h1 : geodesic z (V (φ w)) 1 = φ w := by
      rw [← coneMap_eq_geodesic z V φ 1 w]
      exact coneMap_one_of hwe
    rw [coneMap_eq_geodesic]
    exact hC z (V (φ w)) hz (mem_geodesicDomain_univ z _ 1) (by rw [h1]; exact hwC) t
      ⟨h0, by linarith [ht.2]⟩
  refine ⟨ψ '' (Θ ⁻¹' (Ioo (s₀ - ε) (s₀ + ε) ×ˢ W)), ?_,
    isEmbeddedSubmanifold_image_of_isOpen hW₁c hW₁i hW₁e hSo hSW, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact hmemC _ hb.1 _ hb.2
  · have hmem : Θ.symm (s₀, w₀) ∈ Θ ⁻¹' (Ioo (s₀ - ε) (s₀ + ε) ×ˢ W) := by
      show Θ (Θ.symm (s₀, w₀)) ∈ Ioo (s₀ - ε) (s₀ + ε) ×ˢ W
      rw [Θ.apply_symm_apply]
      exact ⟨⟨by linarith, by linarith⟩, hw₀W⟩
    refine ⟨Θ.symm (s₀, w₀), hmem, ?_⟩
    show coneMap z V φ (Θ (Θ.symm (s₀, w₀))) = _
    rw [Θ.apply_symm_apply]
    show expMap (E := 𝔼 n) z (s₀ • V (φ w₀) : 𝔼 n) = _
    rw [hVv]

end RicciGeometry
