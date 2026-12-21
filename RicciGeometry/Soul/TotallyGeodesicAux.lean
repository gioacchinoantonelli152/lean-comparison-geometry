module

public import RicciGeometry.Soul.TotallyGeodesicDef
public import RicciGeometry.Soul.ConeMapEmbedAux
public import IntermediateCurvature.Geometry.NormalNbhd
public import IntermediateCurvature.Geometry.ConjugateSymm
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# A segment from `p` inside a local piece of `N` starts tangent to `N`

Lecture notes, Lemma 13.7 (3), p. 75.

* `mem_range_mfderiv_of_segment` -- let `φ` be a local parametrization of `N` with `φ w₀ = p`, `C`
  totally convex, `N ⊆ C`, `C ∩ U ⊆ N`. If `u ∈ T_pM` is such that the whole segment `exp_p(λ u)`,
  `λ ∈ [0,1]`, lies in `U ∩ U₁` (`U₁` the chart of the parametrization) and `exp_p u ∈ N`, then
  `u ∈ range Dφ(w₀) = T_pN`.

Proof: the segment lies in `C ∩ U ⊆ N`, hence in `φ(W)`; in the chart at `p` the left inverse
`P ∘ chart ∘ φ` of `φ` is a local diffeomorphism with derivative `id` (embedding property), so the
segment is `Φ(R⁻¹(P γ(λ)))` for small `λ ≥ 0`, with derivative `D(P u)` at `0`; it is also `γ` with
derivative `u`.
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

/-- **The initial velocity of a segment of `C` from `p ∈ N` toward `N` is tangent to `N`.** -/
theorem mem_range_mfderiv_of_segment {C N U₁ U : Set M} {k : ℕ} {W : Set (𝔼 k)}
    {φ : (𝔼 k) → M} (hC : IsTotallyConvex (n := n) C) (hNC : N ⊆ C)
    (hl : IsLocalParam (n := n) k N U₁ W φ) {w₀ : 𝔼 k} (hw₀ : w₀ ∈ W)
    (hUN : C ∩ U ⊆ N) {u : 𝔼 n}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, expMap (E := 𝔼 n) (φ w₀) (t • u : 𝔼 n) ∈ U ∩ U₁)
    (huN : expMap (E := 𝔼 n) (φ w₀) u ∈ N) :
    u ∈ Set.range (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w₀ : (𝔼 k) →L[ℝ] (𝔼 n)) := by
  obtain ⟨-, hW, hφ, hinj, himg, -⟩ := id hl
  set p : M := φ w₀ with hp
  have hφat : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w₀ := hφ.contMDiffAt (hW.mem_nhds hw₀)
  obtain ⟨hΦc, hΦd⟩ := hasFDerivAt_extChartAt_comp (n := n) hφat
  set e : M → 𝔼 n := ⇑(extChartAt 𝓘(ℝ, 𝔼 n) p) with he
  set D : (𝔼 k) →L[ℝ] (𝔼 n) := (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w₀ : (𝔼 k) →L[ℝ] (𝔼 n)) with hD
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := D) (hinj w₀ hw₀)
  set h : (𝔼 k) → (𝔼 k) := fun w ↦ P (e (φ w)) with hh
  have hhc : ContDiffAt ℝ ∞ h w₀ := P.contDiff.contDiffAt.comp w₀ hΦc
  have hhd : HasFDerivAt h (P.comp D) w₀ := P.hasFDerivAt.comp w₀ hΦd
  have hPD : P.comp D = ((ContinuousLinearEquiv.refl ℝ (𝔼 k) : (𝔼 k) ≃L[ℝ] (𝔼 k)) :
      (𝔼 k) →L[ℝ] (𝔼 k)) := ContinuousLinearMap.ext hP
  rw [hPD] at hhd
  let R := hhc.toOpenPartialHomeomorph h hhd (by simp)
  have hw₀R : w₀ ∈ R.source := hhc.mem_toOpenPartialHomeomorph_source hhd (by simp)
  have hRh : ∀ w, R w = h w := fun _ ↦ rfl
  -- the open set of `M` cutting out `R.source`
  obtain ⟨O, hO, hOW⟩ := exists_isOpen_of_isLocalParam hl R.open_source
  have hpO : p ∈ O := (hOW w₀ hw₀).2 hw₀R
  -- the segment
  set c : ℝ → M := fun t ↦ expMap (E := 𝔼 n) p (t • u : 𝔼 n) with hc
  have hc0 : c 0 = p := by simp only [hc, zero_smul]; exact expMap_zero p
  have hccont : Continuous c :=
    (continuous_expMap_fiber (E := 𝔼 n) p).comp (continuous_id.smul continuous_const)
  have hcO : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ O := hccont.continuousAt.eventually_mem (by
    rw [hc0]; exact hO.mem_nhds hpO)
  have hIcc : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t ∈ Icc (0 : ℝ) 1 := by
    have : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE (by norm_num)
    exact this
  have hpN : p ∈ N ∩ U₁ := himg ▸ mem_image_of_mem φ hw₀
  have hpC : p ∈ C := hNC hpN.1
  -- the segment is in `C`
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ C := by
    intro t ht
    have h1 : geodesic p u 1 ∈ C := by
      rw [← expMap_smul_eq, one_smul]; exact hNC huN
    have := hC p u hpC (mem_geodesicDomain_univ p u 1) h1 t ht
    rwa [← expMap_smul_eq] at this
  have hsegφ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w ∈ W, φ w = c t := by
    intro t ht
    have h1 : c t ∈ N ∩ U₁ := ⟨hUN ⟨hseg t ht, (hu t ht).1⟩, (hu t ht).2⟩
    rw [← himg] at h1
    obtain ⟨w, hwW, hw⟩ := h1
    exact ⟨w, hwW, hw⟩
  have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∃ w ∈ R.source, φ w = c t := by
    filter_upwards [hIcc, hcO.filter_mono nhdsWithin_le_nhds] with t ht htO
    obtain ⟨w, hwW, hw⟩ := hsegφ t ht
    exact ⟨w, (hOW w hwW).1 (hw ▸ htO), hw⟩
  -- the curves `γ` and `Γ`
  set γ : ℝ → 𝔼 n := fun t ↦ e (c t) with hγ
  set Γ : ℝ → 𝔼 n := fun t ↦ e (φ (R.symm (P (γ t)))) with hΓ
  have hγ0 : γ 0 = e p := by simp only [hγ, hc0]
  have hγd : HasDerivAt γ u 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
    have hl : HasFDerivAt (expChart (E := 𝔼 n) p) (ContinuousLinearMap.id ℝ (𝔼 n))
        ((fun t : ℝ ↦ t • u) 0) := by
      simpa using hasFDerivAt_expChart_zero (E := 𝔼 n) p
    have h4 := hl.comp_hasDerivAt (0 : ℝ) h0
    exact h4
  have hagen : P (γ 0) = R w₀ := by
    rw [hγ0, hRh]
  have haT : P (γ 0) ∈ R.target := hagen ▸ R.map_source hw₀R
  have hsymm0 : R.symm (P (γ 0)) = w₀ := by rw [hagen]; exact R.left_inv hw₀R
  have hRd : HasFDerivAt R ((ContinuousLinearEquiv.refl ℝ (𝔼 k) : (𝔼 k) ≃L[ℝ] (𝔼 k)) :
      (𝔼 k) →L[ℝ] (𝔼 k)) (R.symm (P (γ 0))) := by rw [hsymm0]; exact hhd
  have hRs := R.hasFDerivAt_symm haT hRd
  have h1 : HasDerivAt (fun t ↦ P (γ t)) (P u) 0 := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd
  have h2 : HasDerivAt (fun t ↦ R.symm (P (γ t))) (P u) 0 := by
    have h2' := hRs.comp_hasDerivAt (0 : ℝ) h1
    exact h2'
  have hΦd' : HasFDerivAt (fun w ↦ e (φ w)) D (R.symm (P (γ 0))) := by
    rw [hsymm0]; exact hΦd
  have h3 : HasDerivAt Γ (D (P u)) 0 := by
    have h3' := hΦd'.comp_hasDerivAt (0 : ℝ) h2
    exact h3'
  -- agreement on `[0, δ)`
  have hΓγ : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t = Γ t := by
    filter_upwards [hev] with t ⟨w, hwR, hw⟩
    have : R.symm (P (γ t)) = w := by
      have h4 : P (γ t) = R w := by rw [hRh]; simp only [hh, hγ, hw]
      rw [h4]; exact R.left_inv hwR
    show e (c t) = e (φ (R.symm (P (γ t))))
    rw [this, hw]
  have hΓγ0 : γ 0 = Γ 0 := hΓγ.self_of_nhdsWithin (Set.mem_Ici.2 le_rfl)
  have h5 : HasDerivWithinAt γ (D (P u)) (Ici (0 : ℝ)) 0 :=
    h3.hasDerivWithinAt.congr_of_eventuallyEq hΓγ hΓγ0
  have h6 := UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici 0) hγd.hasDerivWithinAt h5
  exact ⟨P u, h6.symm⟩

end RicciGeometry
