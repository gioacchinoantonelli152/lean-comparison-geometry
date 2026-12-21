module

public import RicciGeometry.Soul.ConeMapEmbedAux
public import RicciGeometry.Soul.ConeMap

/-!
# The cone over a submanifold is a `(j+1)`-submanifold in `C`

Lecture notes, Lemma 13.7, pp. 74-75 (items 2, 4: the cone `exp_z(λ exp_z⁻¹ φ(w))` has rank `k+1`
and lies in `C`).

* `exists_coneMap_nhds` -- the cone engine of `Soul/ConeMap.lean` with `C^∞` at every point near
  `(1, w₀)` (a local inverse of `exp_z` that is smooth on a neighbourhood);
* `exists_coneSubmanifold` -- let `C` be totally convex, `z ∈ C`, `φ : 𝔼 j → M` a map into `C`
  near `w₀` with `φ w₀ = exp_z v`, `D exp_z(v)` injective, `Dφ(w₀)` injective, and the radial
  velocity `D exp_z(v)[v]` not tangent (`∉ range Dφ(w₀)`). Then the one-sided cone
  `Q = {exp_z(s V(φ w)) | 1 - ε < s < 1, w ∈ W}` is an embedded `(j+1)`-submanifold contained in
  `C`, and contains the rays `s ↦ exp_z(s V(φ w))`, `1 - ε < s < 1`, for `w ∈ W`.

The identification `𝔼 (j+1) ≃ ℝ × 𝔼 j` is a continuous linear equivalence `Θ`; the
parametrization of `Q` is `Ψ ∘ Θ`.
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

/-- **The cone engine, smooth near the base point.** As `exists_coneMap`, but `φ` is only assumed
`C^∞` near `w₀`, and `Ψ` is moreover `C^∞` at every `(s, w)` with `w` near `w₀`. -/
theorem exists_coneMap_nhds {j : ℕ} {z : M} {v : 𝔼 n} (hv : Injective (dExp z v))
    {φ : (𝔼 j) → M} {w₀ : 𝔼 j}
    (hφ : ∀ᶠ w in 𝓝 w₀, ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ φ w)
    (hφv : φ w₀ = expMap (E := 𝔼 n) z v) :
    ∃ V : M → 𝔼 n, V (φ w₀) = v ∧ (∀ᶠ w in 𝓝 w₀, expMap (E := 𝔼 n) z (V (φ w)) = φ w) ∧
      (∀ᶠ w in 𝓝 w₀, ∀ s : ℝ,
        ContMDiffAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (coneMap z V φ) (s, w)) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) (coneMap z V φ) (1, w₀)
        (coneDeriv (dExp z v v) (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀)) := by
  have hφ0 : ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ φ w₀ := hφ.self_of_nhds
  obtain ⟨V, hVs, hVv, hVr, -⟩ := exists_expMap_localInverse_nhds (n := n) (q := z) hv
  rw [← hφv] at hVs hVv hVr
  have heq : ∀ᶠ w in 𝓝 w₀, expMap (E := 𝔼 n) z (V (φ w)) = φ w :=
    hφ0.continuousAt.eventually hVr
  have hVs' : ∀ᶠ w in 𝓝 w₀, ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (fun w ↦ V (φ w)) w := by
    filter_upwards [hφ, hφ0.continuousAt.eventually hVs] with w hw1 hw2
    exact ContMDiffAt.comp w hw2 hw1
  have hf : ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (fun w ↦ V (φ w)) w₀ := hVs'.self_of_nhds
  refine ⟨V, hVv, heq, ?_, ?_⟩
  · filter_upwards [hVs'] with w hw s using contMDiffAt_coneMap hw s
  · have hA : HasFDerivAt (fun w ↦ V (φ w)) (fderiv ℝ (fun w ↦ V (φ w)) w₀) w₀ :=
      ((contMDiffAt_iff_contDiffAt.1 hf).differentiableAt (by simp)).hasFDerivAt
    set A := fderiv ℝ (fun w ↦ V (φ w)) w₀ with hAdef
    have hgen := hasMFDerivAt_coneMap (z := z) (V := V) (φ := φ) hA 1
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
    refine hgen.congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun p : ℝ × 𝔼 j ↦ ?_
    rw [← hL]
    simp only [one_smul]
    change dExp z ((1 : ℝ) • v : 𝔼 n) (p.1 • v + A p.2) = p.1 • dExp z v v + dExp z v (A p.2)
    rw [one_smul]
    erw [(dExp z v).map_add, (dExp z v).map_smul]

/-- **The cone over a submanifold is a `(j+1)`-submanifold in `C`** (R1). Let `C` be totally
convex, `z ∈ C`, `φ : 𝔼 j → M` `C^∞` near `w₀` with values in `C` near `w₀`, `φ w₀ = exp_z v`,
`D exp_z(v)` and `Dφ(w₀)` injective, and `D exp_z(v)[v] ∉ range Dφ(w₀)`. Then there are a map
`V` (a local inverse of `exp_z`, `V (φ w₀) = v`), `ε > 0`, an open `W ∋ w₀` and an embedded
`(j+1)`-submanifold `Q ⊆ C` such that `exp_z(V(φ w)) = φ w` and the rays
`s ↦ geodesic z (V (φ w)) s`, `1 - ε < s < 1`, lie in `Q` for `w ∈ W`. -/
theorem exists_coneSubmanifold {C : Set M} (hC : IsTotallyConvex (n := n) C) {z : M} (hz : z ∈ C)
    {j : ℕ} {v : 𝔼 n} (hv : Injective (dExp z v)) {φ : (𝔼 j) → M} {w₀ : 𝔼 j}
    (hφ : ∀ᶠ w in 𝓝 w₀, ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ φ w)
    (hφv : φ w₀ = expMap (E := 𝔼 n) z v) (hφC : ∀ᶠ w in 𝓝 w₀, φ w ∈ C)
    (hinj : Injective (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀))
    (hR : (dExp z v v : 𝔼 n) ∉
      Set.range (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ : (𝔼 j) →L[ℝ] (𝔼 n))) :
    ∃ (Q : Set M) (V : M → 𝔼 n) (ε : ℝ) (W : Set (𝔼 j)),
      Q ⊆ C ∧ IsEmbeddedSubmanifold (n := n) (j + 1) Q ∧ 0 < ε ∧ IsOpen W ∧ w₀ ∈ W ∧
      V (φ w₀) = v ∧ (∀ w ∈ W, expMap (E := 𝔼 n) z (V (φ w)) = φ w) ∧
      ∀ w ∈ W, ∀ s ∈ Ioo (1 - ε) 1, geodesic z (V (φ w)) s ∈ Q := by
  obtain ⟨V, hVv, hV1, hΨs, hΨd⟩ := exists_coneMap_nhds hv hφ hφv
  have hDinj : Injective (coneDeriv (dExp z v v) (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀)) :=
    (injective_coneDeriv_iff (R := dExp z v v) hinj).2 hR
  -- the identification `𝔼 (j+1) ≃ ℝ × 𝔼 j`
  let Θ : (𝔼 (j + 1)) ≃L[ℝ] (ℝ × 𝔼 j) := ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
  set a : 𝔼 (j + 1) := Θ.symm (1, w₀) with ha
  have hΘa : Θ a = (1, w₀) := Θ.apply_symm_apply _
  set ψ : (𝔼 (j + 1)) → M := (coneMap z V φ) ∘ Θ with hψdef
  have hΘsm : ContMDiff 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, ℝ × 𝔼 j) ∞ Θ :=
    (Θ : (𝔼 (j + 1)) →L[ℝ] (ℝ × 𝔼 j)).contMDiff
  have hψs : ∀ᶠ b in 𝓝 a, ContMDiffAt 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) ∞ ψ b := by
    have hev : ∀ᶠ p in 𝓝 (1, w₀),
        ContMDiffAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (coneMap z V φ) p := by
      have := (continuous_snd.tendsto ((1 : ℝ), w₀)).eventually hΨs
      filter_upwards [this] with p hp
      exact hp p.1
    rw [← hΘa] at hev
    filter_upwards [Θ.continuousAt.eventually hev] with b hb
    exact ContMDiffAt.comp b hb (hΘsm b)
  have hψd : HasMFDerivAt 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) ψ a
      ((coneDeriv (dExp z v v) (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀)).comp
        (Θ : (𝔼 (j + 1)) →L[ℝ] (ℝ × 𝔼 j))) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) (coneMap z V φ) (Θ a)
        (coneDeriv (dExp z v v) (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀)) := by
      rw [hΘa]; exact hΨd
    have h2 : HasMFDerivAt 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, ℝ × 𝔼 j) Θ a
        (Θ : (𝔼 (j + 1)) →L[ℝ] (ℝ × 𝔼 j)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 Θ.hasFDerivAt
    exact h1.comp a h2
  have hψinj : Injective (mfderiv 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) ψ a) := by
    rw [hψd.mfderiv]
    exact hDinj.comp Θ.injective
  obtain ⟨W₁, hW₁o, haW₁, hW₁c, hW₁i, hW₁e⟩ :=
    exists_isOpen_isEmbedding_of_injective_mfderiv hψs hψinj
  -- a box around `(1, w₀)` inside `Θ '' W₁`
  have hbox : Θ '' W₁ ∈ 𝓝 ((1 : ℝ), w₀) := by
    have := (Θ.toHomeomorph.isOpenMap W₁ hW₁o).mem_nhds ⟨a, haW₁, hΘa⟩
    exact this
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ := mem_nhds_prod_iff.1 hbox
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.1 hU₁
  have hgood : ∀ᶠ w in 𝓝 w₀, w ∈ V₁ ∧ φ w ∈ C ∧ expMap (E := 𝔼 n) z (V (φ w)) = φ w :=
    (show ∀ᶠ w in 𝓝 w₀, w ∈ V₁ from hV₁).and (hφC.and hV1)
  obtain ⟨W, hWsub, hWo, hw₀W⟩ := _root_.mem_nhds_iff.1 hgood
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min ε' 1 := ⟨_, rfl⟩
  have hε1 : ε ≤ ε' := hεdef ▸ min_le_left _ _
  have hε2 : ε ≤ 1 := hεdef ▸ min_le_right _ _
  have hεpos : 0 < ε := hεdef ▸ lt_min hε' one_pos
  have hIoo : ∀ s ∈ Ioo (1 - ε) 1, s ∈ U₁ := fun s hs ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  have hSo : IsOpen (Θ ⁻¹' (Ioo (1 - ε) 1 ×ˢ W)) :=
    (isOpen_Ioo.prod hWo).preimage Θ.continuous
  have hSW : Θ ⁻¹' (Ioo (1 - ε) 1 ×ˢ W) ⊆ W₁ := by
    intro b hb
    have h1 : Θ b ∈ U₁ ×ˢ V₁ := ⟨hIoo _ hb.1, (hWsub hb.2).1⟩
    obtain ⟨b', hb', hb'e⟩ := hUV h1
    exact (Θ.injective hb'e) ▸ hb'
  have hmemC : ∀ t ∈ Ioo (1 - ε) 1, ∀ w ∈ W, coneMap z V φ (t, w) ∈ C := by
    intro t ht w hw
    obtain ⟨-, hwC, hwe⟩ := hWsub hw
    have h0 : 0 ≤ t := by linarith [ht.1]
    have h1 : geodesic z (V (φ w)) 1 = φ w := by
      rw [← coneMap_eq_geodesic z V φ 1 w]
      exact coneMap_one_of hwe
    rw [coneMap_eq_geodesic]
    exact hC z (V (φ w)) hz (mem_geodesicDomain_univ z _ 1) (by rw [h1]; exact hwC) t ⟨h0, ht.2.le⟩
  refine ⟨ψ '' (Θ ⁻¹' (Ioo (1 - ε) 1 ×ˢ W)), V, ε, W, ?_,
    isEmbeddedSubmanifold_image_of_isOpen hW₁c hW₁i hW₁e hSo hSW, hεpos, hWo, hw₀W, hVv,
    fun w hw ↦ (hWsub hw).2.2, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact hmemC _ hb.1 _ hb.2
  · intro w hw s hs
    have hmem : Θ.symm (s, w) ∈ Θ ⁻¹' (Ioo (1 - ε) 1 ×ˢ W) := by
      show Θ (Θ.symm (s, w)) ∈ Ioo (1 - ε) 1 ×ˢ W
      rw [Θ.apply_symm_apply]
      exact ⟨hs, hw⟩
    refine ⟨Θ.symm (s, w), hmem, ?_⟩
    show coneMap z V φ (Θ (Θ.symm (s, w))) = _
    rw [Θ.apply_symm_apply, coneMap_eq_geodesic]

end RicciGeometry
