module

public import RicciGeometry.Soul.Submanifold

/-!
# A transverse slice of a submanifold chart

Lecture notes, Lemma 13.7 item 4 (p. 75): "a `(k-1)`-dimensional `H ⊂ N` through `c(r)` transverse to
`c'(r)`".

* `exists_slice` -- let `φN` be a local parametrization of a `(j+1)`-submanifold `N`, `w₁ ∈ W` and
  `ν ≠ 0` a tangent vector in the range of `Dφ_N(w₁)`. Then there is a `C^∞` map `φ : 𝔼 j → M` near
  `0` with `φ 0 = φN w₁`, values in `N`, injective differential at `0`, and no nonzero multiple of
  `ν` in the range of `Dφ(0)`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **A slice transverse to a tangent vector.** See the module docstring. -/
theorem exists_slice {j : ℕ} {N U₁ : Set M} {W : Set (𝔼 (j + 1))} {φN : (𝔼 (j + 1)) → M}
    (hl : IsLocalParam (n := n) (j + 1) N U₁ W φN) {w₁ : 𝔼 (j + 1)} (hw₁ : w₁ ∈ W) {ν : 𝔼 n}
    (hν : ν ∈ Set.range
      (mfderiv 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) φN w₁ : (𝔼 (j + 1)) →L[ℝ] (𝔼 n)))
    (hν0 : ν ≠ 0) :
    ∃ φ : (𝔼 j) → M, (∀ᶠ w in 𝓝 (0 : 𝔼 j), ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ φ w) ∧
      φ 0 = φN w₁ ∧ (∀ᶠ w in 𝓝 (0 : 𝔼 j), φ w ∈ N) ∧
      Injective (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ 0) ∧
      ∀ c : ℝ, c ≠ 0 → c • ν ∉
        Set.range (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ 0 : (𝔼 j) →L[ℝ] (𝔼 n)) := by
  obtain ⟨-, hW, hφ, hinj, himg, -⟩ := hl
  obtain ⟨ξ₀, hξ₀⟩ := hν
  have hξ0 : ξ₀ ≠ 0 := by
    rintro rfl
    apply hν0
    rw [← hξ₀]
    exact map_zero _
  have : Fact (Module.finrank ℝ (𝔼 (j + 1)) = j + 1) := ⟨by simp⟩
  set K : Submodule ℝ (𝔼 (j + 1)) := (ℝ ∙ ξ₀)ᗮ with hKdef
  have hK : Module.finrank ℝ K = j :=
    Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := j) hξ0
  let e : (𝔼 j) ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq (𝔼 j) K (by simp [hK])
  let ι : (𝔼 j) →L[ℝ] (𝔼 (j + 1)) :=
    LinearMap.toContinuousLinearMap (K.subtype ∘ₗ e.toLinearMap)
  have hιv : ∀ w, ι w = ((e w : K) : 𝔼 (j + 1)) := fun w ↦ rfl
  have hιinj : Injective ι := by
    intro a b hab
    rw [hιv, hιv] at hab
    exact e.injective (Subtype.ext hab)
  have hιK : ∀ w, ι w ∈ K := fun w ↦ by rw [hιv]; exact (e w).2
  set aff : (𝔼 j) → (𝔼 (j + 1)) := fun w ↦ w₁ + ι w with haff
  have h0 : aff 0 = w₁ := by simp [haff]
  have haffc : Continuous aff := continuous_const.add ι.continuous
  have hafs : ContMDiff 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 (j + 1)) ∞ aff :=
    contMDiff_iff_contDiff.2 (contDiff_const.add ι.contDiff)
  have hev : ∀ᶠ w in 𝓝 (0 : 𝔼 j), aff w ∈ W :=
    haffc.continuousAt.eventually_mem (by rw [h0]; exact hW.mem_nhds hw₁)
  have hsm : ∀ w, aff w ∈ W → ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (φN ∘ aff) w :=
    fun w hw ↦ ContMDiffAt.comp w (hφ.contMDiffAt (hW.mem_nhds hw)) (hafs w)
  have hφ1 : ContMDiffAt 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) ∞ φN w₁ := hφ.contMDiffAt (hW.mem_nhds hw₁)
  have hg : HasMFDerivAt 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) φN (aff 0)
      (mfderiv 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) φN w₁) := by
    rw [h0]; exact (hφ1.mdifferentiableAt (by simp)).hasMFDerivAt
  have hf : HasMFDerivAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 (j + 1)) aff 0 (ι : (𝔼 j) →L[ℝ] (𝔼 (j + 1))) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (ι.hasFDerivAt.const_add w₁)
  have hcomp := HasMFDerivAt.comp (0 : 𝔼 j) hg hf
  have hD : mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) (φN ∘ aff) 0 =
      (mfderiv 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) φN w₁ : (𝔼 (j + 1)) →L[ℝ] (𝔼 n)).comp ι := by
    rw [hcomp.mfderiv]
    rfl
  refine ⟨φN ∘ aff, hev.mono hsm, by simp [h0], ?_, ?_, ?_⟩
  · filter_upwards [hev] with w hw
    have : φN (aff w) ∈ N ∩ U₁ := himg ▸ mem_image_of_mem φN hw
    exact this.1
  · rw [hD]
    exact (hinj w₁ hw₁).comp hιinj
  · rintro c hc ⟨w', hw'⟩
    rw [hD] at hw'
    have hw'' : (mfderiv 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) φN w₁ : (𝔼 (j + 1)) →L[ℝ] (𝔼 n)) (ι w') =
        (mfderiv 𝓘(ℝ, 𝔼 (j + 1)) 𝓘(ℝ, 𝔼 n) φN w₁ : (𝔼 (j + 1)) →L[ℝ] (𝔼 n)) (c • ξ₀) := by
      rw [map_smul, hξ₀]
      exact hw'
    have heq : ι w' = c • ξ₀ := hinj w₁ hw₁ hw''
    have hmem := hιK w'
    have hin := (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)
      (u := (ξ₀ : 𝔼 (j + 1)))).1 hmem
    rw [heq, inner_smul_right, real_inner_self_eq_norm_sq] at hin
    have hn : 0 < ‖ξ₀‖ := norm_pos_iff.2 hξ0
    have : c * ‖ξ₀‖ ^ 2 = 0 := hin
    exact hc ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hn.ne'))

end RicciGeometry
