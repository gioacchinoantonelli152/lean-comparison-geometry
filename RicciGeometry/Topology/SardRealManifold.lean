module

public import RicciGeometry.Topology.SardReal
public import RicciGeometry.Topology.DegreeChart

/-!
# Morse–Sard for real-valued functions on manifolds

`volume_image_critical_real_eq_zero`: for `u : M → ℝ` of class `C^∞` on an open set `U` of an
`n`-manifold `M` (second countable), the set of critical values `u '' {x ∈ U | Du x = 0}` is
Lebesgue-null.  The proof reads `u` in extended charts (`inChartR`) and applies the Euclidean
theorem `volume_image_critical_real_euclid`; countably many charts suffice
(`measure_image_eq_zero_of_locally`).
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]

/-- The real-valued map `u` read in the extended chart at `x₀`. -/
def inChartR (u : M → ℝ) (x₀ : M) : (𝔼 n) → ℝ :=
  u ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm

theorem inChartR_apply {u : M → ℝ} {x₀ x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) :
    inChartR u x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) = u x := by
  change u ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x)) = u x
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x₀).left_inv hx]

variable [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

theorem contDiffOn_inChartR {u : M → ℝ} {U : Set M}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u U) (x₀ : M) :
    ContDiffOn ℝ ∞ (inChartR u x₀) (chartDomain n U x₀) := by
  have h := (contMDiffOn_iff.1 hu).2 x₀ (u x₀)
  rw [extChartAt_model_space_eq_id] at h
  simpa [inChartR, chartDomain] using h

theorem exists_mfderiv_real_apply_eq {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u U) {x₀ x : M}
    (hx : x ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) (hxU : x ∈ U) :
    ∃ A : (𝔼 n) ≃L[ℝ] 𝔼 n, ∀ ξ : 𝔼 n, mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) u x ξ =
      fderiv ℝ (inChartR u x₀) (extChartAt 𝓘(ℝ, 𝔼 n) x₀ x) (A ξ) := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀
  have hdiff : DifferentiableAt ℝ (inChartR u x₀) (φ x) :=
    ((contDiffOn_inChartR hu x₀).contDiffAt ((isOpen_chartDomain hU x₀).mem_nhds
      (mem_chartDomain hx hxU))).differentiableAt (by simp)
  have hev : u =ᶠ[𝓝 x] inChartR u x₀ ∘ φ := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
    exact (inChartR_apply hy).symm
  have hφd : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ x :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, 𝔼 n)])
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, 𝔼 n)) hx
  refine ⟨e, fun ξ => ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.2 hdiff) hφd,
    mfderiv_eq_fderiv]
  have hξ : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ x ξ = e ξ := by rw [← he]; rfl
  change fderiv ℝ (inChartR u x₀) (φ x) (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) φ x ξ) = _
  rw [hξ]
  rfl

/-- **Morse–Sard for real-valued functions on a manifold.** For `u` of class `C^∞` on an open set
`U` of a second-countable `n`-manifold, the critical values `u '' {x ∈ U | mfderiv u x = 0}` form a
Lebesgue-null subset of `ℝ`. -/
theorem volume_image_critical_real_eq_zero [SecondCountableTopology M] {u : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u U) :
    volume (u '' {x ∈ U | mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) u x = 0}) = 0 := by
  refine measure_image_eq_zero_of_locally volume u _ fun x₀ _ => ?_
  refine ⟨(extChartAt 𝓘(ℝ, 𝔼 n) x₀).source, extChartAt_source_mem_nhds x₀, ?_⟩
  refine measure_mono_null (t := inChartR u x₀ ''
    {q | q ∈ chartDomain n U x₀ ∧ fderiv ℝ (inChartR u x₀) q = 0}) ?_
    (volume_image_critical_real_euclid n (isOpen_chartDomain hU x₀) (contDiffOn_inChartR hu x₀))
  rintro _ ⟨y, ⟨⟨hyU, hcrit⟩, hyt⟩, rfl⟩
  obtain ⟨A, hA⟩ := exists_mfderiv_real_apply_eq hU hu hyt hyU
  refine ⟨extChartAt 𝓘(ℝ, 𝔼 n) x₀ y, ⟨mem_chartDomain hyt hyU, ?_⟩, inChartR_apply hyt⟩
  ext v
  have := hA (A.symm v)
  rw [hcrit, ContinuousLinearEquiv.apply_symm_apply] at this
  exact this.symm

/-- Almost every `t ∈ ℝ` is a regular value of a smooth `u : M → ℝ`. -/
theorem ae_forall_mfderiv_ne_zero [SecondCountableTopology M] {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) :
    ∀ᵐ t : ℝ, ∀ x : M, u x = t → mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) u x ≠ 0 := by
  have h := volume_image_critical_real_eq_zero (u := u) (U := univ) isOpen_univ hu.contMDiffOn
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) h
  simp only [not_forall, not_not] at ht
  obtain ⟨x, hxt, hx0⟩ := ht
  exact ⟨x, ⟨mem_univ _, hx0⟩, hxt⟩

end RicciGeometry
