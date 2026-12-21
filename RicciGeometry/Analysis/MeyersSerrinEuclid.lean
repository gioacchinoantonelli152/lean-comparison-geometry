module

public import RicciGeometry.Analysis.WeakSobolevChart7

/-!
# Local Meyers-Serrin: Euclidean mollification and chart comparison of lower integrals

* `lintegral_enorm_sq_eq`: `∫⁻ ‖h‖ₑ² = (eLpNorm h 2)²`.
* `euclid_mollify_tendsto`: for `f, G ∈ L²(ℝⁿ)` vanishing off a compact set with `G` the weak gradient
  of `f`, the mollifications `ρ_j ⋆ f` converge to `f` and their gradients to `G` in `L²`.
* `exists_lintegral_chart_le`: a Riemannian lower integral of a function supported in `φ⁻¹(C)`, `C`
  compact in the chart target, is bounded by a constant times the Euclidean integral of any
  majorant read in the chart.
* `chartLift_contMDiff_of_compact`: smooth lift of a function vanishing off a compact subset of the
  chart target.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Euclid

/-- `‖x‖ₑ² = ofReal (‖x‖²)`. -/
theorem enorm_sq_eq_ofReal {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `∫⁻ ‖h‖ₑ² = (eLpNorm h 2)²`. -/
theorem lintegral_enorm_sq_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {ν : Measure α} {h : α → E} (hh : AEStronglyMeasurable h ν) :
    ∫⁻ x, ‖h x‖ₑ ^ 2 ∂ν = eLpNorm h 2 ν ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

theorem tendsto_lintegral_sq_of_toReal {n : ℕ} {h : ℕ → (𝔼 n) → ℝ} (hm : ∀ j, MemLp (h j) 2)
    (ht : Tendsto (fun j ↦ (eLpNorm (h j) 2).toReal) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫⁻ y, ‖h j y‖ₑ ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j ↦ eLpNorm (h j) 2) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_iff (fun j ↦ (hm j).eLpNorm_ne_top) ENNReal.zero_ne_top).1 ht
  have h2 := ((ENNReal.continuous_pow 2).tendsto 0).comp h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  refine h2.congr fun j ↦ ?_
  simp [lintegral_enorm_sq_eq (hm j).aestronglyMeasurable]

/-- **Mollification in `L²` with gradients.** If `f, G ∈ L²(ℝⁿ)` vanish off a compact set and `G`
is the weak gradient of `f`, then `ρ_j ⋆ f → f` and `∇(ρ_j ⋆ f) → G` in `L²`. -/
theorem euclid_mollify_tendsto {n : ℕ} {f : (𝔼 n) → ℝ} {G : (𝔼 n) → 𝔼 n} {K : Set (𝔼 n)}
    (hK : IsCompact K) (hf : MemLp f 2) (hG : MemLp G 2) (hfK : ∀ y ∉ K, f y = 0)
    (hGK : ∀ y ∉ K, G y = 0) (hw : PDE.HasWeakGradOn (univ : Set (𝔼 n)) f G) :
    Tendsto (fun j ↦ ∫⁻ y, ‖mollify j f y - f y‖ₑ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∫⁻ y, ‖gradient (mollify j f) y - G y‖ₑ ^ 2) atTop (𝓝 0) := by
  have hm : ∀ j, MemLp (mollify j f) 2 := fun j ↦ (eLpNorm_mollify_le_toReal hK hf hfK j).1
  refine ⟨tendsto_lintegral_sq_of_toReal (h := fun j ↦ mollify j f - f) (fun j ↦ (hm j).sub hf)
    (by simpa using tendsto_eLpNorm_mollify_sub hK hf hfK) |>.congr fun j ↦ by simp, ?_⟩
  set b := stdOrthonormalBasis ℝ (𝔼 n) with hb
  have hGi : ∀ i, MemLp (fun y ↦ ⟪G y, b i⟫) 2 := fun i ↦ hG.inner_const (b i)
  have hGiK : ∀ i, ∀ y ∉ K, ⟪G y, b i⟫ = 0 := fun i y hy ↦ by simp [hGK y hy]
  have hmi : ∀ i j, MemLp (mollify j (fun y ↦ ⟪G y, b i⟫)) 2 := fun i j ↦
    (eLpNorm_mollify_le_toReal hK (hGi i) (hGiK i) j).1
  have hcomp : ∀ i, Tendsto (fun j ↦ ∫⁻ y, ‖mollify j (fun y ↦ ⟪G y, b i⟫) y - ⟪G y, b i⟫‖ₑ ^ 2)
      atTop (𝓝 0) := fun i ↦
    tendsto_lintegral_sq_of_toReal (h := fun j ↦ mollify j (fun y ↦ ⟪G y, b i⟫) - fun y ↦ ⟪G y, b i⟫)
      (fun j ↦ (hmi i j).sub (hGi i))
      (by simpa using tendsto_eLpNorm_mollify_sub hK (hGi i) (hGiK i)) |>.congr fun j ↦ by simp
  have hpt : ∀ j y, ‖gradient (mollify j f) y - G y‖ₑ ^ 2 =
      ∑ i, ‖mollify j (fun y ↦ ⟪G y, b i⟫) y - ⟪G y, b i⟫‖ₑ ^ 2 := by
    intro j y
    rw [enorm_sq_eq_ofReal, ← b.sum_sq_norm_inner_right,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [enorm_sq_eq_ofReal, inner_sub_right]
    have h1 : ⟪b i, gradient (mollify j f) y⟫ = mollify j (fun y ↦ ⟪G y, b i⟫) y := by
      rw [real_inner_comm, inner_gradient_apply', fderiv_mollify_apply (hw (b i)) j y]
    rw [h1, real_inner_comm]
  have hcm : ∀ j i, AEMeasurable (fun y ↦ ‖mollify j (fun y ↦ ⟪G y, b i⟫) y - ⟪G y, b i⟫‖ₑ ^ 2)
      volume := fun j i ↦
    (((hmi i j).sub (hGi i)).aestronglyMeasurable.enorm.pow_const 2)
  simp_rw [hpt]
  simp_rw [lintegral_finsetSum' _ fun i _ ↦ hcm _ i]
  simpa using tendsto_finsetSum _ fun i _ ↦ hcomp i

end Euclid

end RicciGeometry
