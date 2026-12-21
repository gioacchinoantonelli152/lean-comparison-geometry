module

public import RicciGeometry.HeatConstruct.L2Basic
public import RicciGeometry.HeatConstruct.L2Smooth

/-!
# Smooth density in `L²(M)` and the mean-zero subspace (heat-kernel construction)

* `heatL2Smooth hμ`: the image of the smooth functions in `L²(μ)`; `heatL2Smooth_dense`.
* `heatL2Mean hμ : L²(μ) →L[ℝ] ℝ`, `g ↦ ⟪1, g⟫`, equal to `∫ g dμ` (`heatL2Mean_apply`).
* `heatL2Zero hμ`: its kernel, a closed submodule; `heatL2Zero_closure_smooth`: smooth mean-zero
  functions are dense in it.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [CompactSpace M]

/-- The smooth functions, as a subset of `L²(μ)`. -/
def heatL2Smooth (hμ : IsRiemannianVolume n M μ) : Set (Lp ℝ 2 μ) :=
  heatL2ToL2 hμ '' {f : C(M, ℝ) | ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f}

/-- **Smooth functions are dense in `L²(μ)`** on a closed manifold. -/
theorem heatL2Smooth_dense (hμ : IsRiemannianVolume n M μ) : Dense (heatL2Smooth hμ) :=
  (heatL2_denseRange hμ).dense_image (heatL2ToL2 hμ).continuous
    (heatL2SmoothAlg_dense (n := n) (M := M))

/-- The mean functional `g ↦ ⟪1, g⟫` on `L²(μ)`. -/
def heatL2Mean (hμ : IsRiemannianVolume n M μ) : Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (heatL2ToL2 hμ (1 : C(M, ℝ)))

theorem heatL2Mean_apply (hμ : IsRiemannianVolume n M μ) (g : Lp ℝ 2 μ) :
    heatL2Mean hμ g = ∫ x, g x ∂μ := by
  rw [heatL2Mean, innerSL_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [heatL2ToL2_ae hμ (1 : C(M, ℝ))] with x hx
  rw [hx]
  simp

/-- The closed subspace `L²₀(μ) = {g | ∫ g dμ = 0}` of mean-zero functions. -/
def heatL2Zero (hμ : IsRiemannianVolume n M μ) : Submodule ℝ (Lp ℝ 2 μ) :=
  LinearMap.ker (heatL2Mean hμ : Lp ℝ 2 μ →ₗ[ℝ] ℝ)

theorem mem_heatL2Zero (hμ : IsRiemannianVolume n M μ) {g : Lp ℝ 2 μ} :
    g ∈ heatL2Zero hμ ↔ ∫ x, g x ∂μ = 0 := by
  rw [heatL2Zero, LinearMap.mem_ker]
  show heatL2Mean hμ g = 0 ↔ _
  rw [heatL2Mean_apply]

theorem heatL2Zero_isClosed (hμ : IsRiemannianVolume n M μ) :
    IsClosed (heatL2Zero hμ : Set (Lp ℝ 2 μ)) :=
  (heatL2Mean hμ).isClosed_ker

/-- **Smooth mean-zero functions are dense in `L²₀(μ)`**: every `g ∈ L²₀` is within any `ε > 0`
of the class of a smooth `f` with `∫ f dμ = 0`. -/
theorem heatL2Zero_approx [Nonempty M] (hμ : IsRiemannianVolume n M μ) {g : Lp ℝ 2 μ}
    (hg : g ∈ heatL2Zero hμ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(M, ℝ), ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f ∧ ∫ x, f x ∂μ = 0 ∧
      ‖heatL2ToL2 hμ f - g‖ < ε := by
  have := heatL2_isFiniteMeasure hμ
  have := heatL2_isOpenPosMeasure hμ
  set one : Lp ℝ 2 μ := heatL2ToL2 hμ (1 : C(M, ℝ)) with hone
  set V : ℝ := (μ univ).toReal with hV
  have hVpos : 0 < V := ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top _ _)
  have hmeanf : ∀ f : C(M, ℝ), heatL2Mean hμ (heatL2ToL2 hμ f) = ∫ x, f x ∂μ := fun f ↦ by
    rw [heatL2Mean_apply]
    exact integral_congr_ae (heatL2ToL2_ae hμ f)
  have hnorm : ‖one‖ ^ 2 = V := by
    rw [← real_inner_self_eq_norm_sq, hone, heatL2_inner_toL2]
    simp [hV, Measure.real]
  obtain ⟨-, ⟨f, hf, rfl⟩, hd⟩ := (heatL2Smooth_dense hμ).exists_dist_lt g (half_pos hε)
  rw [dist_eq_norm, norm_sub_rev] at hd
  set a : ℝ := ∫ x, f x ∂μ with ha
  set c : ℝ := a / V with hc
  have hconst : ContinuousMap.const M c = c • (1 : C(M, ℝ)) := by ext x; simp
  have hg0 : heatL2Mean hμ g = 0 := LinearMap.mem_ker.1 hg
  have hmeand : heatL2Mean hμ (heatL2ToL2 hμ f - g) = a := by
    rw [map_sub, hmeanf, hg0, sub_zero]
  have ha_le : |a| ≤ ‖one‖ * ‖heatL2ToL2 hμ f - g‖ := by
    calc |a| = |⟪one, heatL2ToL2 hμ f - g⟫| := by rw [← hmeand]; rfl
      _ ≤ ‖one‖ * ‖heatL2ToL2 hμ f - g‖ := abs_real_inner_le_norm _ _
  have hcV : c * V = a := by rw [hc]; field_simp
  refine ⟨f - ContinuousMap.const M c, hf.sub contMDiff_const, ?_, ?_⟩
  · have hint : Integrable (fun x ↦ f x) μ := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    show ∫ x, (f x - c) ∂μ = 0
    rw [integral_sub hint (integrable_const c), integral_const]
    have hr : μ.real univ = V := rfl
    rw [hr, smul_eq_mul, mul_comm, hcV, sub_self]
  · have h1 : heatL2ToL2 hμ (f - ContinuousMap.const M c) - g
        = (heatL2ToL2 hμ f - g) - c • one := by
      rw [map_sub, hconst, map_smul, hone]; abel
    rw [h1]
    refine lt_of_le_of_lt (norm_sub_le _ _) ?_
    rw [norm_smul, Real.norm_eq_abs, hc, abs_div, abs_of_pos hVpos]
    have hn0 : 0 ≤ ‖one‖ := norm_nonneg _
    have : |a| / V * ‖one‖ ≤ ‖heatL2ToL2 hμ f - g‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hVpos]
      nlinarith [mul_le_mul_of_nonneg_left ha_le hn0, hnorm]
    linarith

/-- **Density in closure form**: `L²₀(μ)` is contained in the closure of the classes of smooth
mean-zero functions. -/
theorem heatL2Zero_closure_smooth [Nonempty M] (hμ : IsRiemannianVolume n M μ) :
    (heatL2Zero hμ : Set (Lp ℝ 2 μ)) ⊆
      closure (heatL2ToL2 hμ ''
        {f : C(M, ℝ) | ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f ∧ ∫ x, f x ∂μ = 0}) := by
  intro g hg
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨f, hf, hf0, hd⟩ := heatL2Zero_approx hμ hg hε
  exact ⟨_, ⟨f, ⟨hf, hf0⟩, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact hd⟩

end RicciGeometry
