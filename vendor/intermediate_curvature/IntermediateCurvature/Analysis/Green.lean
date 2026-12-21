module

public import IntermediateCurvature.Analysis.DivergenceTheorem
public import IntermediateCurvature.Foundations.FrameSmooth
public import IntermediateCurvature.Foundations.LieBracketFunction

/-!
# Smoothness of the gradient and Green's identity

* `contMDiffAt_mvfderiv_apply`: for `f` of class `C²` and a vector field `V` of class `C¹` on a
  chart domain, `y ↦ df_y(V y)` is `C¹` at the chart centre.
* `contMDiff_rgrad`: the gradient of a `C²` function is a `C¹` vector field.
* **`integral_mul_rlap`** (Green's identity): on a σ-compact Riemannian manifold with Riemannian
  volume `μ`, for `f` of class `C¹` vanishing outside a compact set and `h` of class `C²`,
  `∫ f Δh dμ = -∫ ⟪∇f, ∇h⟫ dμ`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace IntermediateCurvature

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- For `f` of class `C²` and `V` of class `C¹` on the chart domain at `x`, the function
`y ↦ df_y(V y)` is `C¹` at `x`. -/
theorem contMDiffAt_mvfderiv_apply {f : M → ℝ} (hf : CMDiff 2 f)
    {V : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hV : ∀ z ∈ (chartAt E x).source, CMDiffAt 1 (T% V) z) :
    CMDiffAt 1 (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (V y)) x := by
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hy := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq_mvfderiv_chart (hf x) V)
  have hfT : ContDiffOn ℝ 2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x).target :=
    contMDiffOn_iff_contDiffOn.mp
      (hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (n := ∞) x).of_le (by simp)))
  have hD : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) z)
      (extChartAt 𝓘(ℝ, E) x).target := hfT.fderiv_of_isOpen ho (by norm_num)
  have hVc : ContDiffOn ℝ 1 (coordVF x V) (extChartAt 𝓘(ℝ, E) x).target :=
    contDiffOn_coordVF (k := 1) (by simpa using hV)
  exact ((hD.clm_apply hVc).contDiffAt (ho.mem_nhds hy)).comp_contMDiffAt
    (contMDiffAt_extChartAt (n := 1))

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The gradient of a `C²` function is a `C¹` vector field. -/
theorem contMDiff_rgrad {f : M → ℝ} (hf : CMDiff 2 f) : CMDiff 1 (T% (rgrad (E := E) f)) := by
  intro x
  refine contMDiffAt_section_of_inner_localFrame (I := 𝓘(ℝ, E))
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (Module.finBasis ℝ E) (k := 1) fun l ↦ ?_
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x with he
  have hbase : e.baseSet = (chartAt E x).source := TangentBundle.trivializationAt_baseSet x
  have hV : ∀ z ∈ (chartAt E x).source,
      CMDiffAt 1 (T% (e.localFrame (Module.finBasis ℝ E) l)) z := by
    intro z hz
    rw [← hbase] at hz
    exact ((e.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, E)) (n := 1) (Module.finBasis ℝ E) l
      z hz).contMDiffAt (e.open_baseSet.mem_nhds hz))
  have h := contMDiffAt_mvfderiv_apply hf hV
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact inner_rgrad f y _

end Smooth

section Green

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The Laplacian of a `C²` function is continuous. -/
theorem continuous_rlap {h : M → ℝ} (hh : CMDiff 2 h) : Continuous (rlap (𝔼 n) h) :=
  continuous_rdiv (contMDiff_rgrad hh)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Pointwise Leibniz identity `div (f ∇h) = f Δh + ⟪∇f, ∇h⟫`. -/
theorem rdiv_smul_rgrad {f h : M → ℝ} (hf : CMDiff 1 f) (hh : CMDiff 2 h) (z : M) :
    rdiv (f • rgrad (E := 𝔼 n) h) z = f z * rlap (𝔼 n) h z + ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) h z⟫ :=
  rdiv_smul' ((contMDiff_rgrad hh z).mdifferentiableAt one_ne_zero)
    ((hf z).mdifferentiableAt one_ne_zero)

/-- **Green's identity.** On a σ-compact Riemannian manifold with Riemannian volume `μ`, for `f`
of class `C¹` vanishing outside a compact set and `h` of class `C²`,
`∫ f Δh dμ = -∫ ⟪∇f, ∇h⟫ dμ`. -/
theorem integral_mul_rlap [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ) {f h : M → ℝ}
    (hf : CMDiff 1 f) (hh : CMDiff 2 h) {K : Set M} (hK : IsCompact K)
    (hfK : ∀ z ∉ K, f z = 0) :
    ∫ z, f z * rlap (𝔼 n) h z ∂μ = -∫ z, ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) h z⟫ ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := f • rgrad (E := 𝔼 n) h with hY
  have hYC : CMDiff 1 (T% Y) := fun z ↦ (hf z).smul_section (contMDiff_rgrad hh z)
  have hYK : ∀ z ∉ K, Y z = 0 := fun z hz ↦ by simp [hY, hfK z hz]
  have hdivY : ∫ z, rdiv Y z ∂μ = 0 := integral_rdiv_eq_zero hμ hYC hK hYK
  have hA : Integrable (fun z ↦ f z * rlap (𝔼 n) h z) μ :=
    (hf.continuous.mul (continuous_rlap hh)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ by simp [hfK z hz])
  have hD : Integrable (rdiv Y) μ :=
    (continuous_rdiv hYC).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ rdiv_eq_zero_of_notMem hYC hK.isClosed hYK hz)
  have hpt : (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) h z⟫) = fun z ↦ rdiv Y z - f z * rlap (𝔼 n) h z := by
    funext z; rw [hY, rdiv_smul_rgrad hf hh z]; ring
  rw [hpt, integral_sub hD hA, hdivY, zero_sub, neg_neg]

end Green

end IntermediateCurvature
