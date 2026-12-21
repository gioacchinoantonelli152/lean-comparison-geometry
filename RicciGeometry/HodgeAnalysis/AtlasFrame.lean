module

public import RicciGeometry.HodgeAnalysis.AtlasGramSchmidt
public import IntermediateCurvature.Geometry.ChartMetric
public import IntermediateCurvature.Geometry.ChristoffelLC
public import RicciGeometry.Forms.CovariantMetric

/-!
# Smooth orthonormal coordinate frames on a chart

In the preferred chart at `x` (target `U`, `φ = extChartAt x`)
the metric is `chartMetric x : U → (E →L E →L ℝ)` (IC, smooth, positive definite).  Gram-Schmidt
(`exists_smooth_gramSchmidt`) applied to the standard basis gives `C^∞` maps
`coordFrame x k : 𝔼 n → 𝔼 n` with `chartMetric x y (a_j y) (a_k y) = δ_{jk}` on `U`.  Pushing them to `M`
with the coordinate frame `chartFrame x z` gives the orthonormal vector fields `orthoFrame x k`
on the chart domain, smooth as sections of the tangent bundle.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (chartMetric chartFrame)

/-- The standard basis, extended by zero, as a sequence indexed by `ℕ`. -/
def stdSeq (n : ℕ) (k : ℕ) : 𝔼 n :=
  if h : k < n then EuclideanSpace.basisFun (Fin n) ℝ ⟨k, h⟩ else 0

theorem stdSeq_not_mem_span (n : ℕ) {k : ℕ} (hk : k < n) :
    stdSeq n k ∉ Submodule.span ℝ (stdSeq n '' Iio k) := by
  set B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have himg : stdSeq n '' Iio k = B '' {i : Fin n | (i : ℕ) < k} := by
    ext v; constructor
    · rintro ⟨j, hj, rfl⟩
      have hjn : j < n := lt_trans hj hk
      exact ⟨⟨j, hjn⟩, hj, by simp [B, stdSeq, hjn]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by simp [B, stdSeq, i.2]⟩
  have hk' : stdSeq n k = B ⟨k, hk⟩ := by simp [B, stdSeq, hk]
  rw [himg, hk']
  exact B.linearIndependent.notMem_span_image (by simp)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- Existence of a smooth orthonormal coordinate frame for the chart metric. -/
theorem exists_coordFrame (x : M) :
    ∃ a : Fin n → (𝔼 n) → (𝔼 n),
      (∀ k, ContDiffOn ℝ ∞ (a k) (extChartAt 𝓘(ℝ, 𝔼 n) x).target) ∧
      ∀ y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target, ∀ j k,
        chartMetric x y (a j y) (a k y) = if j = k then 1 else 0 := by
  obtain ⟨a, ha, horth, -⟩ := exists_smooth_gramSchmidt (isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x)
    (IntermediateCurvature.contDiffOn_chartMetric x)
    (fun y _ u w ↦ IntermediateCurvature.chartMetric_symm x y u w)
    (fun y hy u hu ↦ IntermediateCurvature.chartMetric_self_pos hy hu)
    (stdSeq n) n (fun k hk ↦ stdSeq_not_mem_span n hk)
  refine ⟨fun k ↦ a k, fun k ↦ ha k, fun y hy j k ↦ ?_⟩
  rw [horth y hy j j.2 k k.2]
  simp [Fin.val_inj]

/-- A smooth orthonormal coordinate frame (chosen). -/
def coordFrame (x : M) : Fin n → (𝔼 n) → (𝔼 n) := (exists_coordFrame x).choose

theorem contDiffOn_coordFrame (x : M) (k : Fin n) :
    ContDiffOn ℝ ∞ (coordFrame x k) (extChartAt 𝓘(ℝ, 𝔼 n) x).target :=
  (exists_coordFrame x).choose_spec.1 k

theorem chartMetric_coordFrame (x : M) {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target)
    (j k : Fin n) : chartMetric x y (coordFrame x j y) (coordFrame x k y) = if j = k then 1 else 0 :=
  (exists_coordFrame x).choose_spec.2 y hy j k

/-- The orthonormal vector field on the chart domain of `x`: the coordinate frame pushed to `M`. -/
def orthoFrame (x : M) (k : Fin n) (z : M) : TangentSpace 𝓘(ℝ, 𝔼 n) z :=
  chartFrame (E := 𝔼 n) x z (coordFrame x k (extChartAt 𝓘(ℝ, 𝔼 n) x z))

theorem inner_orthoFrame (x : M) {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).source) (j k : Fin n) :
    ⟪orthoFrame x j z, orthoFrame x k z⟫ = if j = k then 1 else 0 := by
  have hy : extChartAt 𝓘(ℝ, 𝔼 n) x z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target :=
    (extChartAt 𝓘(ℝ, 𝔼 n) x).map_source hz
  have h := chartMetric_coordFrame x hy j k
  rw [IntermediateCurvature.chartMetric_apply] at h
  have key : ∀ z' : M, z' = z → ∀ u w : 𝔼 n,
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z') _ (chartFrame (E := 𝔼 n) x z' u) (chartFrame (E := 𝔼 n) x z' w) =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) _ (chartFrame (E := 𝔼 n) x z u) (chartFrame (E := 𝔼 n) x z w) := by
    rintro _ rfl _ _; rfl
  rw [key _ ((extChartAt 𝓘(ℝ, 𝔼 n) x).left_inv hz)] at h
  exact h

/-- The orthonormal frame is a smooth section of the tangent bundle on the chart domain. -/
theorem contMDiffOn_orthoFrame (x : M) (k : Fin n) :
    ContMDiffOn 𝓘(ℝ, 𝔼 n) (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)) ∞
      (fun z : M ↦ TotalSpace.mk' (𝔼 n) z (orthoFrame x k z))
      (extChartAt 𝓘(ℝ, 𝔼 n) x).source := by
  intro z hz
  have hz' : z ∈ (chartAt (𝔼 n) x).source := by simpa [extChartAt_source] using hz
  have hb : z ∈ (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x).baseSet := hz'
  rw [(trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x).contMDiffWithinAt_section_iff _ hb]
  have hφ : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (extChartAt 𝓘(ℝ, 𝔼 n) x)
      (extChartAt 𝓘(ℝ, 𝔼 n) x).source := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have hcd : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (coordFrame x k ∘ extChartAt 𝓘(ℝ, 𝔼 n) x)
      (extChartAt 𝓘(ℝ, 𝔼 n) x).source :=
    ((contDiffOn_coordFrame x k).contMDiffOn).comp hφ
      (fun z hz ↦ (extChartAt 𝓘(ℝ, 𝔼 n) x).map_source hz)
  refine (hcd z hz).congr (fun z' hz' ↦ ?_) ?_
  · have hz'' : z' ∈ (chartAt (𝔼 n) x).source := by simpa [extChartAt_source] using hz'
    have hb' : z' ∈ (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x).baseSet := hz''
    have := (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x).apply_mk_symm hb'
      (coordFrame x k (extChartAt 𝓘(ℝ, 𝔼 n) x z'))
    simp only [orthoFrame, IntermediateCurvature.chartFrame_eq_symm hz'']
    exact congrArg Prod.snd this
  · have := (trivializationAt (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n)) x).apply_mk_symm hb
      (coordFrame x k (extChartAt 𝓘(ℝ, 𝔼 n) x z))
    simp only [orthoFrame, IntermediateCurvature.chartFrame_eq_symm hz']
    exact congrArg Prod.snd this

end RicciGeometry
