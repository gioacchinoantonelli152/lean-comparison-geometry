module

public import RicciGeometry.Soul.BusemannConcave

/-!
# Proposition 13.6 (1): the function `f = inf_{γ ∈ R_o} b_γ`

Lecture notes, Lecture 13, p. 72.
On a complete connected noncompact manifold, `R_o` is nonempty, every `b_γ` with
`γ ∈ R_o` satisfies `-d(o, x) ≤ b_γ(x)`, so `f` is the true infimum (`isGLB_busemannInf`), it is
1-Lipschitz (no curvature hypothesis) and, if `K ≥ 0`, concave along geodesics (Lemma 13.4).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

section Complete
variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- On a noncompact complete connected manifold there is a ray from every point. -/
theorem exists_mem_raysFrom (hnc : ¬ CompactSpace M) (o : M) :
    ∃ γ : ℝ≥0 → M, γ ∈ raysFrom (n := n) o := by
  have : ProperSpace (MetricOf M) := properSpace_metricOf 𝓘(ℝ, 𝔼 n) M
  have hgeo : IsGeodesicSpace (MetricOf M) :=
    (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 n) M).exists_shortestPath
  have hnc' : ¬ CompactSpace (MetricOf M) := hnc
  obtain ⟨γ, h0, hγ⟩ := exists_isRay_of_not_compactSpace hgeo hnc' (toMetricOf o)
  exact ⟨fun t ↦ ofMetricOf (γ t), isGeodesicRay_iff.2 hγ, h0⟩

/-- `b_γ(γ(0)) = 0` for a geodesic ray. -/
theorem busemann_apply_zero {γ : ℝ≥0 → M} (hγ : IsGeodesicRay (n := n) γ) :
    busemann γ (γ 0) = 0 := by
  have hγ' : IsRay (X := MetricOf M) (fun t ↦ toMetricOf (γ t)) := isGeodesicRay_iff.1 hγ
  have h := busemann_ray hγ' 0
  rw [NNReal.coe_zero, neg_zero] at h
  exact h

/-- For `γ ∈ R_o`: `b_γ(o) = 0`. -/
theorem busemann_eq_zero_of_mem_raysFrom {o : M} {γ : ℝ≥0 → M} (hγ : γ ∈ raysFrom (n := n) o) :
    busemann γ o = 0 := by
  rw [← hγ.2]; exact busemann_apply_zero hγ.1

/-- For `γ ∈ R_o`: `-d(o, x) ≤ b_γ(x)`. -/
theorem neg_edist_le_busemann {o : M} {γ : ℝ≥0 → M} (hγ : γ ∈ raysFrom (n := n) o) (x : M) :
    -(edist o x).toReal ≤ busemann γ x := by
  have h := busemann_le_add_edist hγ.1 o x
  rw [busemann_eq_zero_of_mem_raysFrom hγ] at h
  linarith

/-- **Proposition 13.6 (1)**, finiteness and 1-Lipschitz (p. 72). -/
theorem isGLB_busemannInf (hnc : ¬ CompactSpace M) (o x : M) :
    IsGLB ((fun γ ↦ busemann γ x) '' raysFrom (n := n) o) (busemannInf (n := n) o x) := by
  obtain ⟨γ, hγ⟩ := exists_mem_raysFrom (n := n) hnc o
  refine isGLB_csInf ⟨_, γ, hγ, rfl⟩ ⟨-(edist o x).toReal, ?_⟩
  rintro _ ⟨γ', hγ', rfl⟩
  exact neg_edist_le_busemann hγ' x

theorem lipschitzWith_busemannInf (hnc : ¬ CompactSpace M) (o : M) :
    LipschitzWith 1 (busemannInf (n := n) o) := by
  have key : ∀ x y : M, busemannInf (n := n) o x ≤ busemannInf (n := n) o y + (edist x y).toReal := by
    intro x y
    have h1 : busemannInf (n := n) o x - (edist x y).toReal ≤ busemannInf (n := n) o y := by
      obtain ⟨γ, hγ⟩ := exists_mem_raysFrom (n := n) hnc o
      refine le_csInf ⟨_, γ, hγ, rfl⟩ ?_
      rintro _ ⟨γ', hγ', rfl⟩
      have h2 := (isGLB_busemannInf (n := n) hnc o x).1 ⟨γ', hγ', rfl⟩
      have h3 := busemann_le_add_edist hγ'.1 x y
      linarith
    linarith
  refine LipschitzWith.of_edist_le fun x y ↦ ?_
  rw [edist_dist, Real.dist_eq]
  have hxy : (edist y x).toReal = (edist x y).toReal := by rw [edist_comm]
  calc ENNReal.ofReal |busemannInf (n := n) o x - busemannInf (n := n) o y|
      ≤ ENNReal.ofReal (edist x y).toReal :=
        ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith [key y x], by linarith [key x y]⟩)
    _ = edist x y := ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace x y)

/-- **Proposition 13.6 (1)**, concavity. -/
theorem isConcaveAlongGeodesics_busemannInf (hK : NonnegSectionalCurvature n M)
    (hnc : ¬ CompactSpace M) (o : M) :
    IsConcaveAlongGeodesics (n := n) (busemannInf (n := n) o) := by
  intro x v
  have hdom : ∀ τ : ℝ, τ ∈ geodesicDomain x v := fun τ ↦
    eq_univ_iff_forall.1 (geodesicDomain_eq_univ (E := 𝔼 n) x v) τ
  rw [geodesicDomain_eq_univ (E := 𝔼 n) x v]
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_raysFrom (n := n) hnc o
  refine le_csInf ⟨_, γ₀, hγ₀, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have h1 := (isGLB_busemannInf (n := n) hnc o (geodesic x v s)).1 ⟨γ, hγ, rfl⟩
  have h2 := (isGLB_busemannInf (n := n) hnc o (geodesic x v t)).1 ⟨γ, hγ, rfl⟩
  have h3 := (isConcaveAlongGeodesics_busemann hK hγ.1 x v).2 (hdom s) (hdom t) ha hb hab
  simp only [smul_eq_mul] at h3 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- `f(o) = 0` (supporting form of `b_γ(o) = 0`, used for Prop 13.6 (2), (3)). -/
theorem busemannInf_self (hnc : ¬ CompactSpace M) (o : M) : busemannInf (n := n) o o = 0 := by
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_raysFrom (n := n) hnc o
  apply le_antisymm
  · refine csInf_le ⟨-(edist o o).toReal, ?_⟩ ⟨γ₀, hγ₀, busemann_eq_zero_of_mem_raysFrom hγ₀⟩
    rintro _ ⟨γ', hγ', rfl⟩
    exact neg_edist_le_busemann hγ' o
  · refine le_csInf ⟨_, γ₀, hγ₀, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact (busemann_eq_zero_of_mem_raysFrom hγ).ge

end Complete

end RicciGeometry
