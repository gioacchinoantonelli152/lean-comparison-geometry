module

public import RicciGeometry.Soul.BusemannInf
public import RicciGeometry.Metric.RayCluster

/-!
# Proposition 13.6 (2), (3): compact totally convex superlevel sets

Lecture notes, Lecture 13, pp. 72-73.
Assume `K ≥ 0`, `M` complete, connected, noncompact, `f = busemannInf o`.

* `isTotallyConvex_superlevel_busemannInf`: superlevel sets of a concave function are totally
  convex.
* `isCompact_superlevel_busemannInf`: for `a ≤ 0` the closed set `{f ≥ a}` is bounded: otherwise
  minimizing segments from `o` to far points `x_j` lie in `{f ≥ a}` (total convexity), and
  `exists_isRay_of_segments_in_closed` gives a ray `γ ∈ R_o` inside `{f ≥ a}`, contradicting
  `f(γ t) ≤ b_γ(γ t) = -t`. For `a > 0` it is a closed subset of `{f ≥ 0}`.
* `exists_isMaxOn_busemannInf`: `f` attains its maximum on the compact set `{f ≥ 0}`.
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

/-- A minimizing segment from `o` to `x` inside a totally convex set `C ∋ o` with `x ∈ C`. -/
theorem exists_segment_in_totallyConvex {C : Set M} (hC : IsTotallyConvex (n := n) C) {o : M}
    (ho : o ∈ C) {x : M} (hx : x ∈ C) :
    ∃ σ : ℝ → M, σ 0 = o ∧ (∀ s ∈ Icc (0 : ℝ) (edist o x).toReal, σ s ∈ C) ∧
      ∀ s ∈ Icc (0 : ℝ) (edist o x).toReal, ∀ t ∈ Icc (0 : ℝ) (edist o x).toReal,
        edist (σ s) (σ t) = ENNReal.ofReal |s - t| := by
  obtain ⟨v, hv, hvx⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) o x
  have hD : (edist o x).toReal = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) o) _ v := by
    rw [← hvx, show edist o (expMap (E := 𝔼 n) o v) = _ from hv,
      ENNReal.toReal_ofReal (tnorm_nonneg o v)]
  by_cases hv0 : v = 0
  · subst hv0
    have hD0 : (edist o x).toReal = 0 := by
      rw [hD]; exact (tnorm_eq_zero o).2 rfl
    refine ⟨fun _ ↦ o, rfl, fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
    · have : s = 0 := le_antisymm (hD0 ▸ hs.2) hs.1
      subst this; exact ho
    · have h1 : s = 0 := le_antisymm (hD0 ▸ hs.2) hs.1
      have h2 : t = 0 := le_antisymm (hD0 ▸ ht.2) ht.1
      subst h1; subst h2; simp
  · set c : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) o) _ v with hc
    have hcpos : 0 < c :=
      lt_of_le_of_ne (tnorm_nonneg o v) (Ne.symm ((tnorm_eq_zero o).not.mpr hv0))
    set θ : 𝔼 n := c⁻¹ • v with hθdef
    have hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) o) _ θ = 1 := by
      rw [hθdef, tnorm_smul, abs_of_pos (inv_pos.mpr hcpos), ← hc, inv_mul_cancel₀ hcpos.ne']
    have hcθ : (c • θ : 𝔼 n) = v := by
      rw [hθdef, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
    have hT : (c • θ : 𝔼 n) ∈ segDom (𝔼 n) o := by rw [hcθ]; exact hv
    refine ⟨fun s ↦ expMap (E := 𝔼 n) o (s • θ : 𝔼 n), ?_, fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
    · show expMap (E := 𝔼 n) o ((0 : ℝ) • θ : 𝔼 n) = o
      rw [zero_smul]; exact expMap_zero o
    · rw [hD] at hs
      have hdom : ∀ τ : ℝ, τ ∈ geodesicDomain o (v : TangentSpace 𝓘(ℝ, 𝔼 n) o) := fun τ ↦
        mem_geodesicDomain_of_complete o v τ
      have h1 := hC o (v : TangentSpace 𝓘(ℝ, 𝔼 n) o) ho (hdom 1) (by
        have e : geodesic o (v : TangentSpace 𝓘(ℝ, 𝔼 n) o) 1 = x :=
          ((expMap_smul (hdom 1)).symm.trans
            (congrArg (expMap (E := 𝔼 n) o) (one_smul ℝ v))).trans hvx
        rw [e]; exact hx) (s / c) ⟨div_nonneg hs.1 hcpos.le,
          (div_le_one hcpos).2 hs.2⟩
      have h3 : (s / c) • v = s • θ := by
        rw [← hcθ, smul_smul]; congr 1; field_simp
      have h2 : geodesic o (v : TangentSpace 𝓘(ℝ, 𝔼 n) o) (s / c) =
          expMap (E := 𝔼 n) o (s • θ : 𝔼 n) :=
        (expMap_smul (hdom (s / c))).symm.trans (congrArg (expMap (E := 𝔼 n) o) h3)
      exact (h2 ▸ h1 : expMap (E := 𝔼 n) o (s • θ : 𝔼 n) ∈ C)
    · rw [hD] at hs ht
      exact edist_expMap_smul_of_mem_segDom hθ hT hs ht

/-- **Proposition 13.6 (2)** (p. 73). -/
theorem isTotallyConvex_superlevel_busemannInf (hK : NonnegSectionalCurvature n M)
    (hnc : ¬ CompactSpace M) (o : M) (a : ℝ) :
    IsTotallyConvex (n := n) {x | a ≤ busemannInf (n := n) o x} :=
  (isConcaveAlongGeodesics_busemannInf hK hnc o).isTotallyConvex_superlevel a

/-- The superlevel sets `{f ≥ a}` are closed. -/
theorem isClosed_superlevel_busemannInf (hnc : ¬ CompactSpace M) (o : M) (a : ℝ) :
    IsClosed {x | a ≤ busemannInf (n := n) o x} :=
  isClosed_le continuous_const (lipschitzWith_busemannInf (n := n) hnc o).continuous

/-- For `a ≤ 0` the set `{f ≥ a}` is compact. -/
theorem isCompact_superlevel_busemannInf_of_nonpos (hK : NonnegSectionalCurvature n M)
    (hnc : ¬ CompactSpace M) (o : M) {a : ℝ} (ha : a ≤ 0) :
    IsCompact {x | a ≤ busemannInf (n := n) o x} := by
  have : ProperSpace (MetricOf M) := properSpace_metricOf 𝓘(ℝ, 𝔼 n) M
  set C : Set M := {x | a ≤ busemannInf (n := n) o x} with hCdef
  have hCc : IsClosed C := isClosed_superlevel_busemannInf hnc o a
  have hoC : o ∈ C := by
    show a ≤ busemannInf (n := n) o o
    rw [busemannInf_self hnc o]; exact ha
  have hconv := isTotallyConvex_superlevel_busemannInf hK hnc o a
  let C' : Set (MetricOf M) := C
  have hC'c : IsClosed C' := hCc
  have hbdd : Bornology.IsBounded C' := by
    by_contra hb
    rw [Metric.isBounded_iff_subset_closedBall (toMetricOf o)] at hb
    have hb' : ∀ R : ℝ, ∃ y ∈ C', R < dist (toMetricOf o) y := fun R ↦ by
      by_contra h
      push Not at h
      exact hb ⟨R, fun y hy ↦ mem_closedBall.2 (by rw [dist_comm]; exact h y hy)⟩
    have hseg : ∀ R : ℝ, ∃ (D : ℝ) (σ : ℝ → MetricOf M), R ≤ D ∧ σ 0 = toMetricOf o ∧
        (∀ s ∈ Icc 0 D, σ s ∈ C') ∧ ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, dist (σ s) (σ t) = |s - t| := by
      intro R
      obtain ⟨y, hyC, hy⟩ := hb' R
      obtain ⟨σ, h0, hmem, hiso⟩ := exists_segment_in_totallyConvex hconv hoC hyC
      refine ⟨(edist o y).toReal, fun s ↦ toMetricOf (σ s), ?_, h0, hmem, ?_⟩
      · have : dist (toMetricOf o) y = (edist o y).toReal := dist_toMetricOf o y
        rw [this] at hy
        linarith
      · intro s hs t ht
        rw [dist_toMetricOf, hiso s hs t ht, ENNReal.toReal_ofReal (abs_nonneg _)]
    obtain ⟨γ, h0, hγ, hγC⟩ := exists_isRay_of_segments_in_closed hC'c (toMetricOf o) hseg
    have hγM : (fun t ↦ ofMetricOf (γ t)) ∈ raysFrom (n := n) o :=
      ⟨isGeodesicRay_iff.2 hγ, h0⟩
    set t : ℝ≥0 := (-a + 1).toNNReal with ht
    have htr : (t : ℝ) = -a + 1 := by
      rw [ht, Real.coe_toNNReal _ (by linarith)]
    have h1 : busemannInf (n := n) o (ofMetricOf (γ t)) ≤
        busemann (fun t ↦ ofMetricOf (γ t)) (ofMetricOf (γ t)) :=
      (isGLB_busemannInf (n := n) hnc o (ofMetricOf (γ t))).1 ⟨_, hγM, rfl⟩
    have h2 : busemann (fun t ↦ ofMetricOf (γ t)) (ofMetricOf (γ t)) = -(t : ℝ) :=
      busemann_ray hγ t
    have h3 : a ≤ busemannInf (n := n) o (ofMetricOf (γ t)) := hγC t
    linarith
  exact Metric.isCompact_of_isClosed_isBounded hC'c hbdd

/-- **Proposition 13.6 (2)** (p. 73). -/
theorem isCompact_superlevel_busemannInf (hK : NonnegSectionalCurvature n M)
    (hnc : ¬ CompactSpace M) (o : M) (a : ℝ) :
    IsCompact {x | a ≤ busemannInf (n := n) o x} := by
  rcases le_total a 0 with ha | ha
  · exact isCompact_superlevel_busemannInf_of_nonpos hK hnc o ha
  · exact (isCompact_superlevel_busemannInf_of_nonpos hK hnc o le_rfl).of_isClosed_subset
      (isClosed_superlevel_busemannInf hnc o a) fun x hx ↦ ha.trans hx

/-- **Proposition 13.6 (3)** (p. 73). -/
theorem exists_isMaxOn_busemannInf (hK : NonnegSectionalCurvature n M)
    (hnc : ¬ CompactSpace M) (o : M) :
    ∃ x₀ : M, ∀ x : M, busemannInf (n := n) o x ≤ busemannInf (n := n) o x₀ := by
  have hne : ({x | 0 ≤ busemannInf (n := n) o x} : Set M).Nonempty :=
    ⟨o, by show 0 ≤ busemannInf (n := n) o o; rw [busemannInf_self hnc o]⟩
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_superlevel_busemannInf hK hnc o 0).exists_isMaxOn hne
    (lipschitzWith_busemannInf (n := n) hnc o).continuous.continuousOn
  refine ⟨x₀, fun x ↦ ?_⟩
  by_cases hx : 0 ≤ busemannInf (n := n) o x
  · exact hmax hx
  · push Not at hx
    exact (hx.le).trans hx₀

end Complete

end RicciGeometry
