module

public import RicciGeometry.Comparison.CalabiYauAux
public import RicciGeometry.Comparison.LaplacianComparisonDist
public import IntermediateCurvature.Analysis.LipNullSet
public import IntermediateCurvature.Analysis.ChengYauEstimate
public import IntermediateCurvature.Analysis.LipSmoothing2

/-!
# Auxiliary calculus for Theorem 10.1(3) (Abresch–Gromoll volume estimate)

Real profiles (the cutoff `φ = agCut r R ∘ d(p,·)` and the truncation `h(b)` with `b = L - d(q,·)`,
`h(s) = max(s + r, 0) - max(s - r, 0)`, the graph of `h` on p. 55 of the notes) and the a.e. gradient
algebra of the test function `φ · h(b)`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

section Real

/-- The cutoff profile: `1` on `t ≤ r`, `(R - t)/(R - r)` on `r ≤ t ≤ R`, `0` for `t ≥ R`. -/
def agCut (r R t : ℝ) : ℝ := max (min ((R - t) / (R - r)) 1) 0

/-- The truncation profile `h` (as a function of `s = d(q, ·)`, with `b = L - s`):
`max(b + r, 0) - max(b - r, 0)`. -/
def agProfile (r L s : ℝ) : ℝ := max (-s + (L + r)) 0 - max (-s + (L - r)) 0

/-- `h'(b)`: the indicator of `L - r ≤ s < L + r`, as the difference of two indicators. -/
def agInd (r L s : ℝ) : ℝ :=
  (if 0 < -s + (L + r) then (1 : ℝ) else 0) - (if 0 < -s + (L - r) then (1 : ℝ) else 0)

theorem agCut_nonneg (r R t : ℝ) : 0 ≤ agCut r R t := le_max_right _ _

theorem agCut_le_one (r R t : ℝ) : agCut r R t ≤ 1 :=
  max_le ((min_le_right _ _)) zero_le_one

theorem agCut_eq_one {r R t : ℝ} (hrR : r < R) (ht : t ≤ r) : agCut r R t = 1 := by
  have : 1 ≤ (R - t) / (R - r) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  simp [agCut, min_eq_right this]

theorem agCut_eq_zero {r R t : ℝ} (hrR : r < R) (ht : R ≤ t) : agCut r R t = 0 := by
  have : (R - t) / (R - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [agCut, min_le_of_left_le this]

theorem lipschitzWith_agCut {r R : ℝ} (hrR : r < R) :
    LipschitzWith (Real.toNNReal (1 / (R - r))) (agCut r R) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  have hpos : 0 < R - r := by linarith
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  calc |agCut r R s - agCut r R t|
      ≤ |min ((R - s) / (R - r)) 1 - min ((R - t) / (R - r)) 1| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |(R - s) / (R - r) - (R - t) / (R - r)| |(1 : ℝ) - 1| := abs_min_sub_min_le_max _ _ _ _
    _ = 1 / (R - r) * |s - t| := by
        rw [sub_self, abs_zero, ← sub_div, max_eq_left (abs_nonneg _), abs_div, abs_of_pos hpos,
          show R - s - (R - t) = -(s - t) by ring, abs_neg]
        ring

theorem agProfile_nonneg {r : ℝ} (hr : 0 ≤ r) (L s : ℝ) : 0 ≤ agProfile r L s := by
  unfold agProfile
  simp only [sub_nonneg]
  exact max_le_max (by linarith) le_rfl

theorem agProfile_le {r : ℝ} (hr : 0 ≤ r) (L s : ℝ) : agProfile r L s ≤ 2 * r := by
  unfold agProfile
  rcases le_total 0 (-s + (L + r)) with h1 | h1 <;> rcases le_total 0 (-s + (L - r)) with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;> linarith

theorem lipschitzWith_agProfile (r L : ℝ) : LipschitzWith 2 (agProfile r L) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have h1 := abs_max_sub_max_le_abs (-s + (L + r)) (-t + (L + r)) 0
  have h2 := abs_max_sub_max_le_abs (-s + (L - r)) (-t + (L - r)) 0
  have e1 : |(-s + (L + r)) - (-t + (L + r))| = |s - t| := by
    rw [show (-s + (L + r)) - (-t + (L + r)) = -(s - t) by ring, abs_neg]
  have e2 : |(-s + (L - r)) - (-t + (L - r))| = |s - t| := by
    rw [show (-s + (L - r)) - (-t + (L - r)) = -(s - t) by ring, abs_neg]
  unfold agProfile
  calc _ ≤ |max (-s + (L + r)) 0 - max (-t + (L + r)) 0| +
        |max (-s + (L - r)) 0 - max (-t + (L - r)) 0| := by
        rw [show max (-s + (L + r)) 0 - max (-s + (L - r)) 0 -
          (max (-t + (L + r)) 0 - max (-t + (L - r)) 0) =
          (max (-s + (L + r)) 0 - max (-t + (L + r)) 0) -
          (max (-s + (L - r)) 0 - max (-t + (L - r)) 0) by ring]
        exact abs_sub _ _
    _ ≤ 2 * |s - t| := by rw [e1] at h1; rw [e2] at h2; linarith
    _ = _ := by norm_num

theorem lipschitzWith_agMax (c : ℝ) : LipschitzWith 1 (fun s : ℝ ↦ max (-s + c) 0) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  rw [show (-s + c) - (-t + c) = -(s - t) by ring, abs_neg]

theorem agInd_nonneg {r : ℝ} (hr : 0 ≤ r) (L s : ℝ) : 0 ≤ agInd r L s := by
  unfold agInd
  split_ifs with h1 h2 h2 <;> simp
  linarith

theorem agInd_eq_one {r L s : ℝ} (h1 : L - r ≤ s) (h2 : s < L + r) : agInd r L s = 1 := by
  unfold agInd
  have h3 : 0 < -s + (L + r) := by linarith
  have h4 : ¬ 0 < -s + (L - r) := by linarith
  simp [h3, h4]

end Real

section Calculus

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The a.e. gradient algebra of the test function `φ · h(b)`: with `d = d(q, ·)`,
`⟨∇d, ∇(φ h)⟩ = h ⟨∇d, ∇φ⟩ - φ h'(b)` a.e. (`|∇d| = 1` a.e.). -/
theorem ag_ae_inner (hμ : IsRiemannianVolume (m + 1) M μ) (q : M) (r L : ℝ) {φ : M → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) :
    ∀ᵐ x ∂μ, ⟪rgrad (E := 𝔼 (m + 1)) (distFn q) x,
        rgrad (E := 𝔼 (m + 1)) (fun y ↦ φ y * agProfile r L (distFn q y)) x⟫ =
      agProfile r L (distFn q x) * ⟪rgrad (E := 𝔼 (m + 1)) (distFn q) x,
        rgrad (E := 𝔼 (m + 1)) φ x⟫ - φ x * agInd r L (distFn q x) := by
  have hd : LipschitzWith 1 (distFn q) := lipschitzWith_distFn q
  have hm1 : ∀ c : ℝ, LipschitzWith 1 (fun z ↦ max (-distFn q z + c) 0) := fun c ↦ by
    have h := (lipschitzWith_agMax c).comp hd
    rw [mul_one] at h
    exact h
  have hg : LipschitzWith 2 (fun z ↦ agProfile r L (distFn q z)) := by
    have h := (lipschitzWith_agProfile r L).comp hd
    rw [mul_one] at h
    exact h
  have hcont : ∀ c : ℝ, Continuous (fun z ↦ -distFn q z + c) := fun c ↦
    ((continuous_distFn q).neg).add continuous_const
  filter_upwards [ae_mdifferentiableAt_of_lipschitzWith hμ hd,
    ae_mdifferentiableAt_of_lipschitzWith hμ hφ,
    ae_mdifferentiableAt_of_lipschitzWith hμ (hm1 (L + r)),
    ae_mdifferentiableAt_of_lipschitzWith hμ (hm1 (L - r)),
    ae_mdifferentiableAt_of_lipschitzWith hμ hg, ae_norm_rgrad_distFn (Nat.succ_pos m) hμ q,
    ae_rgrad_posPart hμ (hcont (L + r)), ae_rgrad_posPart hμ (hcont (L - r))]
    with x hxd hxφ hx1 hx2 hxg hnorm hp1 hp2
  have hneg : ∀ c : ℝ, rgrad (E := 𝔼 (m + 1)) (fun z ↦ -distFn q z + c) x =
      -rgrad (E := 𝔼 (m + 1)) (distFn q) x := fun c ↦ by
    rw [rgrad_add_const (u := fun z ↦ -distFn q z) c hxd.neg]; exact rgrad_neg
  have hsub : rgrad (E := 𝔼 (m + 1)) (fun y ↦ agProfile r L (distFn q y)) x =
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ max (-distFn q z + (L + r)) 0) x -
        rgrad (E := 𝔼 (m + 1)) (fun z ↦ max (-distFn q z + (L - r)) 0) x :=
    PDE.rgrad_sub (E := 𝔼 (m + 1)) hx1 hx2
  rw [rgrad_mul hxφ hxg, hsub, hp1, hp2, hneg, hneg]
  have hsq : ⟪rgrad (E := 𝔼 (m + 1)) (distFn q) x, rgrad (E := 𝔼 (m + 1)) (distFn q) x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm]; norm_num
  unfold agInd
  split_ifs <;> simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_zero_right,
    real_inner_smul_right, hsq, sub_zero, zero_sub, smul_zero] <;> ring

/-- `‖∇φ‖ ≤ K` a.e., and `∇φ = 0` a.e. where `φ = agCut r R ∘ d(p, ·)` is constant:
`‖∇φ‖ ≤ K · 1_{r < d(p,·) < R}` a.e. -/
theorem ag_ae_norm_rgrad_cut (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r R : ℝ} (hrR : r < R) :
    ∀ᵐ x ∂μ, ‖rgrad (E := 𝔼 (m + 1)) (fun y ↦ agCut r R (distFn p y)) x‖ ≤
      (1 / (R - r)) * {y : M | r < distFn p y ∧ distFn p y < R}.indicator (fun _ ↦ (1 : ℝ)) x := by
  have hφ : LipschitzWith (Real.toNNReal (1 / (R - r))) (fun y ↦ agCut r R (distFn p y)) := by
    have h := (lipschitzWith_agCut hrR).comp (lipschitzWith_distFn p)
    rw [mul_one] at h
    exact h
  have hc : Continuous (fun y ↦ agCut r R (distFn p y)) := hφ.continuous
  have hK : 0 ≤ 1 / (R - r) := by have : 0 < R - r := by linarith
                                  positivity
  filter_upwards [ae_rgrad_eq_zero_of_eq_zero hμ hc,
    ae_rgrad_eq_zero_of_eq_zero hμ
      (show Continuous (fun y ↦ agCut r R (distFn p y) - 1) from hc.sub continuous_const),
    ae_mdifferentiableAt_of_lipschitzWith hμ hφ] with x h0 h1 hx
  by_cases hA : x ∈ {y : M | r < distFn p y ∧ distFn p y < R}
  · rw [Set.indicator_of_mem hA, mul_one]
    have := norm_rgrad_le_of_lipschitzWith (E := 𝔼 (m + 1)) hφ x
    rwa [Real.coe_toNNReal _ hK] at this
  · rw [Set.indicator_of_notMem hA, mul_zero]
    simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at hA
    rcases hA with h | h
    · have e : agCut r R (distFn p x) = 1 := agCut_eq_one hrR h
      have := h1 (by simp [e])
      rw [rgrad_sub_const 1 hx] at this
      rw [this]; simp
    · have e : agCut r R (distFn p x) = 0 := agCut_eq_zero hrR h
      rw [h0 e]; simp

end Calculus

end RicciGeometry
