module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Mollification of Lipschitz functions on a ball (Euclidean step of the cutoff construction, A7)

`exists_contDiff_approx_lip`: let `E` be a finite-dimensional real normed space, `N : E → ℝ` a
nonnegative, absolutely homogeneous function dominated by a multiple of the norm (in the
application, `N` is the Riemannian norm of `T_pM` read in the chart at `p`), and `F` a continuous
function on a ball `B(c, ρ)` with values in `[0,1]` which is `L`-Lipschitz with respect to `N`
(`|F a - F b| ≤ L N(a - b)`). Then for every `ε > 0` there is a `C^∞` function `G : E → ℝ` with,
on the half ball `B(c, ρ/2)`: `G ∈ [0,1]`, `|G - F| ≤ ε` and `|DG(a) v| ≤ L N(v)` for all `v`.

`G` is the convolution of (the extension by zero of) `F` with a normed bump function of small
radius. The Lipschitz constant passes to `G` because convolution with a probability density
commutes with translations; the derivative bound follows from `HasFDerivAt.le_of_lip'`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter Function ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Mollification of a function that is Lipschitz for a homogeneous gauge `N`.** -/
theorem exists_contDiff_approx_lip (N : E → ℝ) (hN0 : ∀ v, 0 ≤ N v)
    (hNs : ∀ (t : ℝ) (v : E), N (t • v) = |t| * N v) {K : ℝ} (hNK : ∀ v, N v ≤ K * ‖v‖)
    {F : E → ℝ} {c : E} {ρ L ε : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L) (hε : 0 < ε)
    (hFc : ContinuousOn F (ball c ρ)) (hF01 : ∀ a ∈ ball c ρ, F a ∈ Icc (0 : ℝ) 1)
    (hFlip : ∀ a ∈ ball c ρ, ∀ b ∈ ball c ρ, |F a - F b| ≤ L * N (a - b)) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ ∀ a ∈ ball c (ρ / 2),
      G a ∈ Icc (0 : ℝ) 1 ∧ |G a - F a| ≤ ε ∧ ∀ v, |fderiv ℝ G a v| ≤ L * N v := by
  borelize E
  set μ : Measure E := Measure.addHaar with hμ
  set F' : E → ℝ := (ball c ρ).indicator F with hF'
  set δ : ℝ := min (ρ / 4) (ε / (L * |K| + 1)) with hδ
  have hLK : 0 < L * |K| + 1 := by positivity
  have hδpos : 0 < δ := lt_min (by positivity) (div_pos hε hLK)
  have hδρ : δ ≤ ρ / 4 := min_le_left _ _
  have hδε : δ ≤ ε / (L * |K| + 1) := min_le_right _ _
  set φ : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδpos, half_lt_self hδpos⟩ with hφ
  have hrOut : φ.rOut = δ := rfl
  have hmeas : AEStronglyMeasurable F' μ :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).2
      (hFc.aestronglyMeasurable measurableSet_ball)
  have hintF : Integrable F' μ := by
    refine (integrable_indicator_iff measurableSet_ball).2 ?_
    refine ⟨hFc.aestronglyMeasurable measurableSet_ball,
      HasFiniteIntegral.restrict_of_bounded (C := 1) (measure_ball_lt_top (μ := μ)) ?_⟩
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun a ha ↦ ?_)
    have h := hF01 a ha
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  have hint : LocallyIntegrable F' μ := hintF.locallyIntegrable
  have hF'eq : ∀ a ∈ ball c ρ, F' a = F a := fun a ha ↦ indicator_of_mem ha F
  set G : E → ℝ := φ.normed μ ⋆[lsmul ℝ ℝ, μ] F' with hG
  have hGs : ContDiff ℝ ∞ G :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hint
  have hex : ConvolutionExists (φ.normed μ) F' (lsmul ℝ ℝ) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed hint
  have hsupp : support (φ.normed μ) ⊆ ball (0 : E) δ := φ.support_normed_eq.subset
  have hball : ∀ a ∈ ball c (ρ / 2), ∀ x ∈ ball a δ, x ∈ ball c ρ := by
    intro a ha x hx
    rw [mem_ball] at ha hx ⊢
    linarith [dist_triangle x a c]
  refine ⟨G, hGs, fun a ha ↦ ⟨?_, ?_, fun v ↦ ?_⟩⟩
  · -- values in `[0,1]`
    have h := dist_convolution_le (μ := μ) (x₀ := a) (z₀ := (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hsupp φ.nonneg_normed φ.integral_normed hmeas fun x hx ↦ by
        have hx' := hball a ha x hx
        rw [hF'eq x hx', Real.dist_eq, abs_le]
        have := hF01 x hx'
        constructor <;> linarith [this.1, this.2]
    rw [Real.dist_eq, abs_le] at h
    constructor <;> linarith [h.1, h.2]
  · -- approximation
    have ha' : a ∈ ball c ρ := hball a ha a (mem_ball_self hδpos)
    have h := dist_convolution_le (μ := μ) (x₀ := a) (z₀ := F a) (ε := L * |K| * δ)
      (by positivity) hsupp φ.nonneg_normed φ.integral_normed hmeas fun x hx ↦ by
        have hx' := hball a ha x hx
        rw [hF'eq x hx', Real.dist_eq]
        refine (hFlip x hx' a ha').trans ?_
        have h1 : N (x - a) ≤ |K| * δ := by
          refine (hNK _).trans ?_
          rw [mem_ball, dist_eq_norm] at hx
          exact (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hx.le (abs_nonneg K))
        calc L * N (x - a) ≤ L * (|K| * δ) := mul_le_mul_of_nonneg_left h1 hL
          _ = L * |K| * δ := by ring
    rw [Real.dist_eq] at h
    refine h.trans ?_
    calc L * |K| * δ ≤ L * |K| * (ε / (L * |K| + 1)) :=
          mul_le_mul_of_nonneg_left hδε (by positivity)
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hLK]
          nlinarith
  · -- derivative bound, through the Lipschitz bound along the line `t ↦ a + t v`
    have hNv := hN0 v
    have hd : HasFDerivAt (fun t : ℝ ↦ G (a + t • v))
        ((fderiv ℝ G a).comp (toSpanSingleton ℝ v)) 0 := by
      have h1 : HasFDerivAt (fun t : ℝ ↦ a + t • v) (toSpanSingleton ℝ v) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a).hasFDerivAt
        simpa using this
      have h2 : HasFDerivAt G (fderiv ℝ G a) (a + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact (hGs.differentiable (by simp) a).hasFDerivAt
      exact h2.comp 0 h1
    have hlip : ∀ᶠ t in 𝓝 (0 : ℝ), ‖G (a + t • v) - G (a + (0 : ℝ) • v)‖ ≤
        L * N v * ‖t - 0‖ := by
      have hpos : 0 < ρ / 4 / (‖v‖ + 1) := by positivity
      filter_upwards [ball_mem_nhds (0 : ℝ) hpos] with t ht
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have htv : ‖t • v‖ < ρ / 4 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := by nlinarith [abs_nonneg t]
          _ < ρ / 4 / (‖v‖ + 1) * (‖v‖ + 1) :=
            mul_lt_mul_of_pos_right ht (by positivity)
          _ = ρ / 4 := by field_simp
      set H : E → ℝ := fun y ↦ F' (y + t • v) - F' y with hH
      have hHmeas : AEStronglyMeasurable H μ := by
        refine AEStronglyMeasurable.sub ?_ hmeas
        exact hmeas.comp_measurePreserving (measurePreserving_add_right μ (t • v))
      have hconv : G (a + t • v) - G a = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] H) a := by
        have hi1 : Integrable (fun s ↦ φ.normed μ s • F' (a + t • v - s)) μ := hex (a + t • v)
        have hi2 : Integrable (fun s ↦ φ.normed μ s • F' (a - s)) μ := hex a
        rw [hG, convolution_lsmul, convolution_lsmul, convolution_lsmul, ← integral_sub hi1 hi2]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        simp only [hH, smul_eq_mul]
        rw [show a - s + t • v = a + t • v - s by abel]
        ring
      have h := dist_convolution_le (μ := μ) (x₀ := a) (z₀ := (0 : ℝ))
        (ε := L * (|t| * N v)) (by positivity) hsupp φ.nonneg_normed φ.integral_normed hHmeas
        fun y hy ↦ by
          have hy1 := hball a ha y hy
          have hy2 : y + t • v ∈ ball c ρ := by
            rw [mem_ball] at ha hy ⊢
            calc dist (y + t • v) c ≤ dist (y + t • v) y + dist y a + dist a c :=
                  dist_triangle4 _ _ _ _
              _ < ρ / 4 + δ + ρ / 2 := by
                  rw [dist_eq_norm, add_sub_cancel_left]
                  linarith
              _ ≤ ρ := by linarith
          simp only [hH, Real.dist_eq, sub_zero]
          rw [hF'eq _ hy1, hF'eq _ hy2]
          refine (hFlip _ hy2 _ hy1).trans (le_of_eq ?_)
          rw [add_sub_cancel_left, hNs]
      rw [zero_smul, add_zero, Real.norm_eq_abs, hconv, sub_zero, Real.norm_eq_abs]
      rw [Real.dist_eq, sub_zero] at h
      calc |(φ.normed μ ⋆[lsmul ℝ ℝ, μ] H) a| ≤ L * (|t| * N v) := h
        _ = L * N v * |t| := by ring
    have hb := hd.le_of_lip' (by positivity) hlip
    have h1 : fderiv ℝ G a v = ((fderiv ℝ G a).comp (toSpanSingleton ℝ v)) 1 := by
      simp
    rw [h1, ← Real.norm_eq_abs]
    calc ‖((fderiv ℝ G a).comp (toSpanSingleton ℝ v)) 1‖
        ≤ ‖(fderiv ℝ G a).comp (toSpanSingleton ℝ v)‖ * ‖(1 : ℝ)‖ := le_opNorm _ _
      _ ≤ L * N v := by rw [norm_one, mul_one]; exact hb

end IntermediateCurvature
