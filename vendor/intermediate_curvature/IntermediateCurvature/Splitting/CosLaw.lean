module

public import IntermediateCurvature.Analysis.GradFlow
public import IntermediateCurvature.Analysis.HessGeodesic
public import IntermediateCurvature.PDE.Sobolev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The pointwise cosine law along gradient flow lines

Let `Φ` be the gradient flow of a smooth
function `w` on a complete connected Riemannian manifold. For `x, y` and `S ≥ 0`, with
`z_s = Φ_s y`,

`|d(x, z_S)² - d(x, y)² - 2 S (w y - w x) - S²|
  ≤ 2 ∫_0^S (d(x, z_s) F_{|Hess w|}(x, z_s) + ∫_0^s ||∇w|² - 1|(z_τ) dτ) ds`,

provided `d_x` is differentiable at `z_s` for a.e. `s ∈ [0, S]`.

Proof: `g(s) = d(x, z_s)²/2 - s (w y - w x) - s²/2` is Lipschitz on `[0, S]` (the speed `|∇w|`
is bounded on the compact trajectory), hence absolutely continuous, so
`|g S - g 0| ≤ ∫_0^S |g'|`. Where `d_x` is differentiable at `z_s`,
`g'(s) = (d ⟪∇d_x, ∇w⟫(z_s) - (w z_s - w x)) + (w z_s - w y - s)`; the first term is bounded by
`abs_inner_rgrad_distFn_sub_le` and the second by `∫_0^s ||∇w|² - 1|`.

* `ofReal_abs_sub_le_lintegral_of_ae`: FTC bound for absolutely continuous functions in `ℝ≥0∞`;
* `IsFlow.lipschitzOnWith_distFn_comp`: `s ↦ d(x, Φ_s y)` is Lipschitz on `[0, S]`;
* `IsGradFlow.ofReal_abs_sub_sub_le`: `|w(Φ_s y) - w y - s| ≤ ∫_0^s ||∇w|² - 1|`;
* **`abs_cosLaw_sub_le`**.

The bound is stated in `ℝ≥0∞` (with
`segmentIntegral`, `lintegral`), which needs no integrability.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

/-- **FTC bound for absolutely continuous functions**: if `g` is absolutely continuous on
`[0, S]` and `|g'| ≤ B` a.e. on `[0, S]`, then `|g S - g 0| ≤ ∫_0^S B`. -/
theorem ofReal_abs_sub_le_lintegral_of_ae {g : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hg : AbsolutelyContinuousOnInterval g 0 S) {B : ℝ → ℝ≥0∞}
    (hB : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), ENNReal.ofReal |deriv g s| ≤ B s) :
    ENNReal.ofReal |g S - g 0| ≤ ∫⁻ s in Icc 0 S, B s := by
  have hint := hg.intervalIntegrable_deriv
  rw [← hg.integral_deriv_eq_sub]
  have hI : IntegrableOn (fun s ↦ |deriv g s|) (Ioc 0 S) := (hint.1).norm
  calc ENNReal.ofReal |∫ s in (0 : ℝ)..S, deriv g s|
      ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..S, |deriv g s|) :=
        ENNReal.ofReal_le_ofReal (intervalIntegral.abs_integral_le_integral_abs hS)
    _ = ∫⁻ s in Ioc 0 S, ENNReal.ofReal |deriv g s| := by
        rw [intervalIntegral.integral_of_le hS,
          ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun s ↦ abs_nonneg _)]
    _ = ∫⁻ s in Icc 0 S, ENNReal.ofReal |deriv g s| :=
        setLIntegral_congr Ioc_ae_eq_Icc
    _ ≤ ∫⁻ s in Icc 0 S, B s := lintegral_mono_ae hB

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  {w : M → ℝ} {Φ : ℝ → M → M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- Along the gradient flow, `|w(Φ_s y) - w y - s| ≤ ∫_0^s ||∇w|² - 1|(Φ_τ y) dτ`. -/
theorem IsGradFlow.ofReal_abs_sub_sub_le (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w)
    (y : M) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal |w (Φ s y) - w y - s| ≤
      ∫⁻ τ in Icc 0 s, ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ τ y)‖ ^ 2 - 1| := by
  have hd : ∀ τ, HasDerivAt (fun r ↦ w (Φ r y) - r)
      (‖rgrad (E := 𝔼 n) w (Φ τ y)‖ ^ 2 - 1) τ := fun τ ↦ by
    have h := hΦ.hasDerivAt_comp (f := w) (t := τ) (x := y) ((hw _).mdifferentiableAt (by simp))
    rw [real_inner_self_eq_norm_sq] at h
    exact h.sub (hasDerivAt_id' τ)
  have hc : ContinuousOn (fun r ↦ w (Φ r y) - r) (Icc 0 s) := fun τ _ ↦
    (hd τ).continuousAt.continuousWithinAt
  have h1 := ofReal_sub_le_lintegral hs hc (fun τ _ ↦ hd τ)
    (g := fun τ ↦ ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ τ y)‖ ^ 2 - 1|)
    fun τ _ ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)
  have h2 := ofReal_sub_le_lintegral (f := fun r ↦ -(w (Φ r y) - r)) hs hc.neg
    (fun τ _ ↦ (hd τ).neg)
    (g := fun τ ↦ ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ τ y)‖ ^ 2 - 1|)
    fun τ _ ↦ ENNReal.ofReal_le_ofReal (neg_le_abs _)
  rw [hΦ.zero] at h1 h2
  refine ofReal_abs_le_of_le ?_ ?_
  · refine le_trans (le_of_eq ?_) h1; congr 1; ring
  · refine le_trans (le_of_eq ?_) h2; congr 1; ring

/-- `s ↦ d(x, Φ_s y)` is Lipschitz on `[0, S]` (the speed is bounded on the compact
trajectory). -/
theorem IsGradFlow.exists_lipschitzOnWith_distFn_comp [ConnectedSpace M]
    (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) (x y : M) (S : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun s ↦ distFn x (Φ s y)) (Icc 0 S) := by
  set T := (fun s ↦ Φ s y) '' Icc 0 S with hT
  have hTc : IsCompact T := isCompact_Icc.image (hΦ.contMDiff_curve y).continuous
  have hcont : Continuous fun z ↦ ‖rgrad (E := 𝔼 n) w z‖ :=
    (Real.continuous_sqrt.comp (PDE.continuous_inner_rgrad hw hw)).congr fun z ↦
      (norm_eq_sqrt_real_inner (rgrad (E := 𝔼 n) w z)).symm
  obtain ⟨C, hC⟩ := hTc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨(max C 0).toNNReal, ?_⟩
  have key : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, s ≤ t →
      edist (Φ s y) (Φ t y) ≤ ENNReal.ofReal (max C 0 * (t - s)) := by
    intro s hs t ht hst
    have h := hΦ.edist_le_of_mapsTo (U := T) (K := max C 0) (x := Φ s y) (T := t - s)
      (fun z hz ↦ (by simpa using hC z hz : ‖rgrad (E := 𝔼 n) w z‖ ≤ C).trans (le_max_left _ _))
      (sub_nonneg.2 hst) fun r hr ↦ by
        rw [← hΦ.add]
        exact ⟨r + s, ⟨by linarith [hr.1, hs.1], by linarith [hr.2, ht.2]⟩, rfl⟩
    rw [← hΦ.add, sub_add_cancel, edist_comm] at h
    exact h
  intro s hs t ht
  show edist (distFn x (Φ s y)) (distFn x (Φ t y)) ≤ _
  have hd : edist (distFn x (Φ s y)) (distFn x (Φ t y)) ≤ edist (Φ s y) (Φ t y) := by
    simpa using (lipschitzWith_distFn x).edist_le_mul (Φ s y) (Φ t y)
  refine hd.trans ?_
  rw [edist_dist s t, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _
    (le_max_right _ _), ← ENNReal.ofReal_mul (le_max_right _ _)]
  rcases le_total s t with hst | hst
  · rw [abs_of_nonpos (by linarith), neg_sub]; exact key s hs t ht hst
  · rw [abs_of_nonneg (by linarith), edist_comm]; exact key t ht s hs hst

variable [CompleteSpace M] [ConnectedSpace M]

/-- **The pointwise cosine law along a gradient flow line** (Q1). -/
theorem abs_cosLaw_sub_le (hw : CMDiff ∞ w) (hΦ : IsGradFlow (n := n) w Φ) {x y : M} {S : ℝ}
    (hS : 0 ≤ S)
    (hdiff : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), MDiffAt (distFn x) (Φ s y)) :
    ENNReal.ofReal |(edist x (Φ S y)).toReal ^ 2 - (edist x y).toReal ^ 2 -
        2 * S * (w y - w x) - S ^ 2| ≤
      2 * ∫⁻ s in Icc (0 : ℝ) S,
        (ENNReal.ofReal (edist x (Φ s y)).toReal *
            segmentIntegral (hessNormE (𝔼 n) w) x (Φ s y) +
          ∫⁻ τ in Icc (0 : ℝ) s, ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ τ y)‖ ^ 2 - 1|) := by
  set c := w y - w x with hc
  set h : ℝ → ℝ := fun s ↦ distFn x (Φ s y) with hh
  set g : ℝ → ℝ := fun s ↦ 1 / 2 * (h s * h s) - (s * c + 1 / 2 * (s * s)) with hg
  -- absolute continuity
  obtain ⟨K, hK⟩ := hΦ.exists_lipschitzOnWith_distFn_comp hw x y S
  have hhac : AbsolutelyContinuousOnInterval h 0 S :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hS])
  have hpac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s * c + 1 / 2 * (s * s)) 0 S :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hgac : AbsolutelyContinuousOnInterval g 0 S :=
    ((hhac.mul hhac).const_mul (1 / 2)).sub hpac
  -- derivative bound
  have hB : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), ENNReal.ofReal |deriv g s| ≤
      ENNReal.ofReal (edist x (Φ s y)).toReal * segmentIntegral (hessNormE (𝔼 n) w) x (Φ s y) +
        ∫⁻ τ in Icc (0 : ℝ) s, ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ τ y)‖ ^ 2 - 1| := by
    filter_upwards [hdiff, ae_restrict_mem measurableSet_Icc] with s hs hsI
    set z := Φ s y with hz
    set a := ⟪rgrad (E := 𝔼 n) (distFn x) z, rgrad (E := 𝔼 n) w z⟫ with ha
    have hh' : HasDerivAt h a s := hΦ.hasDerivAt_comp hs
    have hg' : HasDerivAt g (h s * a - c - s) s := by
      have := ((hh'.mul hh').const_mul (1 / 2)).sub
        (((hasDerivAt_id' s).mul_const c).add (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).const_mul
          (1 / 2)))
      exact this.congr_deriv (by ring)
    rw [hg'.deriv]
    have hsplit : h s * a - c - s = (h s * a - (w z - w x)) + (w z - w y - s) := by
      rw [hc]; ring
    have H1 := abs_inner_rgrad_distFn_sub_le (E := 𝔼 n) isOpen_univ hw.contMDiffOn
      (x := x) (z := z) hs fun _ _ _ _ ↦ mem_univ _
    have H2 := hΦ.ofReal_abs_sub_sub_le hw y hsI.1
    calc ENNReal.ofReal |h s * a - c - s|
        ≤ ENNReal.ofReal (|h s * a - (w z - w x)| + |w z - w y - s|) := by
          rw [hsplit]; exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = ENNReal.ofReal |h s * a - (w z - w x)| + ENNReal.ofReal |w z - w y - s| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := add_le_add H1 H2
  have hmain := ofReal_abs_sub_le_lintegral_of_ae hS hgac hB
  have hid : (edist x (Φ S y)).toReal ^ 2 - (edist x y).toReal ^ 2 - 2 * S * c - S ^ 2 =
      2 * (g S - g 0) := by
    simp only [hg, hh, distFn, hΦ.zero]; ring
  rw [hid, abs_mul, abs_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  gcongr

end IntermediateCurvature
