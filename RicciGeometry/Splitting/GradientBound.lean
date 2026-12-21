module

public import RicciGeometry.Splitting.SplittingMap
public import IntermediateCurvature.Analysis.ChengYauCalculus
public import IntermediateCurvature.Analysis.ChengYauEstimate
public import IntermediateCurvature.Analysis.CurvatureIdentity
public import IntermediateCurvature.Analysis.ChengYauPoisson
public import RicciGeometry.Analysis.Poincare

/-!
# Remark 16.15 (gradient bound), CONDITIONAL on a mean-value inequality

Lecture notes, Remark 16.15 (p. 99): *if `u` satisfies (i), (iii) and (iv) of Definition 16.14 at
scale `r` and `Ric ≥ -ε r⁻²`, then `sup_{B_r(p)} |∇u| ≤ C ⟹ sup_{B_{r/2}(p)} |∇u| ≤ 1 + Ψ(ε | n, C)`*
(reading: per component; `Ψ` in `ε`–`δ` form).

**This file does not prove Remark 16.15 unconditionally.** The notes sketch a heat-kernel proof;
the alternative is Moser iteration, i.e. the *local maximum principle* (mean-value
inequality) for nonnegative subsolutions, which needs a local Sobolev inequality not available in
the sources. That analytic input is isolated as the hypothesis-shaped Prop
`MeanValueSubsolInput Cmv` (a true statement: Li–Schoen, Saloff-Coste; Moser's iteration from
doubling and the Poincaré inequality), and Remark 16.15 is proved from it:

* `gradient_bound_of_meanValueSubsolInput` (**CONDITIONAL** on `MeanValueSubsolInput`).

Proof (Moser route): with `F = |∇u_i|²`, the Bochner inequality and `Δu_i = 0` give
`ΔF ≥ -2ε r⁻² F ≥ -A`, `A = 2εC²/r²`; the smooth convex majorant `φ_t(s) = (s + √(s² + t²))/2`
of `s₊` (`0 ≤ φ_t' ≤ 1`, `φ_t'' ≥ 0`, `φ_t(s) ≤ |s| + t/2`) gives `g = φ_t(F - 1) ≥ 0` with
`Δg ≥ -A`; the mean-value inequality and clause (iii) (diagonal) give, on `B_{r/2}`,
`F - 1 ≤ g ≤ Cmv (ε + t/2 + A r²)`; take `t = ε`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- INPUT (not proved here): the **mean-value inequality for nonnegative subsolutions** (local
maximum principle) on balls with `Ric ≥ -r⁻²`, constant `Cmv n`: if `f ≥ 0` is `C²` on `B_r(p)`
with `Δf ≥ -A` (`A ≥ 0`), then for `y ∈ B_{r/2}(p)`,
`f(y) Vol(B_r(p)) ≤ Cmv n (∫_{B_r(p)} f + A r² Vol(B_r(p)))` (lower Lebesgue integral). -/
def MeanValueSubsolInput (Cmv : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    (μ : Measure M), IsRiemannianVolume n M μ →
    ∀ (p : M) (r : ℝ), 0 < r → RicciGE n M (-(1 / r ^ 2)) →
    ∀ (f : M → ℝ) (A : ℝ), 0 ≤ A →
      (∀ y ∈ eball p (ENNReal.ofReal r), ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 f y) →
      (∀ y ∈ eball p (ENNReal.ofReal r), 0 ≤ f y) →
      (∀ y ∈ eball p (ENNReal.ofReal r), -A ≤ rlap (𝔼 n) f y) →
      ∀ y ∈ eball p (ENNReal.ofReal (r / 2)),
        ENNReal.ofReal (f y) * μ (eball p (ENNReal.ofReal r)) ≤
          ENNReal.ofReal (Cmv n) * (∫⁻ z in eball p (ENNReal.ofReal r), ENNReal.ofReal (f z) ∂μ +
            ENNReal.ofReal (A * r ^ 2) * μ (eball p (ENNReal.ofReal r)))

/-! ### The smooth majorant of the positive part -/

/-- `φ_t(s) = (s + √(s² + t²)) / 2`, a smooth convex majorant of `s₊`. -/
def posPartSmooth (t s : ℝ) : ℝ := (s + √(s ^ 2 + t ^ 2)) / 2

theorem hasDerivAt_sqrt_sq_add {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun s ↦ √(s ^ 2 + t ^ 2)) (s / √(s ^ 2 + t ^ 2)) s := by
  have hq : 0 < s ^ 2 + t ^ 2 := by positivity
  have h := ((hasDerivAt_pow 2 s).add_const (t ^ 2)).sqrt hq.ne'
  convert h using 1
  have hs : 0 < √(s ^ 2 + t ^ 2) := Real.sqrt_pos.2 hq
  field_simp
  norm_num
  ring

theorem hasDerivAt_posPartSmooth {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (posPartSmooth t) ((1 + s / √(s ^ 2 + t ^ 2)) / 2) s :=
  ((hasDerivAt_id s).add (hasDerivAt_sqrt_sq_add ht s)).div_const 2

theorem deriv_posPartSmooth {t : ℝ} (ht : 0 < t) :
    deriv (posPartSmooth t) = fun s ↦ (1 + s / √(s ^ 2 + t ^ 2)) / 2 :=
  funext fun s ↦ (hasDerivAt_posPartSmooth ht s).deriv

theorem abs_div_sqrt_le_one {t : ℝ} (s : ℝ) : |s / √(s ^ 2 + t ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (s ^ 2 + t ^ 2)) with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_one h]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg t])

theorem deriv_deriv_posPartSmooth_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ) :
    0 ≤ deriv (deriv (posPartSmooth t)) s := by
  have hq : 0 < s ^ 2 + t ^ 2 := by positivity
  have hs : 0 < √(s ^ 2 + t ^ 2) := Real.sqrt_pos.2 hq
  have h := (((hasDerivAt_id s).div (hasDerivAt_sqrt_sq_add ht s) hs.ne').const_add 1).div_const 2
  rw [deriv_posPartSmooth ht]
  have h' : HasDerivAt (fun s ↦ (1 + s / √(s ^ 2 + t ^ 2)) / 2)
      ((1 * √(s ^ 2 + t ^ 2) - id s * (s / √(s ^ 2 + t ^ 2))) / √(s ^ 2 + t ^ 2) ^ 2 / 2) s := h
  rw [h'.deriv]
  have hsq : (√(s ^ 2 + t ^ 2)) ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt hq.le
  have key : 0 ≤ 1 * √(s ^ 2 + t ^ 2) - id s * (s / √(s ^ 2 + t ^ 2)) := by
    simp only [id, one_mul]
    rw [mul_div_assoc', sub_nonneg, div_le_iff₀ hs, ← sq, ← sq, hsq]
    nlinarith
  positivity

theorem contDiff_posPartSmooth {t : ℝ} (ht : 0 < t) : ContDiff ℝ 2 (posPartSmooth t) := by
  unfold posPartSmooth
  exact (contDiff_id.add (((contDiff_id.pow 2).add contDiff_const).sqrt
    fun s ↦ (by positivity : (0 : ℝ) < id s ^ 2 + t ^ 2).ne')).div_const 2

theorem le_posPartSmooth (t s : ℝ) : s ≤ posPartSmooth t s := by
  unfold posPartSmooth
  have : s ≤ √(s ^ 2 + t ^ 2) :=
    (le_abs_self s).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg t]))
  linarith

theorem posPartSmooth_nonneg (t s : ℝ) : 0 ≤ posPartSmooth t s := by
  unfold posPartSmooth
  have : -s ≤ √(s ^ 2 + t ^ 2) :=
    (neg_le_abs s).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg t]))
  linarith

theorem posPartSmooth_le {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : posPartSmooth t s ≤ |s| + t / 2 := by
  unfold posPartSmooth
  have h : √(s ^ 2 + t ^ 2) ≤ |s| + t := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs s, abs_nonneg s]
  have := le_abs_self s
  linarith

/-! ### Remark 16.15 from the mean-value inequality -/

/-- **Remark 16.15, CONDITIONAL on `MeanValueSubsolInput`** (lecture notes, p. 99; reading:
per component, `Ψ` in `ε`–`δ` form): for every `n`, `C` and `η > 0` there is `ε₀ > 0` such that
for `0 < ε ≤ ε₀`, if `Ric ≥ -ε r⁻²`, `u` satisfies the smoothness clause and (i), (iii), (iv) of
Definition 16.14 at `(k, ε, r, p)` and `|∇u_i| ≤ C` on `B_r(p)`, then `|∇u_i| ≤ 1 + η` on
`B_{r/2}(p)`. -/
theorem gradient_bound_of_meanValueSubsolInput {Cmv : ℕ → ℝ}
    (hmv : MeanValueSubsolInput.{u} Cmv) (n : ℕ) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M), IsRiemannianVolume n M μ →
        ∀ r : ℝ, 0 < r → RicciGE n M (-(ε / r ^ 2)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ),
          (∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u i) (eball p (ENNReal.ofReal r))) →
          (∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), rlap (𝔼 n) (u i) y = 0) →
          (∀ i j, ∫⁻ y in eball p (ENNReal.ofReal r),
              ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
                if i = j then 1 else 0| ∂μ ≤
              ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r))) →
          (∀ i, ENNReal.ofReal (r ^ 2) * ∫⁻ y in eball p (ENNReal.ofReal r),
              ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ ≤
              ENNReal.ofReal ε * μ (eball p (ENNReal.ofReal r))) →
          (∀ i, ∀ y ∈ eball p (ENNReal.ofReal r), ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ C) →
          ∀ i, ∀ y ∈ eball p (ENNReal.ofReal (r / 2)), ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ 1 + η := by
  set K : ℝ := max (Cmv n) 1 with hKdef
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set D : ℝ := K * (2 + 2 * C ^ 2) with hDdef
  have hD : 0 < D := by positivity
  refine ⟨min 1 (η / D), lt_min one_pos (div_pos hη hD), ?_⟩
  intro ε hε hε0 M _ _ _ _ _ _ _ _ _ μ hμ r hr hRic k p u hsm harm hgram _ hC i y hy
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have hεD : ε * D ≤ η := by
    have := hε0.trans (min_le_right _ _)
    rwa [le_div_iff₀ hD] at this
  -- dimension `0`: gradients vanish
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hv : (rgrad (E := 𝔼 0) (u i) y : 𝔼 0) = 0 := PiLp.ext fun j ↦ j.elim0
    have h0 : ‖rgrad (E := 𝔼 0) (u i) y‖ = 0 := by rw [norm_eq_zero]; exact hv
    rw [h0]; linarith
  set B := eball p (ENNReal.ofReal r) with hBdef
  have hyB : y ∈ B := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hy
  have hBo : IsOpen B := isOpen_eball
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC i y hyB)
  -- the function `F = |∇u_i|²` and its Laplacian
  set F : M → ℝ := fun z ↦ ⟪rgrad (E := 𝔼 n) (u i) z, rgrad (E := 𝔼 n) (u i) z⟫ with hFdef
  set A : ℝ := 2 * ε * C ^ 2 / r ^ 2 with hAdef
  have hA : 0 ≤ A := by positivity
  have hu3 : ∀ z ∈ B, ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 3 (u i) z := fun z hz ↦
    ((hsm i).contMDiffAt (hBo.mem_nhds hz)).of_le (by simp)
  have hF2 : ∀ z ∈ B, ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 F z := fun z hz ↦ by
    have hR := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) (hu3 z hz)
    exact contMDiffAt_inner_two hR hR
  have hΔF : ∀ z ∈ B, -A ≤ rlap (𝔼 n) F z := by
    intro z hz
    have hb := rlap_inner_rgrad_self_ge hn hRic (hu3 z hz)
    have hΔ0 : rlap (𝔼 n) (u i) =ᶠ[𝓝 z] fun _ ↦ 0 :=
      eventuallyEq_of_mem (hBo.mem_nhds hz) fun w hw ↦ harm i w hw
    have hgΔ : rgrad (E := 𝔼 n) (rlap (𝔼 n) (u i)) z = 0 := by
      rw [rgrad_congr hΔ0, rgrad_const]
    rw [harm i z hz, hgΔ, inner_zero_right] at hb
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    have hg2 : ‖rgrad (E := 𝔼 n) (u i) z‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hC i z hz) 2
    have hεr : 0 ≤ ε / r ^ 2 := by positivity
    have : 2 * (-(ε / r ^ 2)) * ‖rgrad (E := 𝔼 n) (u i) z‖ ^ 2 ≥ -A := by
      rw [hAdef]
      have := mul_le_mul_of_nonneg_left hg2 hεr
      have e : 2 * ε * C ^ 2 / r ^ 2 = 2 * (ε / r ^ 2 * C ^ 2) := by ring
      rw [e]; nlinarith
    have e0 : 2 / (n : ℝ) * 0 ^ 2 = 0 := by ring
    rw [e0] at hb
    linarith
  -- the smoothed positive part `g = φ_ε(F - 1)`
  set g : M → ℝ := fun z ↦ posPartSmooth ε (F z - 1) with hgdef
  have hg2 : ∀ z ∈ B, ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 g z := fun z hz ↦
    (contDiff_posPartSmooth hε).contDiffAt.comp_contMDiffAt ((hF2 z hz).sub contMDiffAt_const)
  have hΔg : ∀ z ∈ B, -A ≤ rlap (𝔼 n) g z := by
    intro z hz
    have hc := rlap_comp (E := 𝔼 n) (h := posPartSmooth ε) (g := fun z ↦ F z - 1) (x := z)
      (contDiff_posPartSmooth hε).contDiffAt ((hF2 z hz).sub contMDiffAt_const)
    have hsub : rlap (𝔼 n) (fun z ↦ F z - 1) z = rlap (𝔼 n) F z := by
      have := rlap_add_const_of_contMDiffAt (-1) (hF2 z hz)
      simpa [sub_eq_add_neg] using this
    change -A ≤ rlap (𝔼 n) (fun z ↦ posPartSmooth ε (F z - 1)) z
    rw [hc, hsub]
    have h1 : deriv (posPartSmooth ε) (F z - 1) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [deriv_posPartSmooth hε]
      have := abs_le.1 (abs_div_sqrt_le_one (t := ε) (F z - 1))
      constructor <;> linarith [this.1, this.2]
    have h2 := deriv_deriv_posPartSmooth_nonneg hε (F z - 1)
    have h3 : 0 ≤ ⟪rgrad (E := 𝔼 n) (fun z ↦ F z - 1) z, rgrad (E := 𝔼 n) (fun z ↦ F z - 1) z⟫ :=
      real_inner_self_nonneg
    have h4 := hΔF z hz
    have h5 : -A ≤ deriv (posPartSmooth ε) (F z - 1) * rlap (𝔼 n) F z := by
      rcases le_or_gt 0 (rlap (𝔼 n) F z) with h6 | h6
      · nlinarith [h1.1]
      · nlinarith [h1.1, h1.2]
    nlinarith [mul_nonneg h2 h3]
  -- the mean-value inequality
  have hRic1 : RicciGE n M (-(1 / r ^ 2)) := by
    have hle : -(1 / r ^ 2) ≤ -(ε / r ^ 2) := by
      have : ε / r ^ 2 ≤ 1 / r ^ 2 := by gcongr
      linarith
    exact fun x e w ↦ le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hRic x e w)
  have hmvy := hmv n M μ hμ p r hr hRic1 g A hA hg2 (fun z _ ↦ posPartSmooth_nonneg _ _) hΔg y hy
  -- the integral of `g`
  have hint : ∫⁻ z in B, ENNReal.ofReal (g z) ∂μ ≤ ENNReal.ofReal (ε + ε / 2) * μ B := by
    have hpt : ∀ z, ENNReal.ofReal (g z) ≤
        ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) z, rgrad (E := 𝔼 n) (u i) z⟫ -
          if i = i then 1 else 0| + ENNReal.ofReal (ε / 2) := by
      intro z
      rw [ite_eq_left rfl, ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (posPartSmooth_le hε.le _)
    calc ∫⁻ z in B, ENNReal.ofReal (g z) ∂μ
        ≤ ∫⁻ z in B, (ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) z, rgrad (E := 𝔼 n) (u i) z⟫ -
          if i = i then 1 else 0| + ENNReal.ofReal (ε / 2)) ∂μ := lintegral_mono hpt
      _ = ∫⁻ z in B, ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) z,
            rgrad (E := 𝔼 n) (u i) z⟫ - if i = i then 1 else 0| ∂μ +
            ENNReal.ofReal (ε / 2) * μ B := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ ENNReal.ofReal ε * μ B + ENNReal.ofReal (ε / 2) * μ B := by gcongr; exact hgram i i
      _ = ENNReal.ofReal (ε + ε / 2) * μ B := by
          rw [← add_mul, ← ENNReal.ofReal_add hε.le (by positivity)]
  -- finiteness and positivity of `Vol(B)`
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hpos : μ B ≠ 0 := (measure_eball_pos hμ p hr).ne'
  have htop : μ B ≠ ⊤ := ((measure_mono eball_subset_closedEBall).trans_lt
    (isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top).measure_lt_top).ne
  have hAr : A * r ^ 2 = 2 * ε * C ^ 2 := by rw [hAdef]; field_simp
  have hbound : ENNReal.ofReal (g y) * μ B ≤
      ENNReal.ofReal (K * (ε + ε / 2 + 2 * ε * C ^ 2)) * μ B := by
    refine hmvy.trans ?_
    rw [hAr]
    calc ENNReal.ofReal (Cmv n) * (∫⁻ z in B, ENNReal.ofReal (g z) ∂μ +
          ENNReal.ofReal (2 * ε * C ^ 2) * μ B)
        ≤ ENNReal.ofReal K * (ENNReal.ofReal (ε + ε / 2) * μ B +
          ENNReal.ofReal (2 * ε * C ^ 2) * μ B) := by
          gcongr
          exact le_max_left _ _
      _ = ENNReal.ofReal (K * (ε + ε / 2 + 2 * ε * C ^ 2)) * μ B := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul hK.le]
  have hgy : g y ≤ K * (ε + ε / 2 + 2 * ε * C ^ 2) := by
    have h := (ENNReal.mul_le_mul_iff_left hpos htop).1 hbound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have hFy : F y - 1 ≤ g y := le_posPartSmooth _ _
  have hFn : F y = ‖rgrad (E := 𝔼 n) (u i) y‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hfin : ‖rgrad (E := 𝔼 n) (u i) y‖ ^ 2 ≤ 1 + η := by
    have : K * (ε + ε / 2 + 2 * ε * C ^ 2) ≤ ε * D := by
      rw [hDdef]; nlinarith [mul_nonneg hK.le (mul_nonneg hε.le (sq_nonneg C))]
    linarith
  nlinarith [norm_nonneg (rgrad (E := 𝔼 n) (u i) y)]

end RicciGeometry
