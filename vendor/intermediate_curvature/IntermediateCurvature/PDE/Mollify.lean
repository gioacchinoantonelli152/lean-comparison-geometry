module

public import IntermediateCurvature.PDE.DiffQuot
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mollification and `H¹` test functions

`mollify n f = ρ_n ⋆ f` with `ρ_n` the normalised bump of radii `1/(n+2) < 1/(n+1)`.

* `eLpNorm_mollify_le` (Young in `L²`): `‖ρ_n ⋆ f‖₂ ≤ ‖f‖₂` for `f ∈ L²` with compact support
  (duality: `∫ (ρ ⋆ f) φ = ∫ ρ(t) ∫ f(x - t) φ(x) dx dt`, Cauchy–Schwarz and Fubini).
* `tendsto_eLpNorm_mollify_sub`: `ρ_n ⋆ f → f` in `L²` (density of smooth compactly supported
  functions, uniform convergence for those, Young).
* `fderiv_mollify_apply`: `∂_v (ρ_n ⋆ ψ) = ρ_n ⋆ ∂_v ψ` for a weak derivative `∂_v ψ` on `V`.
* `integral_inner_eq_zero_of_hasWeakGradOn`: the weak equation `∫ ⟪H, ∇φ⟫ = 0` (`H ∈ L²`, smooth
  test functions `φ` on `U`) extends to compactly supported `H¹` functions `ψ` with support in `U`:
  `∫ ⟪H, ∇ψ⟫ = 0`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric ContinuousLinearMap
open scoped Topology ContDiff RealInnerProductSpace ENNReal Convolution

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The standard bump sequence, radii `1/(n+2) < 1/(n+1)`. -/
def bumpSeq (n : ℕ) : ContDiffBump (0 : V) where
  rIn := 1 / ((n : ℝ) + 2)
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith

/-- The mollifier `ρ_n` (nonnegative, integral one, support `ball 0 (1/(n+1))`). -/
def mollifier (n : ℕ) : V → ℝ := (bumpSeq n).normed volume

/-- Mollification `ρ_n ⋆ f`. -/
def mollify (n : ℕ) (f : V → ℝ) : V → ℝ := mollifier n ⋆[lsmul ℝ ℝ, volume] f

theorem mollifier_nonneg (n : ℕ) (x : V) : 0 ≤ mollifier n x := (bumpSeq n).nonneg_normed x

theorem integral_mollifier (n : ℕ) : ∫ x, mollifier (V := V) n x = 1 :=
  (bumpSeq n).integral_normed

theorem contDiff_mollifier (n : ℕ) : ContDiff ℝ ∞ (mollifier (V := V) n) :=
  (bumpSeq n).contDiff_normed

theorem hasCompactSupport_mollifier (n : ℕ) : HasCompactSupport (mollifier (V := V) n) :=
  (bumpSeq n).hasCompactSupport_normed

theorem integrable_mollifier (n : ℕ) : Integrable (mollifier (V := V) n) :=
  (bumpSeq n).integrable_normed

theorem mollifier_eq_zero (n : ℕ) {x : V} (hx : 1 / ((n : ℝ) + 1) ≤ ‖x‖) : mollifier n x = 0 := by
  have : x ∉ support (mollifier (V := V) n) := by
    rw [mollifier, (bumpSeq n).support_normed_eq]
    simpa [bumpSeq] using hx
  simpa using this

theorem mollify_apply (n : ℕ) (f : V → ℝ) (x : V) :
    mollify n f x = ∫ t, mollifier n (x - t) * f t := by
  rw [mollify, convolution_lsmul_swap]
  rfl

theorem integrable_mollifier_mul {f : V → ℝ} (hf : LocallyIntegrable f) (n : ℕ) (x : V) :
    Integrable (fun t ↦ mollifier n (x - t) * f t) := by
  have hc : Continuous fun t ↦ mollifier (V := V) n (x - t) :=
    (bumpSeq n).continuous_normed.comp (continuous_const.sub continuous_id)
  have hcs : HasCompactSupport fun t ↦ mollifier (V := V) n (x - t) :=
    (hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft x)
  have := integrable_mul_of_locallyIntegrableOn (hf.locallyIntegrableOn univ) hc hcs
    (subset_univ _)
  simpa [mul_comm] using this

theorem mollify_sub {f g : V → ℝ} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (n : ℕ) :
    mollify n (f - g) = mollify n f - mollify n g := by
  funext x
  simp only [Pi.sub_apply, mollify_apply, mul_sub]
  exact integral_sub (integrable_mollifier_mul hf n x) (integrable_mollifier_mul hg n x)

theorem contDiff_mollify {f : V → ℝ} (hf : LocallyIntegrable f) (n : ℕ) :
    ContDiff ℝ ∞ (mollify n f) :=
  (hasCompactSupport_mollifier n).contDiff_convolution_left _ (contDiff_mollifier n) hf

theorem mollify_eq_zero {f : V → ℝ} {K : Set V} (hfK : ∀ x ∉ K, f x = 0) (n : ℕ) {x : V}
    (hx : x ∉ cthickening (1 / ((n : ℝ) + 1)) K) : mollify n f x = 0 := by
  rw [mollify_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ K
  · have : 1 / ((n : ℝ) + 1) ≤ ‖x - t‖ := by
      by_contra hlt
      push_neg at hlt
      exact hx (mem_cthickening_of_dist_le x t _ K ht (by rw [dist_eq_norm]; exact hlt.le))
    simp [mollifier_eq_zero n this]
  · simp [hfK t ht]

theorem support_mollify_subset {f : V → ℝ} {K : Set V} (hfK : ∀ x ∉ K, f x = 0) (n : ℕ) :
    support (mollify n f) ⊆ cthickening (1 / ((n : ℝ) + 1)) K := fun x hx ↦ by
  by_contra h
  exact hx (mollify_eq_zero hfK n h)

theorem hasCompactSupport_mollify {f : V → ℝ} {K : Set V} (hK : IsCompact K)
    (hfK : ∀ x ∉ K, f x = 0) (n : ℕ) : HasCompactSupport (mollify n f) :=
  HasCompactSupport.intro' hK.cthickening isClosed_cthickening
    fun x hx ↦ mollify_eq_zero hfK n hx

/-- A function in `L²` vanishing off a compact set is integrable. -/
theorem integrable_of_memLp_two_of_compact {f : V → ℝ} {K : Set V} (hK : IsCompact K)
    (hf : MemLp f 2) (hfK : ∀ x ∉ K, f x = 0) : Integrable f := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have h1 : IntegrableOn f K := (hf.restrict K).integrable one_le_two
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).1 h1
  by_contra h
  exact hx (hfK x h)

/-- **Young's inequality in `L²`**: `‖ρ_n ⋆ f‖₂ ≤ ‖f‖₂`. -/
theorem eLpNorm_mollify_le_toReal {f : V → ℝ} {K : Set V} (hK : IsCompact K) (hf : MemLp f 2)
    (hfK : ∀ x ∉ K, f x = 0) (n : ℕ) :
    MemLp (mollify n f) 2 ∧ (eLpNorm (mollify n f) 2).toReal ≤ (eLpNorm f 2).toReal := by
  have hfi : Integrable f := integrable_of_memLp_two_of_compact hK hf hfK
  have hcont : Continuous (mollify n f) :=
    (hasCompactSupport_mollifier n).continuous_convolution_left _
      (bumpSeq n).continuous_normed hfi.locallyIntegrable
  have hmem : MemLp (mollify n f) 2 :=
    hcont.memLp_of_hasCompactSupport (hasCompactSupport_mollify hK hfK n)
  refine ⟨hmem, eLpNorm_le_of_forall_abs_integral_mul_le hmem ENNReal.toReal_nonneg
    fun φ hφ hφc ↦ ?_⟩
  set ρ := mollifier (V := V) n
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hprod : Integrable (uncurry fun (x t : V) ↦ ρ t * f (x - t) * φ x)
      (volume.prod volume) := by
    have h0 := (integrable_mollifier (V := V) n).convolution_integrand (lsmul ℝ ℝ) hfi
      (μ := volume) (ν := volume)
    have h1 := h0.mul_bdd (c := Mφ) (g := fun p : V × V ↦ φ p.1)
      (hφ.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hMφ p.1)
    refine h1.congr (Eventually.of_forall fun p ↦ ?_)
    simp [uncurry, smul_eq_mul, ρ]
  have hswap : ∫ x, mollify n f x * φ x = ∫ t, ρ t * ∫ x, f (x - t) * φ x := by
    have e1 : ∀ x, mollify n f x * φ x = ∫ t, ρ t * f (x - t) * φ x := fun x ↦ by
      rw [mollify, convolution_def, ← integral_mul_const]
      simp [smul_eq_mul, ρ]
    simp_rw [e1]
    rw [integral_integral_swap hprod]
    congr 1; funext t
    rw [← integral_const_mul]
    congr 1; funext x; ring
  have hφm : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hinner : ∀ t, |∫ x, f (x - t) * φ x| ≤ (eLpNorm f 2).toReal * (eLpNorm φ 2).toReal := by
    intro t
    have hft : MemLp (fun x ↦ f (x - t)) 2 :=
      hf.comp_measurePreserving (measurePreserving_sub_right volume t)
    have hn : eLpNorm (fun x ↦ f (x - t)) 2 = eLpNorm f 2 :=
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_sub_right volume t)
    have := abs_integral_mul_le hft hφm
    rwa [hn] at this
  rw [hswap]
  set c := (eLpNorm f 2).toReal * (eLpNorm φ 2).toReal
  calc |∫ t, ρ t * ∫ x, f (x - t) * φ x| ≤ ∫ t, ρ t * c := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((integrable_mollifier n).mul_const c)
          (Eventually.of_forall fun t ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mollifier_nonneg n t), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hinner t) (mollifier_nonneg n t)
    _ = c := by
        rw [integral_mul_const, integral_mollifier, one_mul]

theorem eLpNorm_mollify_le {f : V → ℝ} {K : Set V} (hK : IsCompact K) (hf : MemLp f 2)
    (hfK : ∀ x ∉ K, f x = 0) (n : ℕ) : eLpNorm (mollify n f) 2 ≤ eLpNorm f 2 := by
  obtain ⟨hm, hle⟩ := eLpNorm_mollify_le_toReal hK hf hfK n
  exact (ENNReal.toReal_le_toReal hm.eLpNorm_ne_top hf.eLpNorm_ne_top).1 hle

/-- Uniform approximation for smooth compactly supported functions, in `L²`. -/
theorem eventually_eLpNorm_mollify_sub_le_of_contDiff {g : V → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, eLpNorm (mollify n g - g) 2 ≤ ENNReal.ofReal δ := by
  set S := cthickening 1 (tsupport g) with hS
  have hSc : IsCompact S := (hgc : IsCompact (tsupport g)).cthickening
  have hs₁ : volume S ≠ ⊤ := hSc.measure_lt_top.ne
  have hgK : ∀ x ∉ tsupport g, g x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hsupp : ∀ n : ℕ, support (mollify n g) ⊆ S := fun n ↦
    (support_mollify_subset hgK n).trans (cthickening_mono (by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) _)
  have hsuppg : support g ⊆ S := (subset_tsupport g).trans (self_subset_cthickening _)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (mollify n g - g) volume := fun n ↦
    ((contDiff_mollify hg.continuous.locallyIntegrable n).continuous.sub
      hg.continuous).aestronglyMeasurable
  set a := (volume S).toReal ^ (1 / (2 : ℝ)) with ha
  have ha0 : 0 ≤ a := by positivity
  set c := δ / (a + 1) with hc
  have hc0 : 0 < c := by positivity
  have hca : c * a ≤ δ := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨r, hr, hgr⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hg.continuous) c hc0
  have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < r :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hr)
  filter_upwards [hev] with n hn
  have hdist : ∀ x, dist (mollify n g x) (g x) ≤ c := fun x ↦
    (bumpSeq n).dist_normed_convolution_le hg.continuous.aestronglyMeasurable fun y hy ↦
      (hgr ((mem_ball.1 hy).trans hn)).le
  refine (eLpNorm_sub_le_of_dist_bdd volume (p := 2) (by simp)
    hSc.measurableSet.nullMeasurableSet hc0.le (hmeas n) hdist (hsupp n) hsuppg).trans ?_
  rw [ENNReal.toReal_ofNat, ← ENNReal.ofReal_toReal hs₁,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ← ha,
    ← ENNReal.ofReal_mul hc0.le]
  exact ENNReal.ofReal_le_ofReal hca

/-- **Mollifiers converge in `L²`** (compactly supported `L²` functions). -/
theorem tendsto_eLpNorm_mollify_sub {f : V → ℝ} {K : Set V} (hK : IsCompact K) (hf : MemLp f 2)
    (hfK : ∀ x ∉ K, f x = 0) :
    Tendsto (fun n ↦ (eLpNorm (mollify n f - f) 2).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨g, hgc, hg, hfg⟩ := hf.exist_eLpNorm_sub_le (by simp) one_le_two hδ
  have hgm : MemLp g 2 := hg.continuous.memLp_of_hasCompactSupport hgc
  have hfgK : ∀ x ∉ K ∪ tsupport g, (f - g) x = 0 := fun x hx ↦ by
    simp only [mem_union, not_or] at hx
    simp [hfK x hx.1, image_eq_zero_of_notMem_tsupport hx.2]
  have hfi : LocallyIntegrable f := (hf.locallyIntegrable one_le_two)
  have hgi : LocallyIntegrable g := hg.continuous.locallyIntegrable
  filter_upwards [eventually_eLpNorm_mollify_sub_le_of_contDiff hg hgc hδ] with n hn
  have e : mollify n f - f = mollify n (f - g) + (mollify n g - g) - (f - g) := by
    rw [mollify_sub hfi hgi]; abel
  have hY := eLpNorm_mollify_le (hK.union hgc) (hf.sub hgm) hfgK n
  have h1 : eLpNorm (mollify n (f - g) + (mollify n g - g) - (f - g)) 2 ≤
      eLpNorm (mollify n (f - g) + (mollify n g - g)) 2 + eLpNorm (f - g) 2 :=
    eLpNorm_sub_le one_le_two
  have h2 : eLpNorm (mollify n (f - g) + (mollify n g - g)) 2 ≤
      eLpNorm (mollify n (f - g)) 2 + eLpNorm (mollify n g - g) 2 :=
    eLpNorm_add_le one_le_two
  have h3 : eLpNorm (mollify n (f - g)) 2 ≤ ENNReal.ofReal (ε / 4) := hY.trans hfg
  have hle : eLpNorm (mollify n f - f) 2 ≤ ENNReal.ofReal (ε / 4 + ε / 4 + ε / 4) := by
    rw [e, ENNReal.ofReal_add (by positivity) hδ.le, ENNReal.ofReal_add hδ.le hδ.le]
    exact h1.trans (add_le_add (h2.trans (add_le_add h3 hn)) hfg)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans_lt (by linarith)

/-- **Derivative of a mollification**: `∂_v (ρ_n ⋆ ψ) = ρ_n ⋆ ∂_v ψ`. -/
theorem fderiv_mollify_apply {ψ g : V → ℝ} {v : V} (h : HasWeakLineDerivOn univ ψ v g) (n : ℕ)
    (x : V) : fderiv ℝ (mollify n ψ) x v = mollify n g x := by
  have hψ : LocallyIntegrable ψ := locallyIntegrableOn_univ.1 h.1
  have hρ := contDiff_mollifier (V := V) n
  have hd : HasFDerivAt (mollify n ψ)
      ((ψ ⋆[(lsmul ℝ ℝ).flip.precompR V, volume] fderiv ℝ (mollifier n)) x) x := by
    rw [mollify, ← convolution_flip]
    exact (hasCompactSupport_mollifier n).hasFDerivAt_convolution_right _ hψ
      (hρ.of_le (by simp)) x
  rw [hd.fderiv, convolution_precompR_apply (lsmul ℝ ℝ).flip hψ ((hasCompactSupport_mollifier n).fderiv (𝕜 := ℝ))
    (hρ.continuous_fderiv (by simp)) x v, convolution_def, mollify_apply]
  set τ : V → ℝ := fun t ↦ mollifier n (x - t) with hτdef
  have hτ : IsTestFunctionOn univ τ :=
    ⟨hρ.comp (contDiff_const.sub contDiff_id),
      (hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩
  have hτd : ∀ t, fderiv ℝ τ t v = -fderiv ℝ (mollifier n) (x - t) v := by
    intro t
    have : HasFDerivAt τ ((fderiv ℝ (mollifier n) (x - t)).comp (-ContinuousLinearMap.id ℝ V))
        t :=
      ((hρ.differentiable (by simp)) (x - t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_sub x)
    rw [this.fderiv]
    simp
  have e := h.2.2 τ hτ
  simp only [hτd, mul_neg, integral_neg, neg_inj] at e
  simp only [flip_apply, lsmul_apply, smul_eq_mul]
  simpa [mul_comm, hτdef] using e

/-- **`H¹` test functions.** If `∫ ⟪H, ∇φ⟫ = 0` for all test functions `φ` on `U` (`H ∈ L²`), then
`∫ ⟪H, Ψ⟫ = 0` for every `ψ ∈ H¹(V)` with weak gradient `Ψ`, both vanishing off a compact `K ⊆ U`. -/
theorem integral_inner_eq_zero_of_hasWeakGradOn {U : Set V} (hU : IsOpen U) {H : V → V}
    (hH : MemLp H 2) (heq : ∀ φ, IsTestFunctionOn U φ → ∫ x, ⟪H x, gradient φ x⟫ = 0)
    {ψ : V → ℝ} {Ψ : V → V} (hψ : HasWeakGradOn univ ψ Ψ) (hΨ2 : MemLp Ψ 2)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) (hψK : ∀ x ∉ K, ψ x = 0)
    (hΨK : ∀ x ∉ K, Ψ x = 0) : ∫ x, ⟪H x, Ψ x⟫ = 0 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set b := stdOrthonormalBasis ℝ V
  set Hi : _ → V → ℝ := fun i x ↦ ⟪H x, b i⟫ with hHidef
  set Ψi : _ → V → ℝ := fun i x ↦ ⟪Ψ x, b i⟫ with hΨidef
  have hHi : ∀ i, MemLp (Hi i) 2 := fun i ↦ hH.inner_const (b i)
  have hΨi : ∀ i, MemLp (Ψi i) 2 := fun i ↦ hΨ2.inner_const (b i)
  have hΨiK : ∀ i, ∀ x ∉ K, Ψi i x = 0 := fun i x hx ↦ by simp [hΨidef, hΨK x hx]
  have hψloc : LocallyIntegrable ψ := locallyIntegrableOn_univ.1 (hψ 0).1
  have hm : ∀ i n, MemLp (mollify n (Ψi i)) 2 := fun i n ↦
    (eLpNorm_mollify_le_toReal hK (hΨi i) (hΨiK i) n).1
  have hlim : ∀ i, Tendsto (fun n ↦ ∫ x, Hi i x * mollify n (Ψi i) x) atTop
      (𝓝 (∫ x, Hi i x * Ψi i x)) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hT := (tendsto_eLpNorm_mollify_sub hK (hΨi i) (hΨiK i)).const_mul
      (eLpNorm (Hi i) 2).toReal
    rw [mul_zero] at hT
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hT
    have I1 : Integrable (fun x ↦ Hi i x * mollify n (Ψi i) x) := (hHi i).integrable_mul (hm i n)
    have I2 : Integrable (fun x ↦ Hi i x * Ψi i x) := (hHi i).integrable_mul (hΨi i)
    have e : (∫ x, Hi i x * mollify n (Ψi i) x) - ∫ x, Hi i x * Ψi i x =
        ∫ x, Hi i x * (mollify n (Ψi i) - Ψi i) x := by
      rw [← integral_sub I1 I2]; congr 1; funext x; simp [mul_sub]
    rw [e, Real.norm_eq_abs]
    exact abs_integral_mul_le (hHi i) ((hm i n).sub (hΨi i))
  have hzero : ∀ᶠ n in atTop, ∑ i, ∫ x, Hi i x * mollify n (Ψi i) x = 0 := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hδ)]
      with n hn
    have hφ : IsTestFunctionOn U (mollify n ψ) :=
      ⟨contDiff_mollify hψloc n, hasCompactSupport_mollify hK hψK n,
        (closure_minimal (support_mollify_subset hψK n) isClosed_cthickening).trans
          ((cthickening_mono hn.le K).trans hδU)⟩
    have e := heq _ hφ
    rw [← integral_finsetSum _ (f := fun i x ↦ Hi i x * mollify n (Ψi i) x)
      fun i _ ↦ (hHi i).integrable_mul (hm i n), ← e]
    congr 1; funext x
    rw [← b.sum_inner_mul_inner (H x) (gradient (mollify n ψ) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [gradient]
    rw [real_inner_comm _ (b i), InnerProductSpace.toDual_symm_apply,
      fderiv_mollify_apply (hψ (b i))]
  have hsum : ∫ x, ⟪H x, Ψ x⟫ = ∑ i, ∫ x, Hi i x * Ψi i x := by
    rw [← integral_finsetSum _ (f := fun i x ↦ Hi i x * Ψi i x)
      fun i _ ↦ (hHi i).integrable_mul (hΨi i)]
    congr 1; funext x
    rw [← b.sum_inner_mul_inner (H x) (Ψ x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (Ψ x) (b i)]
  rw [hsum]
  exact tendsto_nhds_unique (tendsto_finsetSum _ fun i _ ↦ hlim i)
    (tendsto_const_nhds.congr' (hzero.mono fun n hn ↦ hn.symm))

end IntermediateCurvature.PDE
