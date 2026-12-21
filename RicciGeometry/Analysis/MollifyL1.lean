module

public import IntermediateCurvature.PDE.Mollify
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Group.Prod

/-!
# `L¹` mollification on a Euclidean space

With `mollify j f = ρ_j ⋆ f`
(`IntermediateCurvature.PDE.mollify`) on a finite-dimensional real inner product space `V`:

* `lintegral_enorm_mollify_le` (a): `∫⁻ ‖ρ_j ⋆ f‖ₑ ≤ ∫⁻ ‖f‖ₑ` for `f ∈ L¹`.
* `tendsto_lintegral_enorm_mollify_sub` (b): `∫⁻ ‖ρ_j ⋆ f − f‖ₑ → 0` for `f ∈ L¹`.
* `integral_mollify_mul_eq` (c): the adjoint identity `∫ (ρ_j ⋆ F) G = ∫ F (ρ_j ⋆ G)`.
* `lintegral_enorm_mollify_sub_le` (d): Minkowski bound by the `L¹` modulus of translation.
* `exists_abs_mollify_le_mul_integral`, `exists_abs_mollify_sub_le_mul_integral` (e): the bound
  `|ρ_j ⋆ w| ≤ B ‖w‖₁` and the Lipschitz bound `|ρ_j ⋆ w (x) − ρ_j ⋆ w (y)| ≤ L ‖w‖₁ ‖x − y‖`.
* (f): vector-valued functions are handled componentwise by applying the scalar statements per
  coordinate (no separate declaration).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Metric Function
open scoped ENNReal Topology Convolution
open IntermediateCurvature.PDE

namespace RicciGeometry

namespace MollifyL1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Change of variables `h = x - t` in the mollification integral. -/
theorem mollify_apply_sub (j : ℕ) (w : V → ℝ) (x : V) :
    mollify j w x = ∫ h, mollifier j h * w (x - h) := by
  rw [mollify_apply, ← integral_sub_left_eq_self _ volume x]
  simp

theorem mollifier_neg (j : ℕ) (h : V) : mollifier j (-h) = mollifier j h :=
  (bumpSeq j).normed_neg h

theorem aemeasurable_enorm_sub {w : V → ℝ} (hw : AEMeasurable w volume) :
    AEMeasurable (fun p : V × V ↦ ‖w (p.1 - p.2)‖ₑ) (volume.prod volume) :=
  (hw.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub (μ := volume) (ν := volume))).enorm

theorem lintegral_ofReal_mollifier (j : ℕ) : ∫⁻ h : V, ENNReal.ofReal (mollifier j h) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mollifier j)
    (Eventually.of_forall (mollifier_nonneg j)), integral_mollifier, ENNReal.ofReal_one]

/-- (a) `L¹` contractivity of mollification. -/
theorem lintegral_enorm_mollify_le {f : V → ℝ} (hf : Integrable f) (j : ℕ) :
    ∫⁻ x, ‖mollify j f x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
  have h1 : ∀ x, ‖mollify j f x‖ₑ ≤ ∫⁻ h, ENNReal.ofReal (mollifier j h) * ‖f (x - h)‖ₑ := by
    intro x
    rw [mollify_apply_sub]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun h ↦ ?_
    rw [enorm_mul, Real.enorm_of_nonneg (mollifier_nonneg j h)]
  calc ∫⁻ x, ‖mollify j f x‖ₑ ≤ ∫⁻ x, ∫⁻ h, ENNReal.ofReal (mollifier j h) * ‖f (x - h)‖ₑ :=
        lintegral_mono h1
    _ = ∫⁻ h, ∫⁻ x, ENNReal.ofReal (mollifier j h) * ‖f (x - h)‖ₑ := by
        refine lintegral_lintegral_swap ?_
        exact (((contDiff_mollifier j).continuous.measurable.ennreal_ofReal).comp
          measurable_snd).aemeasurable.mul (aemeasurable_enorm_sub hf.aemeasurable)
    _ = ∫⁻ x, ‖f x‖ₑ := by
        have : ∀ h : V, ∫⁻ x, ENNReal.ofReal (mollifier j h) * ‖f (x - h)‖ₑ
            = ENNReal.ofReal (mollifier j h) * ∫⁻ x, ‖f x‖ₑ := fun h ↦ by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_sub_right_eq_self (fun x ↦ ‖f x‖ₑ) h
        simp_rw [this]
        rw [lintegral_mul_const' _ _ hf.2.ne, lintegral_ofReal_mollifier, one_mul]

/-- (d) Minkowski bound: the `L¹` distance `‖ρ_j ⋆ w − w‖₁` is at most the supremum of the `L¹`
translation moduli over `‖h‖ ≤ 1/(j+1)`. -/
theorem lintegral_enorm_mollify_sub_le {w : V → ℝ} (hw : Integrable w) (j : ℕ) {T : ℝ≥0∞}
    (hT : ∀ h : V, ‖h‖ ≤ 1 / ((j : ℝ) + 1) → ∫⁻ x, ‖w (x + h) - w x‖ₑ ≤ T) :
    ∫⁻ x, ‖mollify j w x - w x‖ₑ ≤ T := by
  have hρc : Continuous (mollifier (V := V) j) := (contDiff_mollifier j).continuous
  have h1 : ∀ x, ‖mollify j w x - w x‖ₑ
      ≤ ∫⁻ h, ENNReal.ofReal (mollifier j h) * ‖w (x - h) - w x‖ₑ := by
    intro x
    have hint : Integrable (fun h : V ↦ mollifier j h * w (x - h)) :=
      (integrable_mollifier_mul hw.locallyIntegrable j x).comp_sub_left x |>.congr
        (Eventually.of_forall fun h ↦ by simp)
    have hconst : Integrable (fun h : V ↦ mollifier j h * w x) :=
      (integrable_mollifier j).mul_const _
    have : mollify j w x - w x = ∫ h, mollifier j h * (w (x - h) - w x) := by
      rw [mollify_apply_sub]
      have e : ∫ h : V, mollifier j h * w x = w x := by
        rw [integral_mul_const, integral_mollifier, one_mul]
      simp_rw [mul_sub]
      rw [integral_sub hint hconst, e]
    rw [this]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun h ↦ ?_
    rw [enorm_mul, Real.enorm_of_nonneg (mollifier_nonneg j h)]
  have hm : AEMeasurable (fun p : V × V ↦ ‖w (p.1 - p.2) - w p.1‖ₑ) (volume.prod volume) :=
    (((hw.aemeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub (μ := volume) (ν := volume))).sub
      (hw.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).enorm)
  calc ∫⁻ x, ‖mollify j w x - w x‖ₑ
      ≤ ∫⁻ x, ∫⁻ h, ENNReal.ofReal (mollifier j h) * ‖w (x - h) - w x‖ₑ := lintegral_mono h1
    _ = ∫⁻ h, ∫⁻ x, ENNReal.ofReal (mollifier j h) * ‖w (x - h) - w x‖ₑ := by
        refine lintegral_lintegral_swap ?_
        exact (((hρc.measurable.ennreal_ofReal).comp measurable_snd).aemeasurable.mul hm)
    _ ≤ ∫⁻ h, ENNReal.ofReal (mollifier j h) * T := by
        refine lintegral_mono fun h ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        by_cases hh : 1 / ((j : ℝ) + 1) ≤ ‖h‖
        · simp [mollifier_eq_zero j hh]
        · replace hh := not_le.1 hh
          gcongr
          have := hT (-h) (by rw [norm_neg]; exact hh.le)
          refine le_trans (le_of_eq ?_) this
          refine lintegral_congr fun x ↦ ?_
          simp [sub_eq_add_neg]
    _ = T := by
        rw [lintegral_mul_const'' _ (hρc.measurable.ennreal_ofReal.aemeasurable),
          lintegral_ofReal_mollifier, one_mul]

/-- (e) Sup bound: `|ρ_j ⋆ w| ≤ B_j ‖w‖₁`. -/
theorem exists_abs_mollify_le_mul_integral (j : ℕ) :
    ∃ B : ℝ, ∀ w : V → ℝ, Integrable w → ∀ x, |mollify j w x| ≤ B * ∫ t, ‖w t‖ := by
  obtain ⟨B, hB⟩ := (contDiff_mollifier (V := V) j).continuous.bounded_above_of_compact_support
    (hasCompactSupport_mollifier j)
  refine ⟨B, fun w hw x ↦ ?_⟩
  have hi := integrable_mollifier_mul hw.locallyIntegrable j x
  rw [mollify_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono hi.norm (hw.norm.const_mul B) fun t ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

/-- (e) Lipschitz bound: `|ρ_j ⋆ w (x) − ρ_j ⋆ w (y)| ≤ L_j ‖w‖₁ ‖x − y‖`. -/
theorem exists_abs_mollify_sub_le_mul_integral (j : ℕ) :
    ∃ L : ℝ, ∀ w : V → ℝ, Integrable w → ∀ x y,
      |mollify j w x - mollify j w y| ≤ L * (∫ t, ‖w t‖) * ‖x - y‖ := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
    (hasCompactSupport_mollifier (V := V) j) (contDiff_mollifier j) (by simp)
  refine ⟨L, fun w hw x y ↦ ?_⟩
  have hx := integrable_mollifier_mul hw.locallyIntegrable j x
  have hy := integrable_mollifier_mul hw.locallyIntegrable j y
  rw [mollify_apply, mollify_apply, ← integral_sub hx hy, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have : ∫ t, (L : ℝ) * ‖x - y‖ * ‖w t‖ = L * (∫ t, ‖w t‖) * ‖x - y‖ := by
    rw [integral_const_mul]; ring
  rw [← this]
  refine integral_mono (hx.sub hy).norm (hw.norm.const_mul _) fun t ↦ ?_
  rw [← sub_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have := hL.dist_le_mul (x - t) (y - t)
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at this
  rw [Real.norm_eq_abs]
  simpa using this

/-- (c) Adjoint identity: `∫ (ρ_j ⋆ F) G = ∫ F (ρ_j ⋆ G)` for `F ∈ L¹` and `G` bounded
measurable. -/
theorem integral_mollify_mul_eq {F G : V → ℝ} (hF : Integrable F)
    (hG : AEStronglyMeasurable G volume) (hGb : ∃ C : ℝ, ∀ x, |G x| ≤ C) (j : ℕ) :
    ∫ x, mollify j F x * G x = ∫ x, F x * mollify j G x := by
  obtain ⟨C, hC⟩ := hGb
  have hρc : Continuous (mollifier (V := V) j) := (contDiff_mollifier j).continuous
  have hconv : Integrable (fun p : V × V ↦ F p.2 * mollifier j (p.1 - p.2)) (volume.prod volume) := by
    have := hF.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_mollifier (V := V) j)
    simpa using this
  have hH : Integrable (fun p : V × V ↦ F p.2 * mollifier j (p.1 - p.2) * G p.1)
      (volume.prod volume) := by
    refine (hconv.norm.const_mul C).mono' (hconv.aestronglyMeasurable.mul
      (hG.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)) ?_
    refine Eventually.of_forall fun p ↦ ?_
    rw [norm_mul, ← mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hC p.1) (norm_nonneg _)
  have hl : ∀ x, mollify j F x * G x = ∫ t, F t * mollifier j (x - t) * G x := fun x ↦ by
    rw [mollify_apply, ← integral_mul_const]
    simp_rw [mul_comm (F _)]
  have hr : ∀ t, F t * mollify j G t = ∫ x, F t * mollifier j (x - t) * G x := fun t ↦ by
    rw [mollify_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only
    rw [← mollifier_neg j (t - x), neg_sub]
    ring
  simp_rw [hl, hr]
  exact integral_integral_swap (f := fun x t ↦ F t * mollifier j (x - t) * G x) hH

/-- Uniform convergence of mollification of a continuous compactly supported function gives
`L¹` convergence. -/
theorem eventually_lintegral_enorm_mollify_sub_le {g : V → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∫⁻ x, ‖mollify j g x - g x‖ₑ ≤ ENNReal.ofReal δ := by
  set S := cthickening 1 (tsupport g) with hS
  have hSc : IsCompact S := (hgc : IsCompact (tsupport g)).cthickening
  have hs₁ : volume S ≠ ⊤ := hSc.measure_lt_top.ne
  have hgK : ∀ x ∉ tsupport g, g x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hsupp : ∀ n : ℕ, support (mollify n g) ⊆ S := fun n ↦
    (support_mollify_subset hgK n).trans (cthickening_mono (by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) _)
  have hsuppg : support g ⊆ S := (subset_tsupport g).trans (self_subset_cthickening _)
  set c := δ / ((volume S).toReal + 1) with hc
  have hc0 : 0 < c := by positivity
  have hca : c * (volume S).toReal ≤ δ := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [ENNReal.toReal_nonneg (a := volume S)]
  obtain ⟨r, hr, hgr⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hg) c hc0
  have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < r :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hr)
  filter_upwards [hev] with n hn
  have hdist : ∀ x, dist (mollify n g x) (g x) ≤ c := fun x ↦
    (bumpSeq n).dist_normed_convolution_le hg.aestronglyMeasurable fun y hy ↦
      (hgr ((mem_ball.1 hy).trans hn)).le
  calc ∫⁻ x, ‖mollify n g x - g x‖ₑ ≤ ∫⁻ x, S.indicator (fun _ ↦ ENNReal.ofReal c) x := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, ← ofReal_norm, ← dist_eq_norm]
          exact ENNReal.ofReal_le_ofReal (hdist x)
        · have h1 : mollify n g x = 0 := by_contra fun h ↦ hx (hsupp n h)
          have h2 : g x = 0 := by_contra fun h ↦ hx (hsuppg h)
          simp [h1, h2]
    _ = ENNReal.ofReal c * volume S := lintegral_indicator_const hSc.measurableSet _
    _ ≤ ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_toReal hs₁, ← ENNReal.ofReal_mul hc0.le]
        exact ENNReal.ofReal_le_ofReal hca

/-- (b) `ρ_j ⋆ f → f` in `L¹`. -/
theorem tendsto_lintegral_enorm_mollify_sub {f : V → ℝ} (hf : Integrable f) :
    Tendsto (fun j : ℕ ↦ ∫⁻ x, ‖mollify j f x - f x‖ₑ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ ↦ le_top
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, 0 < e ∧ ε = ENNReal.ofReal e :=
    ⟨ε.toReal, ENNReal.toReal_pos (by simpa using hε.ne') hεt, (ENNReal.ofReal_toReal hεt).symm⟩
  have he3 : 0 < e / 3 := by positivity
  obtain ⟨g, hgc, hfg, hg, hgi⟩ := hf.exists_hasCompactSupport_lintegral_sub_le
    (ε := ENNReal.ofReal (e / 3)) (by simpa using he3)
  filter_upwards [eventually_lintegral_enorm_mollify_sub_le hg hgc he3] with j hj
  have hm1 : Measurable fun x ↦ ‖mollify j (f - g) x‖ₑ :=
    ((contDiff_mollify (hf.sub hgi).locallyIntegrable j).continuous.measurable).enorm
  have hm2 : Measurable fun x ↦ ‖mollify j g x - g x‖ₑ :=
    (((contDiff_mollify hgi.locallyIntegrable j).continuous.sub hg).measurable).enorm
  have hle : ∀ x, ‖mollify j f x - f x‖ₑ ≤
      ‖mollify j (f - g) x‖ₑ + ‖mollify j g x - g x‖ₑ + ‖f x - g x‖ₑ := fun x ↦ by
    have : mollify j f x - f x
        = mollify j (f - g) x + (mollify j g x - g x) + (-(f x - g x)) := by
      rw [show mollify j (f - g) = mollify j f - mollify j g from
        mollify_sub hf.locallyIntegrable hgi.locallyIntegrable j]
      simp only [Pi.sub_apply]; ring
    rw [this]
    refine (enorm_add_le _ _).trans ?_
    rw [enorm_neg]
    gcongr
    exact enorm_add_le _ _
  calc ∫⁻ x, ‖mollify j f x - f x‖ₑ
      ≤ ∫⁻ x, (‖mollify j (f - g) x‖ₑ + ‖mollify j g x - g x‖ₑ + ‖f x - g x‖ₑ) :=
        lintegral_mono hle
    _ = (∫⁻ x, ‖mollify j (f - g) x‖ₑ) + (∫⁻ x, ‖mollify j g x - g x‖ₑ)
          + ∫⁻ x, ‖f x - g x‖ₑ := by
        rw [lintegral_add_left (f := fun x ↦ ‖mollify j (f - g) x‖ₑ + ‖mollify j g x - g x‖ₑ)
          (hm1.add hm2), lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) := by
        gcongr
        · exact (lintegral_enorm_mollify_le (hf.sub hgi) j).trans hfg
    _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_add he3.le he3.le, ← ENNReal.ofReal_add (by positivity) he3.le]
        congr 1; ring

end MollifyL1

end RicciGeometry
