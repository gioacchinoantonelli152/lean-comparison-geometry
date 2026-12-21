module

public import RicciGeometry.BV.Cutoff
public import RicciGeometry.BV.GradientBound
public import RicciGeometry.BV.Lsc
public import RicciGeometry.BV.LipschitzVariation
public import RicciGeometry.BV.Subadditive
public import RicciGeometry.Analysis.StrongMaxBarrierAux2

/-!
# Leibniz with a Lipschitz cutoff and bounded truncation

Both results are conditional on a strict smooth approximation, which is an explicit hypothesis:
the approximating sequence `u_k` is smooth, converges to `f` in `L¹(M)`, and
`limsup ∫ |∇u_k| ≤ |Df|(M)`.

* `tvOpen_mul_lipschitz_le_of_approx`: for `0 ≤ η ≤ 1` `K`-Lipschitz,
  `|D(η f)|(M) ≤ |Df|(M) + K ∫ |f|`.
* `truncCutoff p R`: the cutoff `clamp(2 − d(p,·)/R)`; `1/R`-Lipschitz, `1` on `eball p R`, `0` off
  `eball p (2R)`.
* `tendsto_lintegral_truncCutoff_indicator`: `η_R χ_E → χ_E` in `L¹(M)` if `μ E < ⊤`.
* `tvOpen_truncCutoff_indicator_le_of_approx`: `|D(η_R χ_E)|(M) ≤ P(E) + μ(E)/R`, conditional on the
  strict approximation of `χ_E`.

Reading: `M` is connected (the author's convention, stated explicitly).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `liminf (a + c) ≤ T + c₀` when `limsup a ≤ T` and `c → c₀`. -/
theorem liminf_add_le_of_limsup_le {a c : ℕ → ℝ≥0∞} {T c₀ : ℝ≥0∞}
    (ha : limsup a atTop ≤ T) (hc : Tendsto c atTop (𝓝 c₀)) :
    liminf (fun k ↦ a k + c k) atTop ≤ T + c₀ := by
  by_cases hT : T = ⊤
  · simp [hT]
  by_cases hc0 : c₀ = ⊤
  · simp [hc0]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ≥0 := ε / 2 with hδ
  have hδ0 : (0 : ℝ≥0∞) < δ := by rw [ENNReal.coe_pos, hδ]; exact half_pos hε
  have h1 : ∀ᶠ k in atTop, a k < T + δ :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt ha (ENNReal.lt_add_right hT hδ0.ne'))
  have h2 : ∀ᶠ k in atTop, c k < c₀ + δ :=
    hc.eventually (gt_mem_nhds (ENNReal.lt_add_right hc0 hδ0.ne'))
  have hsum : (T + δ) + (c₀ + δ) = (T + c₀) + ε := by
    have : (δ : ℝ≥0∞) + δ = ε := by
      rw [← ENNReal.coe_add, hδ]; congr 1; ext; push_cast; ring
    calc (T + δ) + (c₀ + δ) = (T + c₀) + (δ + δ) := by ring
      _ = _ := by rw [this]
  refine (liminf_le_of_frequently_le' ?_).trans hsum.le
  exact ((h1.and h2).mono fun k hk ↦ add_le_add hk.1.le hk.2.le).frequently


section MulCont

variable {M : Type u} [EMetricSpace M]

/-- A product of a `K`-Lipschitz function `φ` with `|φ| ≤ 1` and a continuous locally Lipschitz
function is locally Lipschitz. -/
theorem locallyLipschitzOn_mul_cont {φ v : M → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hφ1 : ∀ x, |φ x| ≤ 1) (hv : LocallyLipschitzOn univ v) (hvc : Continuous v) :
    LocallyLipschitzOn univ (fun x ↦ φ x * v x) := by
  intro x _
  obtain ⟨L, t, ht, hL⟩ := hv (mem_univ x)
  rw [nhdsWithin_univ] at ht
  set b : ℝ := |v x| + 1 with hb
  have hnb : {y | |v y| < b} ∈ 𝓝 x :=
    (isOpen_lt (continuous_abs.comp hvc) continuous_const).mem_nhds (by simp [hb])
  refine ⟨L + Real.toNNReal b * K, t ∩ {y | |v y| < b}, ?_, fun y hy z hz ↦ ?_⟩
  · rw [nhdsWithin_univ]; exact inter_mem ht hnb
  have h1 : edist (φ y * v y) (φ y * v z) ≤ (L : ℝ≥0∞) * edist y z := by
    rw [edist_eq_enorm_sub, ← mul_sub, enorm_mul]
    have e1 : ‖φ y‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_eq_abs]; simpa using hφ1 y
    have e2 : ‖v y - v z‖ₑ ≤ L * edist y z := by
      rw [← edist_eq_enorm_sub]; exact hL hy.1 hz.1
    calc ‖φ y‖ₑ * ‖v y - v z‖ₑ ≤ 1 * (L * edist y z) := mul_le_mul' e1 e2
      _ = _ := one_mul _
  have h2 : edist (φ y * v z) (φ z * v z) ≤ (Real.toNNReal b * K : ℝ≥0) * edist y z := by
    rw [edist_eq_enorm_sub, ← sub_mul, enorm_mul, ENNReal.coe_mul, mul_comm]
    have e1 : ‖v z‖ₑ ≤ (Real.toNNReal b : ℝ≥0∞) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa using hz.2.le)
    have e2 : ‖φ y - φ z‖ₑ ≤ K * edist y z := by
      rw [← edist_eq_enorm_sub]; exact hφ y z
    calc ‖v z‖ₑ * ‖φ y - φ z‖ₑ ≤ (Real.toNNReal b : ℝ≥0∞) * (K * edist y z) := mul_le_mul' e1 e2
      _ = _ := by rw [mul_assoc]
  calc edist (φ y * v y) (φ z * v z)
      ≤ edist (φ y * v y) (φ y * v z) + edist (φ y * v z) (φ z * v z) := edist_triangle _ _ _
    _ ≤ (L : ℝ≥0∞) * edist y z + (Real.toNNReal b * K : ℝ≥0) * edist y z := add_le_add h1 h2
    _ = ((L + Real.toNNReal b * K : ℝ≥0) : ℝ≥0∞) * edist y z := by
        rw [← add_mul, ENNReal.coe_add]

end MulCont

section Leibniz

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- Pointwise bound for the gradient of `η u` (`u` smooth, `η` `K`-Lipschitz, `|η| ≤ 1`). -/
theorem ae_ofReal_norm_rgrad_mul_le (hμ : IsRiemannianVolume n M μ) {η u : M → ℝ} {K : ℝ≥0}
    (hη : LipschitzWith K η) (hη1 : ∀ x, |η x| ≤ 1) (hu : CMDiff ∞ u) :
    ∀ᵐ x ∂μ, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ η z * u z) x‖ ≤
      ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ + (K : ℝ≥0∞) * ‖u x‖ₑ := by
  have h := ae_norm_rgrad_mul_le hμ isOpen_univ hη (locallyLipschitzOn_of_contMDiff hu univ)
  rw [Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  have h2 : ‖rgrad (E := 𝔼 n) η x‖ ≤ K := norm_rgrad_le_of_lipschitzWith' hη x
  have h3 : ‖rgrad (E := 𝔼 n) (fun z ↦ η z * u z) x‖ ≤ ‖rgrad (E := 𝔼 n) u x‖ + K * |u x| := by
    refine hx.trans (add_le_add ?_ ?_)
    · calc |η x| * ‖rgrad (E := 𝔼 n) u x‖ ≤ 1 * ‖rgrad (E := 𝔼 n) u x‖ :=
          mul_le_mul_of_nonneg_right (hη1 x) (norm_nonneg _)
        _ = _ := one_mul _
    · calc |u x| * ‖rgrad (E := 𝔼 n) η x‖ ≤ |u x| * K := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = _ := mul_comm _ _
  calc ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ η z * u z) x‖
      ≤ ENNReal.ofReal (‖rgrad (E := 𝔼 n) u x‖ + K * |u x|) := ENNReal.ofReal_le_ofReal h3
    _ = ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ + (K : ℝ≥0∞) * ‖u x‖ₑ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg K.coe_nonneg (abs_nonneg _)),
          ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← ofReal_norm,
          Real.norm_eq_abs]

/-- **Leibniz with a Lipschitz cutoff**, conditional on a strict smooth approximation of `f`:
if `u_k` are smooth, `u_k → f` in `L¹(M)` and `limsup ∫ |∇u_k| ≤ |Df|(M)`, then for `0 ≤ η ≤ 1`
`K`-Lipschitz, `|D(η f)|(M) ≤ |Df|(M) + K ∫ |f|`. -/
theorem tvOpen_mul_lipschitz_le_of_approx (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : Integrable f μ) {η : M → ℝ} {K : ℝ≥0} (hη : LipschitzWith K η)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) {u : ℕ → M → ℝ} (hu : ∀ k, CMDiff ∞ (u k))
    (hL1 : Tendsto (fun k ↦ ∫⁻ x, ‖u k x - f x‖ₑ ∂μ) atTop (𝓝 0))
    (hE : limsup (fun k ↦ ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) atTop ≤
      tvOpen n μ f univ) :
    tvOpen n μ (fun x ↦ η x * f x) univ ≤
      tvOpen n μ f univ + (K : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hlf := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hηabs : ∀ x, |η x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hη0 x)]; exact hη1 x
  have hηc : Continuous η := hη.continuous
  -- lower semicontinuity along `η u_k → η f`
  have hlsc : tvOpen n μ (fun x ↦ η x * f x) univ ≤
      liminf (fun k ↦ tvOpen n μ (fun x ↦ η x * u k x) univ) atTop := by
    refine tvOpen_le_liminf isOpen_univ (fun k ↦ ?_) (fun C _ _ ↦ ?_)
    · exact ((hηc.mul (hu k).continuous).locallyIntegrable)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
        (fun _ ↦ bot_le) (fun k ↦ ?_)
      refine (lintegral_mono fun x ↦ ?_).trans (setLIntegral_le_lintegral C _)
      rw [← mul_sub, enorm_mul]
      have : ‖η x‖ₑ ≤ 1 := by
        rw [← ofReal_norm, Real.norm_eq_abs]; simpa using hηabs x
      exact mul_le_of_le_one_left bot_le this
  have hbound : ∀ k, tvOpen n μ (fun x ↦ η x * u k x) univ ≤
      ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ +
        (K : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ∂μ + ∫⁻ x, ‖u k x - f x‖ₑ ∂μ) := by
    intro k
    have hloc : LocallyLipschitzOn univ (fun x ↦ η x * u k x) :=
      locallyLipschitzOn_mul_cont hη hηabs (locallyLipschitzOn_of_contMDiff (hu k) univ)
        (hu k).continuous
    refine (tvOpen_le_of_locallyLipschitzOn hloc).trans ?_
    rw [Measure.restrict_univ]
    have hm : Measurable (fun x ↦ (K : ℝ≥0∞) * ‖u k x‖ₑ) :=
      ((hu k).continuous.enorm.measurable).const_mul _
    calc ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ η z * u k z) x‖ ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ + (K : ℝ≥0∞) * ‖u k x‖ₑ) ∂μ :=
          lintegral_mono_ae (ae_ofReal_norm_rgrad_mul_le hμ hη hηabs (hu k))
      _ = ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ + (K : ℝ≥0∞) * ∫⁻ x, ‖u k x‖ₑ ∂μ := by
          rw [lintegral_add_right _ hm, lintegral_const_mul _ (hu k).continuous.enorm.measurable]
      _ ≤ _ := by
          gcongr
          calc ∫⁻ x, ‖u k x‖ₑ ∂μ ≤ ∫⁻ x, (‖f x‖ₑ + ‖u k x - f x‖ₑ) ∂μ := by
                refine lintegral_mono fun x ↦ ?_
                simpa using enorm_add_le (f x) (u k x - f x)
            _ = _ := lintegral_add_left' hf.aemeasurable.enorm _
  have hc : Tendsto (fun k ↦ (K : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ∂μ + ∫⁻ x, ‖u k x - f x‖ₑ ∂μ)) atTop
      (𝓝 ((K : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ∂μ + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hL1) (Or.inr ENNReal.coe_ne_top)
  refine hlsc.trans ((liminf_le_liminf (Eventually.of_forall hbound)).trans ?_)
  have := liminf_add_le_of_limsup_le hE hc
  simpa using this

end Leibniz


section Truncation

variable {M : Type u} [EMetricSpace M]

/-- The truncation cutoff `η_R = clamp(2 − d(p,·)/R)` with `d = (edist · p).toReal`. -/
def truncCutoff (p : M) (R : ℝ) (x : M) : ℝ :=
  max 0 (min 1 (2 - (edist x p).toReal / R))

theorem truncCutoff_nonneg (p : M) (R : ℝ) (x : M) : 0 ≤ truncCutoff p R x := le_max_left _ _

theorem truncCutoff_le_one (p : M) (R : ℝ) (x : M) : truncCutoff p R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- `η_R = 1` on `eball p R`. -/
theorem truncCutoff_eq_one {p : M} {R : ℝ} (hR : 0 < R) {x : M}
    (hx : x ∈ Metric.eball p (ENNReal.ofReal R)) : truncCutoff p R x = 1 := by
  have h1 : (edist x p).toReal < R := by
    have := (ENNReal.toReal_lt_toReal (ne_top_of_lt hx) ENNReal.ofReal_ne_top).2 hx
    rwa [ENNReal.toReal_ofReal hR.le] at this
  have h2 : 1 ≤ 2 - (edist x p).toReal / R := by
    have : (edist x p).toReal / R ≤ 1 := by rw [div_le_one hR]; exact h1.le
    linarith
  simp [truncCutoff, min_eq_left h2]

/-- `η_R = 0` off `eball p (2R)`. -/
theorem truncCutoff_eq_zero [ConnectedSpace M] {p : M} {R : ℝ} (hR : 0 < R) {x : M}
    (hx : x ∉ Metric.eball p (ENNReal.ofReal (2 * R))) : truncCutoff p R x = 0 := by
  have h1 : 2 * R ≤ (edist x p).toReal := by
    have hx' : ENNReal.ofReal (2 * R) ≤ edist x p := by simpa [Metric.mem_eball] using hx
    exact (ENNReal.ofReal_le_iff_le_toReal (edist_ne_top_of_connected x p)).1 hx'
  have h2 : 2 - (edist x p).toReal / R ≤ 0 := by
    have : 2 ≤ (edist x p).toReal / R := by rw [le_div_iff₀ hR]; linarith
    linarith
  simp [truncCutoff, min_le_of_right_le h2]

theorem measurable_truncCutoff [MeasurableSpace M] [BorelSpace M] (p : M) (R : ℝ) :
    Measurable (truncCutoff p R) := by
  have hd : Measurable (fun x : M ↦ (edist x p).toReal) :=
    (continuous_id.edist continuous_const).measurable.ennreal_toReal
  exact measurable_const.max (measurable_const.min (measurable_const.sub (hd.div_const R)))

theorem lipschitzWith_truncCutoff [ConnectedSpace M] (p : M) {R : ℝ} (hR : 0 < R) :
    LipschitzWith (Real.toNNReal R⁻¹) (truncCutoff p R) := by
  have hd : LipschitzWith 1 (fun x : M ↦ (edist x p).toReal) := by
    have key : ∀ x y : M, (edist x p).toReal ≤ (edist y p).toReal + (edist x y).toReal := by
      intro x y
      rw [← ENNReal.toReal_add (edist_ne_top_of_connected y p) (edist_ne_top_of_connected x y)]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨edist_ne_top_of_connected _ _,
        edist_ne_top_of_connected _ _⟩) ?_
      rw [add_comm]; exact edist_triangle _ _ _
    intro x y
    rw [edist_dist, Real.dist_eq, ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_of_le_toReal (abs_sub_le_iff.2 ⟨?_, ?_⟩)
    · linarith [key x y]
    · rw [edist_comm]; linarith [key y x]
  have hg : LipschitzWith (Real.toNNReal R⁻¹) (fun t : ℝ ↦ max 0 (min 1 (2 - t / R))) := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    have h1 : |(2 - s / R) - (2 - t / R)| = R⁻¹ * |s - t| := by
      rw [show (2 - s / R) - (2 - t / R) = -(R⁻¹ * (s - t)) by field_simp; ring, abs_neg,
        abs_mul, abs_of_pos (inv_pos.2 hR)]
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 hR).le, ← h1]
    calc _ ≤ max |(0 : ℝ) - 0| |min 1 (2 - s / R) - min 1 (2 - t / R)| :=
          abs_max_sub_max_le_max _ _ _ _
      _ ≤ |(2 - s / R) - (2 - t / R)| :=
          max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl))
  have := hg.comp hd
  rw [mul_one] at this
  exact this

end Truncation


section TruncationL1

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

omit [EMetricSpace M] [BorelSpace M] [ConnectedSpace M] in
theorem lintegral_enorm_indicator_one_cl {E : Set M} (hE : MeasurableSet E) :
    ∫⁻ x, ‖E.indicator (1 : M → ℝ) x‖ₑ ∂μ = μ E := by
  have : (fun x ↦ ‖E.indicator (1 : M → ℝ) x‖ₑ) = E.indicator (1 : M → ℝ≥0∞) := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [this, lintegral_indicator_one hE]

/-- `η_R χ_E → χ_E` in `L¹(M)` as `R → ∞`, for `μ E < ⊤`. -/
theorem tendsto_lintegral_truncCutoff_indicator {E : Set M} (hE : MeasurableSet E)
    (hEμ : μ E < ⊤) (p : M) :
    Tendsto (fun R : ℝ ↦ ∫⁻ x, ‖truncCutoff p R x * E.indicator (1 : M → ℝ) x -
      E.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hm : Measurable (E.indicator (1 : M → ℝ)) := measurable_one.indicator hE
  have key := tendsto_lintegral_filter_of_dominated_convergence
    (μ := μ) (l := (atTop : Filter ℝ))
    (F := fun (R : ℝ) (x : M) ↦ ‖truncCutoff p R x * E.indicator (1 : M → ℝ) x -
      E.indicator (1 : M → ℝ) x‖ₑ) (f := fun _ ↦ 0)
    (bound := fun x ↦ ‖E.indicator (1 : M → ℝ) x‖ₑ)
    (Eventually.of_forall fun R ↦
      (((measurable_truncCutoff p R).mul hm).sub hm).enorm)
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ ?_)
    (by rw [lintegral_enorm_indicator_one_cl hE]; exact hEμ.ne)
    (Eventually.of_forall fun x ↦ ?_)
  · simpa using key
  · show ‖truncCutoff p R x * E.indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ≤ _
    rw [← sub_one_mul, enorm_mul]
    have : ‖truncCutoff p R x - 1‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      have h0 := truncCutoff_nonneg p R x
      have h1 := truncCutoff_le_one p R x
      simpa [abs_le] using ⟨by linarith, by linarith⟩
    exact mul_le_of_le_one_left bot_le this
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (edist x p).toReal)] with R hR
    have hR0 : 0 < R := lt_of_le_of_lt (le_max_left _ _) hR
    have hmem : x ∈ Metric.eball p (ENNReal.ofReal R) := by
      rw [Metric.mem_eball, ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top_of_connected x p)]
      exact lt_of_le_of_lt (le_max_right _ _) hR
    simp [truncCutoff_eq_one hR0 hmem]

/-- **Bounded truncation**, conditional on a strict smooth approximation of `χ_E`: for `μ E < ⊤`,
`R > 0`, if `u_k` are smooth, `u_k → χ_E` in `L¹(M)` and `limsup ∫ |∇u_k| ≤ P(E)`, then
`|D(η_R χ_E)|(M) ≤ P(E) + μ(E)/R`. -/
theorem tvOpen_truncCutoff_indicator_le_of_approx (hμ : IsRiemannianVolume n M μ) {E : Set M}
    (hE : MeasurableSet E) (hEμ : μ E < ⊤) (p : M) {R : ℝ} (hR : 0 < R) {u : ℕ → M → ℝ}
    (hu : ∀ k, CMDiff ∞ (u k))
    (hL1 : Tendsto (fun k ↦ ∫⁻ x, ‖u k x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0))
    (hper : limsup (fun k ↦ ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) atTop ≤
      perimeter n μ E) :
    tvOpen n μ (fun x ↦ truncCutoff p R x * E.indicator (1 : M → ℝ) x) univ ≤
      perimeter n μ E + ENNReal.ofReal R⁻¹ * μ E := by
  have hint : Integrable (E.indicator (1 : M → ℝ)) μ :=
    (integrable_indicator_iff hE).2 (integrableOn_const hEμ.ne)
  have := tvOpen_mul_lipschitz_le_of_approx hμ hint (lipschitzWith_truncCutoff p hR)
    (truncCutoff_nonneg p R) (truncCutoff_le_one p R) hu hL1 hper
  rw [lintegral_enorm_indicator_one_cl hE] at this
  exact this

end TruncationL1

end RicciGeometry
