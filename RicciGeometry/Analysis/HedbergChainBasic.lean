module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Set averages: the link lemma, the endpoint and the telescoping step

Abstract metric-measure level (no curvature, no manifold). Used by
`RicciGeometry.Analysis.HedbergChain`.

* `abs_setAverage_sub_le_mul` (link lemma): `S ⊆ T`, `μ T ≤ K μ S`
  gives `|u_S − u_T| ≤ K ⨍_T |u − u_T|`;
* `tendsto_setAverage_of_continuousAt` (endpoint): averages over sets inside
  `B(x, t_i)`, `t_i → 0`, converge to `u x` when `u` is continuous at `x`;
* `ofReal_abs_sub_le_tsum` (telescoping, pure real analysis).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology NNReal

namespace RicciGeometry

section Averages

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The average over `S` minus a constant is bounded by the mean of the absolute value. -/
theorem abs_setAverage_sub_le {S : Set X} {u : X → ℝ} (c : ℝ) (hS0 : μ S ≠ 0) (hS : μ S ≠ ∞)
    (hu : IntegrableOn u S μ) :
    |⨍ y in S, u y ∂μ - c| ≤ (μ.real S)⁻¹ * ∫ y in S, |u y - c| ∂μ := by
  have hpos : 0 < μ.real S := ENNReal.toReal_pos hS0 hS
  have hc : IntegrableOn (fun _ : X ↦ c) S μ := integrableOn_const hS
  have h1 : ⨍ y in S, u y ∂μ - c = (μ.real S)⁻¹ * ∫ y in S, (u y - c) ∂μ := by
    rw [integral_sub hu hc, setIntegral_const, setAverage_eq, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hpos)]
  gcongr
  exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq (by simp)

/-- **B1, link lemma.** If `S ⊆ T` and `μ T ≤ K μ S`, then
`|u_S − u_T| ≤ K ⨍_T |u − u_T|`. -/
theorem abs_setAverage_sub_le_mul {S T : Set X} {u : X → ℝ} {K : ℝ≥0} (hST : S ⊆ T)
    (hS0 : μ S ≠ 0) (hT : μ T ≠ ∞) (hu : IntegrableOn u T μ)
    (hK : μ T ≤ (K : ℝ≥0∞) * μ S) :
    |⨍ y in S, u y ∂μ - ⨍ y in T, u y ∂μ| ≤
      K * ⨍ y in T, |u y - ⨍ z in T, u z ∂μ| ∂μ := by
  have hS : μ S ≠ ∞ := ne_top_of_le_ne_top hT (measure_mono hST)
  have hT0 : μ T ≠ 0 := fun h ↦ hS0 (measure_mono_null hST h)
  have hSpos : 0 < μ.real S := ENNReal.toReal_pos hS0 hS
  have hTpos : 0 < μ.real T := ENNReal.toReal_pos hT0 hT
  have hKr : μ.real T ≤ K * μ.real S := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hS) hK
    simpa [Measure.real, ENNReal.toReal_mul] using this
  have hint : Integrable (fun y ↦ |u y - ⨍ z in T, u z ∂μ|) (μ.restrict T) :=
    (hu.sub (integrableOn_const hT)).abs
  have hmono : ∫ y in S, |u y - ⨍ z in T, u z ∂μ| ∂μ ≤ ∫ y in T, |u y - ⨍ z in T, u z ∂μ| ∂μ :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hST)
  have hTe : ∫ y in T, |u y - ⨍ z in T, u z ∂μ| ∂μ =
      μ.real T * ⨍ y in T, |u y - ⨍ z in T, u z ∂μ| ∂μ :=
    (measure_smul_setAverage _ hT).symm
  have havg : 0 ≤ ⨍ y in T, |u y - ⨍ z in T, u z ∂μ| ∂μ := average_nonneg (fun _ ↦ abs_nonneg _)
  calc _ ≤ (μ.real S)⁻¹ * ∫ y in S, |u y - ⨍ z in T, u z ∂μ| ∂μ :=
        abs_setAverage_sub_le _ hS0 hS (hu.mono_set hST)
    _ ≤ (μ.real S)⁻¹ * (μ.real T * ⨍ y in T, |u y - ⨍ z in T, u z ∂μ| ∂μ) := by
        rw [← hTe]; gcongr
    _ ≤ (μ.real S)⁻¹ * ((K * μ.real S) * ⨍ y in T, |u y - ⨍ z in T, u z ∂μ| ∂μ) := by
        gcongr
    _ = _ := by field_simp

/-- Averages over `S` are within `ε` of `c` if `u` is within `ε` of `c` on `S`. -/
theorem abs_setAverage_sub_le_of_forall {S : Set X} {u : X → ℝ} {c ε : ℝ} (hS0 : μ S ≠ 0)
    (hS : μ S ≠ ∞) (hu : IntegrableOn u S μ) (hε : ∀ y ∈ S, |u y - c| ≤ ε) :
    |⨍ y in S, u y ∂μ - c| ≤ ε := by
  have hpos : 0 < μ.real S := ENNReal.toReal_pos hS0 hS
  refine (abs_setAverage_sub_le c hS0 hS hu).trans ?_
  have : ∫ y in S, |u y - c| ∂μ ≤ ε * μ.real S := by
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun y ↦ |u y - c|)
      (lt_top_iff_ne_top.2 hS) (C := ε) (fun y hy ↦ by simpa using hε y hy)
    exact (le_abs_self _).trans (by simpa using this)
  calc _ ≤ (μ.real S)⁻¹ * (ε * μ.real S) := by gcongr
    _ = ε := by field_simp

end Averages

section Endpoint

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- **B2, endpoint.** If `u` is continuous at `x` and `S i ⊆ B(x, t_i)` with `t_i → 0`, then the
averages `u_{S i}` converge to `u x`. -/
theorem tendsto_setAverage_of_continuousAt {u : X → ℝ} {x : X} (hu : ContinuousAt u x)
    {S : ℕ → Set X} {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hS : ∀ i, S i ⊆ Metric.eball x (ENNReal.ofReal (t i)))
    (hS0 : ∀ i, μ (S i) ≠ 0) (hSt : ∀ i, μ (S i) ≠ ∞) (hi : ∀ i, IntegrableOn u (S i) μ) :
    Tendsto (fun i ↦ ⨍ y in S i, u y ∂μ) atTop (𝓝 (u x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnhds : {y | |u y - u x| < ε / 2} ∈ 𝓝 x := by
    have := hu.eventually (Metric.ball_mem_nhds (u x) (half_pos hε))
    exact Filter.mem_of_superset this fun y hy ↦ by simpa [Real.dist_eq] using hy
  obtain ⟨δ, hδ, hsub⟩ := EMetric.mem_nhds_iff.1 hnhds
  have hev : ∀ᶠ i in atTop, ENNReal.ofReal (t i) < δ := by
    have h0 : Tendsto (fun i ↦ ENNReal.ofReal (t i)) atTop (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal ht)
    exact h0.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun i hi' ↦ ?_⟩
  rw [Real.dist_eq]
  have := abs_setAverage_sub_le_of_forall (c := u x) (ε := ε / 2) (hS0 i) (hSt i) (hi i)
    (fun y hy ↦ (hsub (Metric.eball_subset_eball (hN i hi').le (hS i hy))).le)
  linarith

end Endpoint

section Telescope

/-- **B3, telescoping (real core).** Let `v_i = u_{B_i}` and `w_i = u_{B̃_i}` with
`|v_i − w_i| ≤ a_i`, `|v_{i+1} − w_i| ≤ a_i` and `v_i → c`. Then
`|c − v_0| ≤ ∑ 2 a_i` in `[0, ∞]`. -/
theorem ofReal_abs_sub_le_tsum {v w a : ℕ → ℝ} {c : ℝ} (h1 : ∀ i, |v i - w i| ≤ a i)
    (h2 : ∀ i, |v (i + 1) - w i| ≤ a i) (hv : Tendsto v atTop (𝓝 c)) :
    ENNReal.ofReal |c - v 0| ≤ ∑' i, ENNReal.ofReal (2 * a i) := by
  have ha : ∀ i, 0 ≤ a i := fun i ↦ (abs_nonneg _).trans (h1 i)
  have hstep : ∀ i, |v i - v (i + 1)| ≤ 2 * a i := fun i ↦ by
    calc |v i - v (i + 1)| = |(v i - w i) + (w i - v (i + 1))| := by ring_nf
      _ ≤ |v i - w i| + |w i - v (i + 1)| := abs_add_le _ _
      _ ≤ a i + a i := by rw [abs_sub_comm (w i)]; exact add_le_add (h1 i) (h2 i)
      _ = 2 * a i := by ring
  have hpart : ∀ N, |v 0 - v N| ≤ ∑ i ∈ Finset.range N, 2 * a i := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      calc |v 0 - v (N + 1)| = |(v 0 - v N) + (v N - v (N + 1))| := by ring_nf
        _ ≤ |v 0 - v N| + |v N - v (N + 1)| := abs_add_le _ _
        _ ≤ _ := by rw [Finset.sum_range_succ]; exact add_le_add ih (hstep N)
  have hle : ∀ N, ENNReal.ofReal |v 0 - v N| ≤ ∑' i, ENNReal.ofReal (2 * a i) := fun N ↦ by
    calc ENNReal.ofReal |v 0 - v N| ≤ ENNReal.ofReal (∑ i ∈ Finset.range N, 2 * a i) :=
          ENNReal.ofReal_le_ofReal (hpart N)
      _ = ∑ i ∈ Finset.range N, ENNReal.ofReal (2 * a i) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by have := ha i; positivity
      _ ≤ _ := sum_le_tsum _
  have hlim : Tendsto (fun N ↦ ENNReal.ofReal |v 0 - v N|) atTop (𝓝 (ENNReal.ofReal |v 0 - c|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hv))
  rw [abs_sub_comm]
  exact le_of_tendsto' hlim hle

end Telescope

end RicciGeometry
