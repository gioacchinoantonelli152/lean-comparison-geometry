module

public import RicciGeometry.HeatMinimal.H10BridgeAux2
public import RicciGeometry.Analysis.WeakSobolevChain

/-!
# `H¹₀` chain rule, auxiliary lemmas

* `hm_integrableOn_sq_of_lintegral`, `hm_lintegral_sq_eq_ofReal`: passage between the real `L²(U)`
  integrals of `‖g‖²` and the extended-real integrals of `‖g‖ₑ²`;
* `hm_aesm_norm_rgrad_sub_sq`: `‖∇f - ∇g‖²` is a.e.-strongly measurable for arbitrary `f, g`;
* `hm_comp_smooth_tendsto`: the sequence form of the chain rule on a measurable set `U`, for a
  limit gradient `V` that is square integrable on `U` (the template
  `RicciGeometry.comp_smooth_tendsto` is stated on compact sets).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {U : Set M}

/-- `‖g‖² ∈ L¹(ν)` and `∫ ‖g‖² = (∫⁻ ‖g‖ₑ²).toReal` when the lintegral is finite. -/
theorem hm_integrableOn_sq_of_lintegral {F : M → Type*} [∀ x, NormedAddCommGroup (F x)]
    {ν : Measure M} {g : Π x, F x} (hm : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ 2) ν)
    (hfin : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν < ⊤) :
    Integrable (fun x ↦ ‖g x‖ ^ 2) ν ∧
      ∫ x, ‖g x‖ ^ 2 ∂ν = (∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν).toReal := by
  have e : ∀ x, ENNReal.ofReal (‖g x‖ ^ 2) = ‖g x‖ₑ ^ 2 := fun x ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · simpa [HasFiniteIntegral, enorm_pow] using hfin
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ sq_nonneg _) hm]
    simp_rw [e]

/-- `∫⁻ ‖g‖ₑ² = ofReal (∫ ‖g‖²)` when `‖g‖² ∈ L¹(ν)`. -/
theorem hm_lintegral_sq_eq_ofReal {F : M → Type*} [∀ x, NormedAddCommGroup (F x)]
    {ν : Measure M} {g : Π x, F x} (hi : Integrable (fun x ↦ ‖g x‖ ^ 2) ν) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Tail form of the passage from `∫⁻_U ‖g_k‖ₑ² → 0` to real integrals: once the lintegrals are
finite (from index `N` on), the shifted sequence `g_{k+N}` has `‖g‖² ∈ L¹(U)` and real integrals
tending to `0`. -/
theorem hm_tail_sq_tendsto {F : M → Type*} [∀ x, NormedAddCommGroup (F x)]
    {g : ℕ → Π x, F x} {N : ℕ}
    (hm : ∀ k, AEStronglyMeasurable (fun x ↦ ‖g k x‖ ^ 2) (μ.restrict U))
    (hfin : ∀ k, N ≤ k → ∫⁻ x in U, ‖g k x‖ₑ ^ 2 ∂μ < ⊤)
    (ht : Tendsto (fun k ↦ ∫⁻ x in U, ‖g k x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    (∀ k, Integrable (fun x ↦ ‖g (k + N) x‖ ^ 2) (μ.restrict U)) ∧
      Tendsto (fun k ↦ ∫ x in U, ‖g (k + N) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  refine ⟨fun k ↦ (hm_integrableOn_sq_of_lintegral (hm _) (hfin _ (Nat.le_add_left _ _))).1, ?_⟩
  have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ht.comp (tendsto_add_atTop_nat N)))
  rw [ENNReal.toReal_zero] at h
  refine h.congr fun k ↦ ?_
  exact ((hm_integrableOn_sq_of_lintegral (hm _) (hfin _ (Nat.le_add_left _ _))).2).symm

/-- The lintegrals tending to `0` are eventually finite. -/
theorem hm_exists_finite_of_tendsto {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    ∃ N, ∀ k, N ≤ k → f k < ⊤ :=
  eventually_atTop.1 (h.eventually (gt_mem_nhds ENNReal.zero_lt_top))

/-- `‖∇f - ∇g‖²` is a.e.-strongly measurable for arbitrary `f, g`. -/
theorem hm_aesm_norm_rgrad_sub_sq (f g : M → ℝ) {ν : Measure M} :
    AEStronglyMeasurable (fun x ↦ ‖rgrad (E := 𝔼 n) f x - rgrad (E := 𝔼 n) g x‖ ^ 2) ν := by
  have h := ((aestronglyMeasurable_norm_rgrad_sq (n := n) f (ν := ν)).sub
    ((aestronglyMeasurable_inner_rgrad (n := n) f g (μ := ν)).const_mul 2)).add
    (aestronglyMeasurable_norm_rgrad_sq (n := n) g (ν := ν))
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, norm_sub_sq_real]

/-- **Chain rule, sequence form, on a measurable set.** As `comp_smooth_tendsto`, with the compact
set replaced by a measurable set `K` and the hypothesis `∫⁻_K ‖V‖² < ∞`. -/
theorem hm_comp_smooth_tendsto {K : Set M} (hKm : MeasurableSet K)
    {u : M → ℝ} {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {w : ℕ → M → ℝ}
    (hw : ∀ k, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (w k))
    (h1 : Tendsto (fun k ↦ ∫⁻ x in K, ‖w k x - u x‖ₑ ^ 2 ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun k ↦ ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 ∂μ) atTop (𝓝 0))
    (hV2 : ∫⁻ x in K, ‖V x‖ₑ ^ 2 ∂μ < ⊤)
    (hu' : AEMeasurable u (μ.restrict K)) (hV' : AEMeasurable (fun x ↦ ‖V x‖ₑ) (μ.restrict K))
    {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {L : ℝ≥0} (hL : ∀ t, ‖deriv G t‖ ≤ L) :
    Tendsto (fun k ↦ ∫⁻ x in K, ‖G (w k x) - G (u x)‖ₑ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (fun x ↦ G (w k x)) x -
      deriv G (u x) • V x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hGd : Continuous (deriv G) := hG.continuous_deriv (by simp)
  have hGdL : ∀ t, ‖deriv G t‖ₑ ≤ L := fun t ↦ by
    rw [← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal (hL t)
  refine ⟨tendsto_lintegral_sq_of_le hKm (c := (L : ℝ≥0∞)) ENNReal.coe_ne_top
    (d := fun k x ↦ ‖w k x - u x‖ₑ) h1 fun k x _ ↦ enorm_sub_le_of_deriv_le hG hL _ _, ?_⟩
  have hwm : ∀ k, Measurable (w k) := fun k ↦ (hw k).continuous.measurable
  set b : ℕ → M → ℝ≥0∞ := fun k x ↦ (‖deriv G (w k x) - deriv G (u x)‖ₑ * ‖V x‖ₑ) ^ 2 with hb
  have hbm : ∀ k, AEMeasurable (b k) (μ.restrict K) := fun k ↦ by
    have : AEMeasurable (fun x ↦ ‖deriv G (w k x) - deriv G (u x)‖ₑ) (μ.restrict K) :=
      (((hGd.measurable.comp (hwm k)).aemeasurable).sub (hGd.measurable.comp_aemeasurable hu')).enorm
    exact (this.mul hV').pow_const 2
  have hbt : Tendsto (fun k ↦ ∫⁻ x in K, b k x ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, hms, hae⟩ := exists_ae_tendsto_of_lintegral_sq (f := fun k ↦ w (ns k)) (g := u)
      (fun k ↦ (hwm _).aemeasurable) hu' (h1.comp hns)
    have hfin : ∫⁻ x in K, (2 * L * ‖V x‖ₑ) ^ 2 ∂μ ≠ ⊤ := by
      have : ∀ x, (2 * (L : ℝ≥0∞) * ‖V x‖ₑ) ^ 2 = (2 * L) ^ 2 * ‖V x‖ₑ ^ 2 := fun x ↦ by ring
      simp only [this]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp)))]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp)))
        hV2.ne
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ.restrict K)
      (F := fun k ↦ b (ns (ms k))) (f := fun _ ↦ 0) (fun x ↦ (2 * L * ‖V x‖ₑ) ^ 2)
      (fun k ↦ hbm _) (fun k ↦ Eventually.of_forall fun x ↦ ?_) hfin ?_
    · exact ⟨ms, by simpa using this⟩
    · simp only [hb]
      gcongr
      calc ‖deriv G (w (ns (ms k)) x) - deriv G (u x)‖ₑ
          ≤ ‖deriv G (w (ns (ms k)) x)‖ₑ + ‖deriv G (u x)‖ₑ := enorm_sub_le
        _ ≤ L + L := add_le_add (hGdL _) (hGdL _)
        _ = 2 * L := by ring
    · filter_upwards [hae] with x hx
      have h3 : Tendsto (fun k ↦ deriv G (w (ns (ms k)) x)) atTop (𝓝 (deriv G (u x))) :=
        (hGd.tendsto _).comp hx
      have h4 : Tendsto (fun k ↦ ‖deriv G (w (ns (ms k)) x) - deriv G (u x)‖ₑ) atTop (𝓝 0) := by
        have := ((continuous_enorm (E := ℝ)).tendsto (deriv G (u x) - deriv G (u x))).comp
          (h3.sub_const (deriv G (u x)))
        simpa [Function.comp_def] using this
      have h5 := ENNReal.Tendsto.mul_const h4 (Or.inr (by simp : ‖V x‖ₑ ≠ ⊤))
      have h6 := ((ENNReal.continuous_pow 2).tendsto _).comp h5
      simpa [hb, Function.comp_def] using h6
  have hpt : ∀ k, ∀ x ∈ K, ‖rgrad (E := 𝔼 n) (fun x ↦ G (w k x)) x - deriv G (u x) • V x‖ₑ ^ 2 ≤
      2 * (L : ℝ≥0∞) ^ 2 * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 + 2 * b k x := by
    intro k x _
    have hw1 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 1 (w k) := (hw k).of_le (by simp)
    have hd : MDiffAt (w k) x := (hw1 x).mdifferentiableAt one_ne_zero
    rw [rgrad_comp ((hG.differentiable (by simp)) _) hd]
    have e : deriv G (w k x) • rgrad (E := 𝔼 n) (w k) x - deriv G (u x) • V x =
        deriv G (w k x) • (rgrad (E := 𝔼 n) (w k) x - V x) +
          (deriv G (w k x) - deriv G (u x)) • V x := by
      rw [smul_sub, sub_smul]; abel
    rw [e]
    calc _ ≤ (L * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ +
          ‖deriv G (w k x) - deriv G (u x)‖ₑ * ‖V x‖ₑ) ^ 2 := by
          gcongr
          refine enorm_add_le _ _ |>.trans (add_le_add ?_ ?_)
          · rw [enorm_smul]; gcongr; exact hGdL _
          · rw [enorm_smul]
      _ ≤ 2 * ((L * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ) ^ 2 +
          (‖deriv G (w k x) - deriv G (u x)‖ₑ * ‖V x‖ₑ) ^ 2) := ennreal_add_sq_le _ _
      _ = _ := by simp only [hb]; ring
  have hc1 : (2 * (L : ℝ≥0∞) ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hup : Tendsto (fun k ↦ 2 * (L : ℝ≥0∞) ^ 2 *
      ∫⁻ x in K, ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 ∂μ + 2 * ∫⁻ x in K, b k x ∂μ) atTop
      (𝓝 0) := by
    have a1 := ENNReal.Tendsto.const_mul h2 (Or.inr hc1)
    have a2 := ENNReal.Tendsto.const_mul hbt (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    simpa using a1.add a2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ ↦ bot_le)
    fun k ↦ ?_
  calc _ ≤ ∫⁻ x in K, (2 * (L : ℝ≥0∞) ^ 2 * ‖rgrad (E := 𝔼 n) (w k) x - V x‖ₑ ^ 2 +
        2 * b k x) ∂μ := setLIntegral_mono' hKm (hpt k)
    _ = _ := by
      rw [lintegral_add_right' _ ((hbm k).const_mul 2), lintegral_const_mul' _ _ hc1,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]

end RicciGeometry
