module

public import RicciGeometry.HeatMinimal.LimitFields

/-!
# The minimal heat kernel: initial condition and minimality

* `minHeatKer_initial` (field `initial` of `IsHeatKernel`): for `φ` smooth with compact
  support take `k` with `tsupport φ ∪ {y} ⊆ Ω k`, a cutoff `χ` (`0 ≤ χ ≤ 1`, `χ = 1` near
  `closure (Ω k)`, `tsupport χ ⊆ U := Ω (k + 1)`) and `c ≥ |φ|`. Then `ψ± = cχ ± φ ≥ 0` are test
  functions on `U`, and with `H = minHeatKer ≥ p_U ≥ 0`, `∫ H(·, y, t) ≤ 1`:
  `∫ p_U ψ₊ - c ≤ ∫ Hψ₊ - c ∫ Hχ = ∫ Hφ = c ∫ Hχ - ∫ Hψ₋ ≤ c - ∫ p_U ψ₋`;
  both bounds tend to `φ(y)` by the interior initial condition of `p_U`.
* `minHeatKer_le` (minimality): `p_k ≤ H'` for every positive fundamental solution `H'`, by the
  comparison theorem with `W = M` and `h = H'(·, y, ·)`, using exactly the fields `smooth`, `pos`,
  `heat`, `initial` of `IsFundamentalSolution`; then take the supremum.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- An integrable function times a test function is integrable. -/
theorem hm_integrable_mul_test {F : M → ℝ} (hF : Integrable F μ) {V : Set M} {g : M → ℝ}
    (hg : IsTestFnOn (𝔼 n) V g) : Integrable (fun x ↦ F x * g x) μ := by
  obtain ⟨B, hB⟩ := hg.2.1.exists_bound_of_continuous hg.1.continuous
  exact hF.mul_bdd hg.1.continuous.aestronglyMeasurable (ae_of_all _ hB)

variable [ConnectedSpace M] [SigmaCompactSpace M] {Ω : ℕ → Set M}

/-- **Initial condition** (field `initial` of `IsHeatKernel`). -/
theorem minHeatKer_initial (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω) :
    ∀ y (φ : M → ℝ), ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      Tendsto (fun t ↦ ∫ x, minHeatKer hμ Ω x y t * φ x ∂μ) (𝓝[>] 0) (𝓝 (φ y)) := by
  intro y φ hφ hφc
  obtain ⟨k, hk⟩ := hΩ.2 _ (hφc.isCompact.union isCompact_singleton)
  obtain ⟨hUo, -, hUc, -⟩ := hΩ.1 (k + 1)
  obtain ⟨χ, hχs, hχc, hχU, hχ01, W, -, hKW, hχ1⟩ :=
    exists_cutoff_manifold (E := 𝔼 n) (hΩ.1 k).2.2.1 hUo (hΩ.1 k).2.2.2
  have hKU : tsupport φ ∪ {y} ⊆ Ω (k + 1) :=
    hk.trans (subset_closure.trans (hΩ.1 k).2.2.2)
  have hyU : y ∈ Ω (k + 1) := hKU (Or.inr rfl)
  have hχy : χ y = 1 := hχ1 y (hKW (subset_closure (hk (Or.inr rfl))))
  obtain ⟨c, hc⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc y)
  have hφχ : ∀ x, |φ x| ≤ c * χ x := fun x ↦ by
    by_cases hx : φ x = 0
    · rw [hx, abs_zero]; exact mul_nonneg hc0 (hχ01 x).1
    · rw [hχ1 x (hKW (subset_closure (hk (Or.inl (subset_tsupport φ hx))))), mul_one]
      exact (Real.norm_eq_abs _ ▸ hc x)
  set T := mTestSubmodule (𝔼 n) (Ω (k + 1))
  have hχT : IsTestFnOn (𝔼 n) (Ω (k + 1)) χ := ⟨hχs, hχc, hχU⟩
  have hφT : IsTestFnOn (𝔼 n) (Ω (k + 1)) φ := ⟨hφ, hφc, fun z hz ↦ hKU (Or.inl hz)⟩
  have hPT : IsTestFnOn (𝔼 n) (Ω (k + 1)) (fun x ↦ c * χ x + φ x) :=
    T.add_mem (T.smul_mem c hχT) hφT
  have hNT : IsTestFnOn (𝔼 n) (Ω (k + 1)) (fun x ↦ c * χ x - φ x) :=
    T.sub_mem (T.smul_mem c hχT) hφT
  have hP0 : ∀ x, 0 ≤ c * χ x + φ x := fun x ↦ by linarith [neg_abs_le (φ x), hφχ x]
  have hN0 : ∀ x, 0 ≤ c * χ x - φ x := fun x ↦ by linarith [le_abs_self (φ x), hφχ x]
  have key : ∀ t, 0 < t →
      (∫ x, hmHeatKer hμ (Ω (k + 1)) x y t * (c * χ x + φ x) ∂μ) - c ≤
          ∫ x, minHeatKer hμ Ω x y t * φ x ∂μ ∧
        ∫ x, minHeatKer hμ Ω x y t * φ x ∂μ ≤
          c - ∫ x, hmHeatKer hμ (Ω (k + 1)) x y t * (c * χ x - φ x) ∂μ := by
    intro t ht
    have hHi := minHeatKer_integrable hμ hΩ y t ht
    have hpi := hmHeatKer_integrable hμ hUo hUc y ht
    have hpH : ∀ x, hmHeatKer hμ (Ω (k + 1)) x y t ≤ minHeatKer hμ Ω x y t := fun x ↦
      hmHeatKer_le_minHeatKer hμ hΩ (k + 1) x y t
    have hH0 : ∀ x, 0 ≤ minHeatKer hμ Ω x y t := fun x ↦ minHeatKer_nonneg hμ hΩ x y t
    have hHχ : ∫ x, minHeatKer hμ Ω x y t * χ x ∂μ ≤ 1 :=
      (integral_mono (hm_integrable_mul_test hHi hχT) hHi fun x ↦
        mul_le_of_le_one_right (hH0 x) (hχ01 x).2).trans (minHeatKer_mass_le hμ hΩ y t ht)
    have hcχ : c * ∫ x, minHeatKer hμ Ω x y t * χ x ∂μ ≤ c := mul_le_of_le_one_right hc0 hHχ
    have hsplitP : ∫ x, minHeatKer hμ Ω x y t * φ x ∂μ =
        (∫ x, minHeatKer hμ Ω x y t * (c * χ x + φ x) ∂μ) -
          c * ∫ x, minHeatKer hμ Ω x y t * χ x ∂μ := by
      rw [← integral_const_mul, ← integral_sub (hm_integrable_mul_test hHi hPT)
        ((hm_integrable_mul_test hHi hχT).const_mul c)]
      congr 1; funext x; ring
    have hsplitN : ∫ x, minHeatKer hμ Ω x y t * φ x ∂μ =
        c * (∫ x, minHeatKer hμ Ω x y t * χ x ∂μ) -
          ∫ x, minHeatKer hμ Ω x y t * (c * χ x - φ x) ∂μ := by
      rw [← integral_const_mul, ← integral_sub ((hm_integrable_mul_test hHi hχT).const_mul c)
        (hm_integrable_mul_test hHi hNT)]
      congr 1; funext x; ring
    have hmP : ∫ x, hmHeatKer hμ (Ω (k + 1)) x y t * (c * χ x + φ x) ∂μ ≤
        ∫ x, minHeatKer hμ Ω x y t * (c * χ x + φ x) ∂μ :=
      integral_mono (hm_integrable_mul_test hpi hPT) (hm_integrable_mul_test hHi hPT) fun x ↦
        mul_le_mul_of_nonneg_right (hpH x) (hP0 x)
    have hmN : ∫ x, hmHeatKer hμ (Ω (k + 1)) x y t * (c * χ x - φ x) ∂μ ≤
        ∫ x, minHeatKer hμ Ω x y t * (c * χ x - φ x) ∂μ :=
      integral_mono (hm_integrable_mul_test hpi hNT) (hm_integrable_mul_test hHi hNT) fun x ↦
        mul_le_mul_of_nonneg_right (hpH x) (hN0 x)
    constructor <;> linarith
  have hlimP := (hmHeatKer_initial hμ hUo hUc hyU hPT).sub_const c
  have hlimN := (hmHeatKer_initial hμ hUo hUc hyU hNT).const_sub c
  simp only [hχy, mul_one, add_sub_cancel_left, sub_sub_cancel] at hlimP hlimN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimP hlimN ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using (key t ht).1
  · filter_upwards [self_mem_nhdsWithin] with t ht using (key t ht).2

/-- **Minimality**: `minHeatKer` lies below every positive fundamental solution. -/
theorem minHeatKer_le (hμ : IsRiemannianVolume n M μ) (hΩ : IsHmExhaustion Ω)
    (H' : M → M → ℝ → ℝ) (hH' : IsFundamentalSolution n μ H') :
    ∀ x y t, 0 < t → minHeatKer hμ Ω x y t ≤ H' x y t := by
  intro x y t ht
  unfold minHeatKer
  refine ciSup_le fun k ↦ ?_
  obtain ⟨hUo, -, hUc, -⟩ := hΩ.1 k
  by_cases hxy : x ∈ Ω k ∧ y ∈ Ω k
  · have hsm : ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun q : (M × M) × ℝ ↦ H' q.1.1 q.1.2 q.2) (((univ : Set M) ×ˢ (univ : Set M)) ×ˢ Ioi 0) := by
      rw [univ_prod_univ]; exact hH'.smooth
    exact hmHeatKer_le_of_solution hμ hUo hUc isOpen_univ (subset_univ _) hxy.2
      (h := fun z s ↦ H' z y s) (hm_contMDiffOn_slice_snd (mem_univ y) hsm)
      (fun z _ s hs ↦ (hH'.pos z y s hs).le) (fun z _ s hs ↦ hH'.heat z y s hs)
      (fun φ hφ ↦ hH'.initial y φ hφ.1 hφ.2.1) x hxy.1 t ht
  · rw [hmHeatKer_eq_zero hμ (fun h ↦ hxy ⟨h.1, h.2.1⟩)]
    exact (hH'.pos x y t ht).le

end RicciGeometry
