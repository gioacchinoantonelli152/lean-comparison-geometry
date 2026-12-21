module

public import RicciGeometry.Analysis.SobolevBall
public import RicciGeometry.Comparison.SeparatedNet

/-!
# Theorem 15.3: the global Sobolev inequality

Lecture notes, p. 87. `M` complete, `Ric ≥ (n−1)k`, `k ≤ 0`, `|B_1(x)| ≥ v > 0` for all `x`. Then
`(∫_M |u|^{n/(n−1)})^{(n−1)/n} ≤ C(n,k,v) (∫_M |∇u| + ∫_M |u|)` for `u ∈ C_c^∞(M)`.

Proof (the printed proof, in `ℝ≥0∞`): a countable maximal `1`-separated net `{x_i}` gives the
cover `M = ⋃ B_1(x_i)`; Exercise 15.4 on each unit ball (inequality (9) with `μ(B_1) ≥ v`);
`ℓ^q ≤ ℓ¹`; bounded overlap, `∑ χ_{B_1(x_i)} ≤ overlapConst n k`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

/-- The constant of Theorem 15.3. -/
def globalSobConst (n : ℕ) (k v : ℝ) : ℝ :=
  overlapConst n k * v ^ (-(1 : ℝ) / n) * max (sobPoincConst n k) 1

/-- `ℓ^q ≤ ℓ¹` for `q ≥ 1` in `ℝ≥0∞`. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} (a : ι → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    ∑' i, a i ^ q ≤ (∑' i, a i) ^ q := by
  set A := ∑' i, a i with hA
  have hq1 : (0 : ℝ) ≤ q - 1 := by linarith
  have hpt : ∀ i, a i ^ q = a i * a i ^ (q - 1) := fun i ↦ by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq1, ENNReal.rpow_one]
  calc ∑' i, a i ^ q = ∑' i, a i * a i ^ (q - 1) := tsum_congr hpt
    _ ≤ ∑' i, a i * A ^ (q - 1) :=
        tsum_le_tsum fun i ↦ by gcongr; exact le_tsum _ i
    _ = A * A ^ (q - 1) := ENNReal.tsum_mul_right
    _ = A ^ q := by
        conv_rhs => rw [show q = 1 + (q - 1) by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq1, ENNReal.rpow_one]

/-- Bounded overlap for lower integrals: `∑_s ∫⁻_{B_1(s)} h ≤ N ∫⁻ h`. -/
theorem tsum_lintegral_eball_le {α : Type*} [MeasurableSpace α] [PseudoEMetricSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} {S : Set α} (hS : S.Countable) {N : ℝ≥0∞}
    (hN : ∀ x : α, ∑' s : S, (eball (s : α) 1).indicator (1 : α → ℝ≥0∞) x ≤ N)
    {h : α → ℝ≥0∞} (hh : Measurable h) :
    ∑' s : S, ∫⁻ x in eball (s : α) 1, h x ∂μ ≤ N * ∫⁻ x, h x ∂μ := by
  have := hS.to_subtype
  have e : ∀ s : S, ∫⁻ x in eball (s : α) 1, h x ∂μ =
      ∫⁻ x, (eball (s : α) 1).indicator h x ∂μ := fun s ↦
    (lintegral_indicator isOpen_eball.measurableSet _).symm
  simp_rw [e]
  rw [← lintegral_tsum fun s ↦ (hh.indicator isOpen_eball.measurableSet).aemeasurable,
    ← lintegral_const_mul _ hh]
  refine lintegral_mono fun x ↦ ?_
  have : ∀ s : S, (eball (s : α) 1).indicator h x =
      (eball (s : α) 1).indicator (1 : α → ℝ≥0∞) x * h x := fun s ↦ by
    by_cases hx : x ∈ eball (s : α) 1 <;> simp [hx]
  simp_rw [this]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (hN x) _

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Theorem 15.3** (lecture notes, p. 87), the global Sobolev inequality. -/
theorem global_sobolev [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ x : M, ENNReal.ofReal v ≤ μ (eball x 1))
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (hus : HasCompactSupport u) :
    (∫ x, |u x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
      globalSobConst n k v * (∫ x, ‖rgrad (E := 𝔼 n) u x‖ ∂μ + ∫ x, |u x| ∂μ) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1) with hqd
  have hq1 : 1 ≤ q := one_le_hedbergExp hn
  have hq0 : 0 < q := by linarith
  have hqinv : 1 / q = ((n : ℝ) - 1) / n := one_div_div _ _
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨S, hSc, hSsep, hScov⟩ := exists_countable_separated_cover (n := n) M
  have := hSc.to_subtype
  set C := max (sobPoincConst n k) 1 with hC
  have hC0 : 1 ≤ C := le_max_right _ _
  set c : ℝ := v ^ (-(1 : ℝ) / n) * C with hcd
  set N := overlapConst n k with hNd
  have hN0 : 0 < N := overlapConst_pos n k
  have hc0 : 0 ≤ c := by positivity
  -- global integrability
  have hgc := continuous_norm_rgrad hu
  have hgs : HasCompactSupport fun y ↦ ‖rgrad (E := 𝔼 n) u y‖ :=
    hus.mono' fun y hy ↦ by
      by_contra h
      exact hy (norm_rgrad_eq_zero_of_notMem_tsupport h)
  have hgi : Integrable (fun y ↦ ‖rgrad (E := 𝔼 n) u y‖) μ :=
    hgc.integrable_of_hasCompactSupport hgs
  have hui : Integrable u μ := hu.continuous.integrable_of_hasCompactSupport hus
  have hai : Integrable (fun x ↦ |u x|) μ := hui.abs
  have huqc : Continuous fun x ↦ |u x| ^ q :=
    (continuous_abs.comp hu.continuous).rpow_const fun _ ↦ Or.inr hq0.le
  have huqs : HasCompactSupport fun x ↦ |u x| ^ q :=
    hus.mono' fun x hx ↦ by
      by_contra h
      exact hx (by simp [image_eq_zero_of_notMem_tsupport h, Real.zero_rpow hq0.ne'])
  have hqi : Integrable (fun x ↦ |u x| ^ q) μ := huqc.integrable_of_hasCompactSupport huqs
  set L := ∫⁻ x, ENNReal.ofReal (|u x| ^ q) ∂μ with hL
  set LG := ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ with hLG
  set LI := ∫⁻ x, ENNReal.ofReal |u x| ∂μ with hLI
  set G := ∫ x, ‖rgrad (E := 𝔼 n) u x‖ ∂μ with hG
  set I := ∫ x, |u x| ∂μ with hI
  set Q := ∫ x, |u x| ^ q ∂μ with hQ
  have hG0 : 0 ≤ G := integral_nonneg fun _ ↦ norm_nonneg _
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hQ0 : 0 ≤ Q := integral_nonneg fun x ↦ by positivity
  have eL : ENNReal.ofReal Q = L := ofReal_integral_eq_lintegral_ofReal hqi
    (ae_of_all _ fun x ↦ by positivity)
  have eLG : ENNReal.ofReal G = LG := ofReal_integral_eq_lintegral_ofReal hgi
    (ae_of_all _ fun x ↦ norm_nonneg _)
  have eLI : ENNReal.ofReal I = LI := ofReal_integral_eq_lintegral_ofReal hai
    (ae_of_all _ fun x ↦ abs_nonneg _)
  -- per-ball inequality (9)
  have hball : ∀ s : S, (∫⁻ x in eball (s : M) 1, ENNReal.ofReal (|u x| ^ q) ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal c * ((∫⁻ x in eball (s : M) 1, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ) +
        ∫⁻ x in eball (s : M) 1, ENNReal.ofReal |u x| ∂μ) := by
    intro s
    obtain ⟨hIq, hineq⟩ := sobolev_ball hn hk hRic hμ (s : M) (R := 1) one_pos hu
    simp only [ENNReal.ofReal_one, one_pow, mul_one] at hIq hineq
    have hBfin : μ (eball (s : M) 1) ≠ ⊤ := by
      simpa using measure_eball_lt_top_of_connected hμ (s : M) 1
    have hgB : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) u y‖) (eball (s : M) 1) μ := hgi.integrableOn
    have haB : IntegrableOn (fun x ↦ |u x|) (eball (s : M) 1) μ := hai.integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hIq (ae_of_all _ fun x ↦ by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hgB (ae_of_all _ fun x ↦ norm_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal haB (ae_of_all _ fun x ↦ abs_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg isOpen_eball.measurableSet
        fun x _ ↦ by positivity) (one_div_nonneg.2 hq0.le), hqinv,
      ← ENNReal.ofReal_add (setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ norm_nonneg _)
        (setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    refine hineq.trans ?_
    set V := μ.real (eball (s : M) 1) with hVd
    set G' := ∫ x in eball (s : M) 1, ‖rgrad (E := 𝔼 n) u x‖ ∂μ
    set I' := ∫ x in eball (s : M) 1, |u x| ∂μ
    have hG' : 0 ≤ G' := setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ norm_nonneg _
    have hI' : 0 ≤ I' := setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ abs_nonneg _
    have hVv : v ≤ V := (ENNReal.ofReal_le_iff_le_toReal hBfin).1 (hvol s)
    have hw0 : 0 < v ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hv _
    have hw : v ^ ((1 : ℝ) / n) ≤ V ^ ((1 : ℝ) / n) :=
      Real.rpow_le_rpow hv.le hVv (by positivity)
    have h1 : 1 / V ^ ((1 : ℝ) / n) ≤ 1 / v ^ ((1 : ℝ) / n) := one_div_le_one_div_of_le hw0 hw
    have hCs : sobPoincConst n k ≤ C := le_max_left _ _
    have hCp := sobPoincConst_pos n k
    have hcv : c = C * (1 / v ^ ((1 : ℝ) / n)) := by
      rw [hcd, neg_div, Real.rpow_neg hv.le]; field_simp
    have hVp : 0 ≤ 1 / V ^ ((1 : ℝ) / n) := by positivity
    calc sobPoincConst n k / V ^ ((1 : ℝ) / n) * G' + 1 / V ^ ((1 : ℝ) / n) * I'
        = sobPoincConst n k * (1 / V ^ ((1 : ℝ) / n)) * G' + 1 / V ^ ((1 : ℝ) / n) * I' := by ring
      _ ≤ C * (1 / v ^ ((1 : ℝ) / n)) * G' + C * (1 / v ^ ((1 : ℝ) / n)) * I' := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul hCs h1 hVp (hCp.le.trans hCs)) hG')
            (mul_le_mul_of_nonneg_right
              (h1.trans (le_mul_of_one_le_left (by positivity) hC0)) hI')
      _ = c * (G' + I') := by rw [hcv]; ring
  have hU : (Set.univ : Set M) = ⋃ s : S, eball (s : M) 1 := by
    ext x
    obtain ⟨s, hs, hx⟩ := hScov x
    simp only [mem_univ, mem_iUnion, true_iff]
    exact ⟨⟨s, hs⟩, hx⟩
  have hLq : L ≤ ∑' s : S, ∫⁻ x in eball (s : M) 1, ENNReal.ofReal (|u x| ^ q) ∂μ :=
    calc L = ∫⁻ x in Set.univ, ENNReal.ofReal (|u x| ^ q) ∂μ := (setLIntegral_univ _).symm
      _ = ∫⁻ x in ⋃ s : S, eball (s : M) 1, ENNReal.ofReal (|u x| ^ q) ∂μ := by rw [← hU]
      _ ≤ _ := lintegral_iUnion_le _ _
  have hov : ∀ x : M, ∑' s : S, (eball (s : M) 1).indicator (1 : M → ℝ≥0∞) x ≤
      ENNReal.ofReal N :=
    tsum_indicator_eball_le_overlapConst (by omega) hk hRic hμ hSsep
  have hmG : Measurable fun x ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ :=
    ENNReal.measurable_ofReal.comp hgc.measurable
  have hmI : Measurable fun x ↦ ENNReal.ofReal |u x| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.comp hu.continuous).measurable
  have hsumG := tsum_lintegral_eball_le (μ := μ) hSc hov hmG
  have hsumI := tsum_lintegral_eball_le (μ := μ) hSc hov hmI
  have hK : L ≤ (ENNReal.ofReal (c * N) * (LG + LI)) ^ q :=
    calc L ≤ ∑' s : S, ∫⁻ x in eball (s : M) 1, ENNReal.ofReal (|u x| ^ q) ∂μ := hLq
      _ = ∑' s : S, ((∫⁻ x in eball (s : M) 1, ENNReal.ofReal (|u x| ^ q) ∂μ) ^ (1 / q)) ^ q :=
          tsum_congr fun s ↦ by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ (∑' s : S, (∫⁻ x in eball (s : M) 1, ENNReal.ofReal (|u x| ^ q) ∂μ) ^ (1 / q)) ^ q :=
          tsum_rpow_le_rpow_tsum _ hq1
      _ ≤ (∑' s : S, ENNReal.ofReal c *
            ((∫⁻ x in eball (s : M) 1, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ) +
              ∫⁻ x in eball (s : M) 1, ENNReal.ofReal |u x| ∂μ)) ^ q :=
          ENNReal.rpow_le_rpow (tsum_le_tsum hball) hq0.le
      _ = (ENNReal.ofReal c * ((∑' s : S, ∫⁻ x in eball (s : M) 1,
              ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ) +
            ∑' s : S, ∫⁻ x in eball (s : M) 1, ENNReal.ofReal |u x| ∂μ)) ^ q := by
          rw [ENNReal.tsum_mul_left, tsum_add]
      _ ≤ (ENNReal.ofReal c * (ENNReal.ofReal N * LG + ENNReal.ofReal N * LI)) ^ q := by
          gcongr
      _ = _ := by rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hc0]
  have hfin : L ^ (1 / q) ≤ ENNReal.ofReal (c * N) * (LG + LI) :=
    calc L ^ (1 / q) ≤ ((ENNReal.ofReal (c * N) * (LG + LI)) ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hK (one_div_nonneg.2 hq0.le)
      _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  rw [← eL, ENNReal.ofReal_rpow_of_nonneg hQ0 (one_div_nonneg.2 hq0.le), ← eLG, ← eLI,
    ← ENNReal.ofReal_add hG0 hI0, ← ENNReal.ofReal_mul (by positivity)] at hfin
  have hres := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
  rw [← hqinv]
  calc Q ^ (1 / q) ≤ c * N * (G + I) := hres
    _ = globalSobConst n k v * (G + I) := by
        unfold globalSobConst; rw [hcd, hNd, hC]; ring

end RicciGeometry
