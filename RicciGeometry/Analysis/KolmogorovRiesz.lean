module

public import RicciGeometry.Analysis.KolmogorovRieszAux
public import RicciGeometry.Analysis.MollifyL1

/-!
# Kolmogorov–Riesz, Cauchy-subsequence form

On `ℝⁿ`: continuous functions `w k`
vanishing off a fixed compact set `C`, with `∫⁻ ‖w k‖ₑ ≤ B` and the translation bound
`∫⁻ ‖w k (· + h) − w k‖ₑ ≤ T ‖h‖ₑ` have a subsequence that is Cauchy in `L¹`
(`exists_strictMono_lintegral_cauchy`).

Proof. For a fixed scale `m` the mollifications `ρ_m ⋆ w k` are equibounded, equi-Lipschitz and
supported in `cthickening (1/(m+1)) C`, so Arzelà–Ascoli gives a uniformly (hence `L¹`) Cauchy
subsequence (`exists_subseq_cauchy_mollify`); the mollification error is at most `T/(m+1)`
(`MollifyL1.lintegral_enorm_mollify_sub_le`); the diagonal subsequence
(`KolmogorovRiesz.exists_diag_subseq`) and an `ε/3` argument conclude.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Metric Function
open scoped ENNReal NNReal Topology
open IntermediateCurvature.PDE

namespace RicciGeometry

namespace KolmogorovRiesz

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

theorem integrable_of_continuous_of_compact {w : (𝔼 n) → ℝ} {C : Set (𝔼 n)} (hC : IsCompact C)
    (hcont : Continuous w) (hsupp : ∀ x, x ∉ C → w x = 0) : Integrable w :=
  hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro' hC hC.isClosed hsupp)

/-- Fixed scale `m`: every sequence of functions as in the theorem has a subsequence whose
`m`-th mollifications are `L¹`-Cauchy. -/
theorem exists_subseq_cauchy_mollify {w : ℕ → (𝔼 n) → ℝ} {C : Set (𝔼 n)} (hC : IsCompact C)
    (hcont : ∀ k, Continuous (w k)) (hsupp : ∀ k x, x ∉ C → w k x = 0) {B : ℝ≥0}
    (hB : ∀ k, ∫⁻ x, ‖w k x‖ₑ ≤ B) (m : ℕ) (ψ : ℕ → ℕ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫⁻ x, ‖mollify m (w (ψ (σ k))) x - mollify m (w (ψ (σ l))) x‖ₑ < ε := by
  have hint : ∀ k, Integrable (w k) := fun k ↦
    integrable_of_continuous_of_compact hC (hcont k) (hsupp k)
  have hI : ∀ k, ∫ t, ‖w k t‖ ≤ B := by
    intro k
    rw [integral_norm_eq_lintegral_enorm (hint k).aestronglyMeasurable]
    have := ENNReal.toReal_mono ENNReal.coe_ne_top (hB k)
    simpa using this
  obtain ⟨Bm, hBm⟩ := MollifyL1.exists_abs_mollify_le_mul_integral (V := 𝔼 n) m
  obtain ⟨Lm, hLm⟩ := MollifyL1.exists_abs_mollify_sub_le_mul_integral (V := 𝔼 n) m
  set K := cthickening (1 / ((m : ℝ) + 1)) C with hKdef
  have hK : IsCompact K := hC.cthickening
  have hvc : ∀ k, Continuous (mollify m (w (ψ k))) := fun k ↦
    (contDiff_mollify (hint _).locallyIntegrable m).continuous
  obtain ⟨σ, hσ, hu⟩ := exists_strictMono_uniformCauchy hK
    (fun k ↦ mollify m (w (ψ k))) hvc
    (fun k x hx ↦ mollify_eq_zero (hsupp (ψ k)) m hx) (B := |Bm| * B) (L := |Lm| * B)
    (fun k x ↦ by
      refine (hBm _ (hint _) x).trans ?_
      calc Bm * ∫ t, ‖w (ψ k) t‖ ≤ |Bm| * ∫ t, ‖w (ψ k) t‖ := by
            gcongr; exact le_abs_self _
        _ ≤ |Bm| * B := by gcongr; exact hI _)
    (fun k x y ↦ by
      refine (hLm _ (hint _) x y).trans ?_
      rw [dist_eq_norm]
      have h0 : 0 ≤ ‖x - y‖ := norm_nonneg _
      calc Lm * (∫ t, ‖w (ψ k) t‖) * ‖x - y‖ ≤ |Lm| * (∫ t, ‖w (ψ k) t‖) * ‖x - y‖ := by
            gcongr; exact le_abs_self _
        _ ≤ |Lm| * B * ‖x - y‖ := by gcongr; exact hI _)
  refine ⟨σ, hσ, fun ε hε ↦ ?_⟩
  obtain ⟨η, hη, hlt⟩ := ENNReal.exists_nnreal_pos_mul_lt (hK.measure_lt_top (μ := (volume : Measure (𝔼 n)))).ne hε.ne'
  obtain ⟨N, hN⟩ := hu η hη
  refine ⟨N, fun k hk l hl ↦ ?_⟩
  have hle : ∀ x, ‖mollify m (w (ψ (σ k))) x - mollify m (w (ψ (σ l))) x‖ₑ
      ≤ K.indicator (fun _ ↦ (η : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hN k hk l hl x)
    · simp [mollify_eq_zero (hsupp _) m hx]
  calc ∫⁻ x, ‖mollify m (w (ψ (σ k))) x - mollify m (w (ψ (σ l))) x‖ₑ
      ≤ ∫⁻ x, K.indicator (fun _ ↦ (η : ℝ≥0∞)) x := lintegral_mono hle
    _ = η * volume K := lintegral_indicator_const hK.measurableSet _
    _ < ε := hlt

/-- **Kolmogorov–Riesz, Cauchy-subsequence form** (K2). -/
theorem exists_strictMono_lintegral_cauchy {w : ℕ → (𝔼 n) → ℝ} {C : Set (𝔼 n)}
    (hC : IsCompact C) (hcont : ∀ k, Continuous (w k)) (hsupp : ∀ k x, x ∉ C → w k x = 0)
    {B T : ℝ≥0} (hB : ∀ k, ∫⁻ x, ‖w k x‖ₑ ≤ B)
    (hT : ∀ k (h : 𝔼 n), ∫⁻ x, ‖w k (x + h) - w k x‖ₑ ≤ T * ‖h‖ₑ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫⁻ x, ‖w (φ k) x - w (φ l) x‖ₑ < ε := by
  have hint : ∀ k, Integrable (w k) := fun k ↦
    integrable_of_continuous_of_compact hC (hcont k) (hsupp k)
  let Q : ℕ → (ℕ → ℕ) → Prop := fun m f ↦ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
    ∫⁻ x, ‖mollify m (w (f k)) x - mollify m (w (f l)) x‖ₑ < ε
  have hmono : ∀ m f σ, Q m f → StrictMono σ → Q m (f ∘ σ) := by
    intro m f σ hQ hσ ε hε
    obtain ⟨N, hN⟩ := hQ ε hε
    exact ⟨N, fun k hk l hl ↦ hN _ (hk.trans (hσ.id_le k)) _ (hl.trans (hσ.id_le l))⟩
  have hstep : ∀ m ψ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Q m (ψ ∘ σ) := fun m ψ ↦ by
    obtain ⟨σ, hσ, h⟩ := exists_subseq_cauchy_mollify hC hcont hsupp hB m ψ
    exact ⟨σ, hσ, h⟩
  obtain ⟨φ, hφ, hQφ⟩ := exists_diag_subseq Q hmono hstep
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  have hε3 : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  -- choose the scale
  have hsc : ∀ᶠ m : ℕ in atTop, (T : ℝ≥0∞) * ENNReal.ofReal (1 / ((m : ℝ) + 1)) < ε / 3 := by
    have h1 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.coe_ne_top : _ ∨ (T : ℝ≥0∞) ≠ ⊤)
    rw [mul_zero] at h2
    exact h2.eventually (gt_mem_nhds hε3)
  obtain ⟨m, hm⟩ := hsc.exists
  have herr : ∀ k, ∫⁻ x, ‖mollify m (w k) x - w k x‖ₑ < ε / 3 := by
    intro k
    refine lt_of_le_of_lt (MollifyL1.lintegral_enorm_mollify_sub_le (hint k) m
      (T := (T : ℝ≥0∞) * ENNReal.ofReal (1 / ((m : ℝ) + 1))) fun h hh ↦ ?_) hm
    refine (hT k h).trans (mul_le_mul' le_rfl ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hh
  obtain ⟨N, hN⟩ := hQφ m (ε / 3) hε3
  refine ⟨N + m, fun k hk l hl ↦ ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + m := ⟨k - m, by omega⟩
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + m := ⟨l - m, by omega⟩
  have hmid := hN k' (by omega) l' (by omega)
  set a := φ (k' + m)
  set b := φ (l' + m)
  have hm1 : ∀ x, ‖w a x - w b x‖ₑ ≤ ‖mollify m (w a) x - w a x‖ₑ
      + ‖mollify m (w a) x - mollify m (w b) x‖ₑ + ‖mollify m (w b) x - w b x‖ₑ := by
    intro x
    calc ‖w a x - w b x‖ₑ
        = ‖(w a x - mollify m (w a) x) + (mollify m (w a) x - mollify m (w b) x)
            + (mollify m (w b) x - w b x)‖ₑ := by congr 1; ring
      _ ≤ _ := (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
      _ = _ := by rw [enorm_sub_rev (w a x)]
  have hmeas : ∀ k, Measurable fun x ↦ ‖mollify m (w k) x - w k x‖ₑ := fun k ↦
    (((contDiff_mollify (hint k).locallyIntegrable m).continuous.sub (hcont k)).measurable).enorm
  have hmeas2 : Measurable fun x ↦ ‖mollify m (w a) x - mollify m (w b) x‖ₑ :=
    ((((contDiff_mollify (hint a).locallyIntegrable m).continuous).sub
      (contDiff_mollify (hint b).locallyIntegrable m).continuous).measurable).enorm
  calc ∫⁻ x, ‖w a x - w b x‖ₑ
      ≤ ∫⁻ x, (‖mollify m (w a) x - w a x‖ₑ
        + ‖mollify m (w a) x - mollify m (w b) x‖ₑ + ‖mollify m (w b) x - w b x‖ₑ) :=
        lintegral_mono hm1
    _ = (∫⁻ x, ‖mollify m (w a) x - w a x‖ₑ) + (∫⁻ x, ‖mollify m (w a) x - mollify m (w b) x‖ₑ)
          + (∫⁻ x, ‖mollify m (w b) x - w b x‖ₑ) := by
        rw [lintegral_add_right _ (hmeas b), lintegral_add_right _ hmeas2]
    _ < ε / 3 + ε / 3 + ε / 3 :=
        ENNReal.add_lt_add (ENNReal.add_lt_add (herr a) hmid) (herr b)
    _ = ε := ENNReal.add_thirds ε

end KolmogorovRiesz

end RicciGeometry
