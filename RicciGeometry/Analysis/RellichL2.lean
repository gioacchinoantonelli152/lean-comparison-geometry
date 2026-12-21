module

public import RicciGeometry.Analysis.RellichL2Basic
public import RicciGeometry.Analysis.KolmogorovRiesz

/-!
# Euclidean Rellich compactness in `L²`

On `V = EuclideanSpace ℝ (Fin n)` with Lebesgue measure: smooth functions `u k` supported in a
fixed closed ball `closedBall 0 R`, with `∫ (u k)² ≤ B` and `∫ ‖fderiv ℝ (u k)‖² ≤ B` (the
operator norm of the Fréchet derivative equals the norm of the gradient), have a subsequence that
is Cauchy in `L²` (`exists_strictMono_integral_sq_cauchy`).

Proof. For a fixed scale `m` the mollifications `ρ_m ⋆ u k` are equibounded, equi-Lipschitz and
supported in a fixed compact set, so Arzelà–Ascoli
(`KolmogorovRiesz.exists_strictMono_uniformCauchy`) gives a uniformly (hence `L²`) Cauchy
subsequence; the mollification error is at most `B/(m+1)²`
(`RellichL2.lintegral_sq_mollify_sub_le`, `RellichL2.lintegral_sq_translate_le`); the diagonal
subsequence (`KolmogorovRiesz.exists_diag_subseq`) and an `ε/9` argument conclude.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff
open IntermediateCurvature.PDE

namespace RicciGeometry

namespace RellichL2

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

theorem measurable_ofReal_of_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ} (hf : Continuous f) :
    Measurable fun x ↦ ENNReal.ofReal (f x) := hf.measurable.ennreal_ofReal

/-- Integrals of squares of continuous compactly supported functions as lower integrals. -/
theorem ofReal_integral_sq {f : (𝔼 n) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ENNReal.ofReal (∫ x, f x ^ 2) = ∫⁻ x, ENNReal.ofReal (f x ^ 2) := by
  have hi : Integrable fun x ↦ f x ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun x ↦ f x ^ 2) (hf.pow 2)
      (hc.comp_left (g := fun y : ℝ ↦ y ^ 2) (by simp))
  exact ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x ↦ sq_nonneg _)

/-- Data for the Rellich argument. -/
structure Data (n : ℕ) (R B : ℝ) (u : ℕ → (𝔼 n) → ℝ) : Prop where
  smooth : ∀ k, ContDiff ℝ ∞ (u k)
  supp : ∀ k x, x ∉ closedBall (0 : 𝔼 n) R → u k x = 0
  l2 : ∀ k, ∫ x, u k x ^ 2 ≤ B
  grad : ∀ k, ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ≤ B

namespace Data

variable {R B : ℝ} {u : ℕ → (𝔼 n) → ℝ}

theorem compact (hu : Data n R B u) (k : ℕ) : HasCompactSupport (u k) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : 𝔼 n) R) (hu.supp k)

theorem cont (hu : Data n R B u) (k : ℕ) : Continuous (u k) :=
  (hu.smooth k).continuous

theorem integrable (hu : Data n R B u) (k : ℕ) : Integrable (u k) :=
  (hu.cont k).integrable_of_hasCompactSupport (hu.compact k)

theorem hB (hu : Data n R B u) : 0 ≤ B :=
  (integral_nonneg fun x ↦ sq_nonneg _).trans (hu.l2 0)

theorem l1 (hu : Data n R B u) (k : ℕ) :
    ∫ t, ‖u k t‖ ≤ (volume.real (closedBall (0 : 𝔼 n) R) + B) / 2 := by
  have hsq : Integrable fun t ↦ u k t ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun t ↦ u k t ^ 2) ((hu.cont k).pow 2)
      ((hu.compact k).comp_left (g := fun y : ℝ ↦ y ^ 2) (by simp))
  have hind : Integrable ((closedBall (0 : 𝔼 n) R).indicator fun _ ↦ (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall (0 : 𝔼 n) R).measure_lt_top.ne)
  have hg : Integrable fun t ↦
      ((closedBall (0 : 𝔼 n) R).indicator (fun _ ↦ (1 : ℝ)) t + u k t ^ 2) / 2 :=
    (hind.add hsq).div_const _
  calc ∫ t, ‖u k t‖
      ≤ ∫ t, ((closedBall (0 : 𝔼 n) R).indicator (fun _ ↦ (1 : ℝ)) t + u k t ^ 2) / 2 := by
        refine integral_mono (hu.integrable k).norm hg fun t ↦ ?_
        by_cases ht : t ∈ closedBall (0 : 𝔼 n) R
        · rw [indicator_of_mem ht, Real.norm_eq_abs]
          nlinarith [sq_abs (u k t), sq_nonneg (|u k t| - 1)]
        · simp [indicator_of_notMem ht, hu.supp k t ht]
    _ = (volume.real (closedBall (0 : 𝔼 n) R) + ∫ t, u k t ^ 2) / 2 := by
        rw [integral_div, integral_add hind hsq,
          integral_indicator_const (1 : ℝ) measurableSet_closedBall, smul_eq_mul, mul_one]
    _ ≤ _ := by linarith [hu.l2 k]

theorem fderiv_compact (hu : Data n R B u) (k : ℕ) : HasCompactSupport (fderiv ℝ (u k)) :=
  (hu.compact k).fderiv (𝕜 := ℝ)

theorem lintegral_grad (hu : Data n R B u) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (u k) x‖ ^ 2) ≤ ENNReal.ofReal B := by
  have hc : Continuous fun x ↦ ‖fderiv ℝ (u k) x‖ ^ 2 :=
    ((hu.smooth k).continuous_fderiv (by simp)).norm.pow 2
  have hcs : HasCompactSupport fun x ↦ ‖fderiv ℝ (u k) x‖ ^ 2 :=
    (hu.fderiv_compact k).norm.comp_left (g := fun y : ℝ ↦ y ^ 2) (by simp)
  have hi : Integrable fun x ↦ ‖fderiv ℝ (u k) x‖ ^ 2 := hc.integrable_of_hasCompactSupport hcs
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal (hu.grad k)

/-- Mollification error at scale `m`. -/
theorem lintegral_mollify_err (hu : Data n R B u) (k m : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((mollify m (u k) x - u k x) ^ 2)
      ≤ ENNReal.ofReal (B * (1 / ((m : ℝ) + 1)) ^ 2) := by
  refine lintegral_sq_mollify_sub_le (hu.cont k) (hu.compact k) m fun h hh ↦ ?_
  refine (lintegral_sq_translate_le (hu.smooth k) h).trans ?_
  rw [mul_comm B, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hu.lintegral_grad k)
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

/-- Fixed scale `m`: a subsequence whose `m`-th mollifications are `L²`-Cauchy. -/
theorem exists_subseq_cauchy_mollify_sq (hu : Data n R B u) (m : ℕ) (ψ : ℕ → ℕ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫⁻ x, ENNReal.ofReal ((mollify m (u (ψ (σ k))) x - mollify m (u (ψ (σ l))) x) ^ 2) < ε := by
  obtain ⟨Bm, hBm⟩ := MollifyL1.exists_abs_mollify_le_mul_integral (V := 𝔼 n) m
  obtain ⟨Lm, hLm⟩ := MollifyL1.exists_abs_mollify_sub_le_mul_integral (V := 𝔼 n) m
  set C : Set (𝔼 n) := closedBall 0 R with hCdef
  have hC : IsCompact C := isCompact_closedBall _ _
  set K := cthickening (1 / ((m : ℝ) + 1)) C with hKdef
  have hK : IsCompact K := hC.cthickening
  have hvc : ∀ k, Continuous (mollify m (u (ψ k))) := fun k ↦
    (contDiff_mollify (hu.integrable _).locallyIntegrable m).continuous
  set M := (volume.real C + B) / 2
  obtain ⟨σ, hσ, hunif⟩ := KolmogorovRiesz.exists_strictMono_uniformCauchy hK
    (fun k ↦ mollify m (u (ψ k))) hvc
    (fun k x hx ↦ mollify_eq_zero (hu.supp (ψ k)) m hx) (B := |Bm| * |M|) (L := |Lm| * |M|)
    (fun k x ↦ by
      refine (hBm _ (hu.integrable _) x).trans ?_
      calc Bm * ∫ t, ‖u (ψ k) t‖ ≤ |Bm| * ∫ t, ‖u (ψ k) t‖ := by
            gcongr; exact le_abs_self _
        _ ≤ |Bm| * M := by gcongr; exact hu.l1 _
        _ ≤ |Bm| * |M| := by gcongr; exact le_abs_self _)
    (fun k x y ↦ by
      refine (hLm _ (hu.integrable _) x y).trans ?_
      rw [dist_eq_norm]
      have h0 : 0 ≤ ‖x - y‖ := norm_nonneg _
      calc Lm * (∫ t, ‖u (ψ k) t‖) * ‖x - y‖ ≤ |Lm| * (∫ t, ‖u (ψ k) t‖) * ‖x - y‖ := by
            gcongr; exact le_abs_self _
        _ ≤ |Lm| * M * ‖x - y‖ := by gcongr; exact hu.l1 _
        _ ≤ |Lm| * |M| * ‖x - y‖ := by gcongr; exact le_abs_self _)
  refine ⟨σ, hσ, fun ε hε ↦ ?_⟩
  obtain ⟨η0, hη0, hlt⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (hK.measure_lt_top (μ := (volume : Measure (𝔼 n)))).ne hε.ne'
  obtain ⟨N, hN⟩ := hunif (Real.sqrt η0) (Real.sqrt_pos.2 (by exact_mod_cast hη0))
  refine ⟨N, fun k hk l hl ↦ ?_⟩
  have hle : ∀ x, ENNReal.ofReal ((mollify m (u (ψ (σ k))) x - mollify m (u (ψ (σ l))) x) ^ 2)
      ≤ K.indicator (fun _ ↦ (η0 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have h1 := hN k hk l hl x
      have h2 : (mollify m (u (ψ (σ k))) x - mollify m (u (ψ (σ l))) x) ^ 2 ≤ (η0 : ℝ) := by
        calc _ = |mollify m (u (ψ (σ k))) x - mollify m (u (ψ (σ l))) x| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.sqrt η0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = η0 := Real.sq_sqrt (by positivity)
      calc _ ≤ ENNReal.ofReal (η0 : ℝ) := ENNReal.ofReal_le_ofReal h2
        _ = η0 := ENNReal.ofReal_coe_nnreal
    · simp [mollify_eq_zero (hu.supp _) m hx]
  calc ∫⁻ x, ENNReal.ofReal ((mollify m (u (ψ (σ k))) x - mollify m (u (ψ (σ l))) x) ^ 2)
      ≤ ∫⁻ x, K.indicator (fun _ ↦ (η0 : ℝ≥0∞)) x := lintegral_mono hle
    _ = η0 * volume K := lintegral_indicator_const hK.measurableSet _
    _ < ε := hlt

/-- `L²`-Cauchy subsequence, in `lintegral` form. -/
theorem exists_strictMono_lintegral_sq_cauchy (hu : Data n R B u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫⁻ x, ENNReal.ofReal ((u (φ k) x - u (φ l) x) ^ 2) < ε := by
  let Q : ℕ → (ℕ → ℕ) → Prop := fun m f ↦ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
    ∫⁻ x, ENNReal.ofReal ((mollify m (u (f k)) x - mollify m (u (f l)) x) ^ 2) < ε
  have hmono : ∀ m f σ, Q m f → StrictMono σ → Q m (f ∘ σ) := by
    intro m f σ hQ hσ ε hε
    obtain ⟨N, hN⟩ := hQ ε hε
    exact ⟨N, fun k hk l hl ↦ hN _ (hk.trans (hσ.id_le k)) _ (hl.trans (hσ.id_le l))⟩
  have hstep : ∀ m ψ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Q m (ψ ∘ σ) := fun m ψ ↦ by
    obtain ⟨σ, hσ, h⟩ := hu.exists_subseq_cauchy_mollify_sq m ψ
    exact ⟨σ, hσ, h⟩
  obtain ⟨φ, hφ, hQφ⟩ := KolmogorovRiesz.exists_diag_subseq Q hmono hstep
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  have hδ : (0 : ℝ≥0∞) < ε / 9 := ENNReal.div_pos hε.ne' (by simp)
  have hsc : ∀ᶠ m : ℕ in atTop, ENNReal.ofReal (B * (1 / ((m : ℝ) + 1)) ^ 2) < ε / 9 := by
    have h1 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (B * (1 / ((m : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
      have : Tendsto (fun m : ℕ ↦ B * (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 (B * 0 ^ 2)) :=
        tendsto_const_nhds.mul ((tendsto_one_div_add_atTop_nhds_zero_nat).pow 2)
      simpa using ENNReal.tendsto_ofReal this
    exact h1.eventually (gt_mem_nhds hδ)
  obtain ⟨m, hm⟩ := hsc.exists
  obtain ⟨N, hN⟩ := hQφ m (ε / 9) hδ
  refine ⟨N + m, fun k hk l hl ↦ ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + m := ⟨k - m, by omega⟩
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + m := ⟨l - m, by omega⟩
  have hmid := hN k' (by omega) l' (by omega)
  set a := φ (k' + m)
  set b := φ (l' + m)
  have hcm : ∀ c, Continuous (mollify m (u c)) := fun c ↦
    (contDiff_mollify (hu.integrable c).locallyIntegrable m).continuous
  have hpt : ∀ x, ENNReal.ofReal ((u a x - u b x) ^ 2) ≤ 3 *
      (ENNReal.ofReal ((mollify m (u a) x - u a x) ^ 2)
        + ENNReal.ofReal ((mollify m (u a) x - mollify m (u b) x) ^ 2)
        + ENNReal.ofReal ((mollify m (u b) x - u b x) ^ 2)) := by
    intro x
    set p := mollify m (u a) x - u a x
    set q := mollify m (u a) x - mollify m (u b) x
    set r := mollify m (u b) x - u b x
    have hr : (u a x - u b x) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by
      have : u a x - u b x = -p + q + r := by simp only [p, q, r]; ring
      rw [this]; nlinarith [sq_nonneg (-p - q), sq_nonneg (-p - r), sq_nonneg (q - r)]
    calc ENNReal.ofReal ((u a x - u b x) ^ 2) ≤ ENNReal.ofReal (3 * (p ^ 2 + q ^ 2 + r ^ 2)) :=
          ENNReal.ofReal_le_ofReal hr
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num
  have m1 : ∀ c, Measurable fun x ↦ ENNReal.ofReal ((mollify m (u c) x - u c x) ^ 2) := fun c ↦
    measurable_ofReal_of_continuous (((hcm c).sub (hu.cont c)).pow 2)
  have m2 : Measurable fun x ↦ ENNReal.ofReal ((mollify m (u a) x - mollify m (u b) x) ^ 2) :=
    measurable_ofReal_of_continuous (((hcm a).sub (hcm b)).pow 2)
  calc ∫⁻ x, ENNReal.ofReal ((u a x - u b x) ^ 2)
      ≤ ∫⁻ x, 3 * (ENNReal.ofReal ((mollify m (u a) x - u a x) ^ 2)
        + ENNReal.ofReal ((mollify m (u a) x - mollify m (u b) x) ^ 2)
        + ENNReal.ofReal ((mollify m (u b) x - u b x) ^ 2)) := lintegral_mono hpt
    _ = 3 * ((∫⁻ x, ENNReal.ofReal ((mollify m (u a) x - u a x) ^ 2))
        + (∫⁻ x, ENNReal.ofReal ((mollify m (u a) x - mollify m (u b) x) ^ 2))
        + (∫⁻ x, ENNReal.ofReal ((mollify m (u b) x - u b x) ^ 2))) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ (m1 b),
          lintegral_add_right _ m2]
    _ < 3 * (ε / 9 + ε / 9 + ε / 9) := by
        rw [mul_comm 3, mul_comm 3 (ε / 9 + ε / 9 + ε / 9)]
        refine ENNReal.mul_lt_mul_left (by norm_num) (by simp) ?_
        exact ENNReal.add_lt_add (ENNReal.add_lt_add ((hu.lintegral_mollify_err a m).trans_lt hm)
            hmid) ((hu.lintegral_mollify_err b m).trans_lt hm)
    _ = 9 * (ε / 9) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by simp)

end Data

/-- **Euclidean Rellich compactness in `L²`.** Let `u k : ℝⁿ → ℝ` be smooth, vanishing outside
`closedBall 0 R`, with `∫ (u k)² ≤ B` and `∫ ‖fderiv ℝ (u k)‖² ≤ B` (the operator norm of the
derivative is the norm of the gradient). Then a subsequence is Cauchy in `L²`. -/
theorem exists_strictMono_integral_sq_cauchy {R B : ℝ} {u : ℕ → (𝔼 n) → ℝ}
    (hsm : ∀ k, ContDiff ℝ ∞ (u k))
    (hsupp : ∀ k x, x ∉ closedBall (0 : 𝔼 n) R → u k x = 0)
    (hl2 : ∀ k, ∫ x, u k x ^ 2 ≤ B) (hgrad : ∀ k, ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x, (u (φ k) x - u (φ l) x) ^ 2 < ε := by
  have hu : Data n R B u := ⟨hsm, hsupp, hl2, hgrad⟩
  obtain ⟨φ, hφ, h⟩ := hu.exists_strictMono_lintegral_sq_cauchy
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := h (ENNReal.ofReal ε) (by simpa using hε)
  refine ⟨N, fun k hk l hl ↦ ?_⟩
  have hc : Continuous fun x ↦ u (φ k) x - u (φ l) x := (hu.cont _).sub (hu.cont _)
  have hcs : HasCompactSupport fun x ↦ u (φ k) x - u (φ l) x := (hu.compact _).sub (hu.compact _)
  have := hN k hk l hl
  rw [← ofReal_integral_sq hc hcs] at this
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 this

end RellichL2

end RicciGeometry
