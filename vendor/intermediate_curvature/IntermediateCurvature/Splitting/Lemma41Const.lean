module

public import IntermediateCurvature.Splitting.SegmentFrame
public import IntermediateCurvature.Splitting.QS
public import IntermediateCurvature.Splitting.Prop22Core
public import IntermediateCurvature.Analysis.ChengYauPoisson

/-!
# Lemma 4.1: constants and auxiliary lemmas (split-and-prop44 §4.5 F1b, part 1)

* the explicit universe-free constants `l41R`, `l41Alpha`, `l41C`, `l41Eta`, `l41Theta`, `l41W`,
  **`δs41`**, **`L41`** of Lemma 4.1 and their positivity/range facts (`δs41_le`, `le_L41`);
* `l41_small_arith`: the AG-1 smallness hypothesis of `exists_splitFrame_of_segment` at the
  scales of Lemma 4.1;
* `isGeodesicSpace_withLp_of_isGeodesicSpace`: `V × Y` (`ℓ²`) is geodesic when `Y` is;
* `rhess_add_const_l41`, `ricciGE_mono_l41`;
* `splitDefect1_le_splitExcess`: pointwise AM–GM `splitDefect1 ≤ splitExcess/(2λ) + λ/2 (m² + m t²/r²)`.

The proof of Lemma 4.1 is in `Splitting/Lemma41.lean`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Constants -/

/-- The QS radius `R = qsRad n (k+1) (CP22 n) ε⁻¹ (ε/7)`. -/
def l41R (n k : ℕ) (ε : ℝ) : ℝ := qsRad n (k + 1) (CP22 n) ε⁻¹ (ε / 7)

/-- The QS admissible defect `α = qsAlpha n (k+1) (CP22 n) ε⁻¹ (ε/7)`. -/
def l41Alpha (n k : ℕ) (ε : ℝ) : ℝ := qsAlpha n (k + 1) (CP22 n) ε⁻¹ (ε / 7)

/-- The AM–GM constant `C = (k+1)² + 4(k+1)/R²`. -/
def l41C (n k : ℕ) (ε : ℝ) : ℝ := ((k : ℝ) + 1) ^ 2 + 4 * ((k : ℝ) + 1) / l41R n k ε ^ 2

/-- The Prop 2.2 accuracy `η = α²/C`. -/
def l41Eta (n k : ℕ) (ε : ℝ) : ℝ := l41Alpha n k ε ^ 2 / l41C n k ε

/-- The frame parameter `ϑ = coreEps n (k+1) η / 121`. -/
def l41Theta (n k : ℕ) (ε : ℝ) : ℝ := coreEps n (k + 1) (l41Eta n k ε) / 121

/-- The Abresch–Gromoll budget `W = 20 n R ϑ^{n+1} / 2^{n+2}`. -/
def l41W (n k : ℕ) (ε : ℝ) : ℝ :=
  20 * n * l41R n k ε * l41Theta n k ε ^ (n + 1) / 2 ^ (n + 2)

/-- **The Ricci/GH threshold `δ_s(n,k,ε)` of Lemma 4.1.** -/
def δs41 (n k : ℕ) (ε : ℝ) : ℝ :=
  min (1 / 2) (min (l41Alpha n k ε) (min (4 * coreEps n (k + 1) (l41Eta n k ε) / l41R n k ε ^ 2)
    (min (l41Theta n k ε * l41R n k ε / 200) (min (1 / (1600 * n * l41R n k ε ^ 2))
      (min ((l41W n k ε / (2400 * l41R n k ε ^ 2)) ^ 2 / n) (l41W n k ε / 27))))))

/-- **The segment length `L(n,k,ε)` of Lemma 4.1.** -/
def L41 (n k : ℕ) (ε : ℝ) : ℝ :=
  ε⁻¹ + 1 + 10 ^ 6 * l41R n k ε / l41Theta n k ε +
    4 * l41R n k ε * coreL n (k + 1) (l41Eta n k ε) + 38400 * l41R n k ε ^ 2 * n / l41W n k ε

section ConstFacts

variable {n k : ℕ} {ε : ℝ}

lemma l41R_pos (hε : 0 < ε) : 0 < l41R n k ε := by
  have hA : (0 : ℝ) < ε⁻¹ := inv_pos.2 hε
  have hR : (0 : ℝ) ≤ ε⁻¹ + 1 := by linarith
  have := qsRp_pos (k := k + 1) (CP22_pos n).le hR (qsRg_nonneg n hA (ε / 7))
  unfold l41R qsRad qsRad5
  positivity

lemma l41Alpha_pos (hε : 0 < ε) : 0 < l41Alpha n k ε := by
  have hA : (0 : ℝ) < ε⁻¹ := inv_pos.2 hε
  have hθ : (0 : ℝ) < ε / 7 := by positivity
  have hK := CP22_pos n
  have hR : (0 : ℝ) ≤ ε⁻¹ + 1 := by linarith
  have hRg := qsRg_nonneg n hA (ε / 7)
  have hε' := qsEps_pos n ε⁻¹ hθ
  have hRp := qsRp_pos (k := k + 1) hK.le hR hRg
  have hr := qsCell_pos (k := k + 1) hK.le hR hRg hε'
  have hW := one_le_qsW (k := k + 1) hK.le hR hRg
  have hC := qsCBG_pos (k := k + 1) n hK.le hR hRg hε'
  have hs := (segConst_pos (n - 1) (-1)).le
  unfold l41Alpha qsAlpha qsAlpha5 qsRad5
  refine lt_min (by positivity) (lt_min (div_pos hr (by positivity)) (div_pos (by positivity)
    (by positivity)))

lemma l41C_pos (hε : 0 < ε) : 0 < l41C n k ε := by
  have := l41R_pos (n := n) (k := k) hε
  unfold l41C; positivity

lemma l41Eta_pos (hε : 0 < ε) : 0 < l41Eta n k ε := by
  have := l41Alpha_pos (n := n) (k := k) hε
  have := l41C_pos (n := n) (k := k) hε
  unfold l41Eta; positivity

lemma l41Theta_pos (hε : 0 < ε) : 0 < l41Theta n k ε := by
  have := coreEps_pos (n := n) (k := k + 1) (l41Eta_pos (n := n) (k := k) hε)
  unfold l41Theta; positivity

lemma l41Theta_le_one (n k : ℕ) (ε : ℝ) : l41Theta n k ε ≤ 1 := by
  have := coreEps_le_one n (k + 1) (l41Eta n k ε)
  unfold l41Theta; linarith

lemma l41W_pos (hn : 1 ≤ n) (hε : 0 < ε) : 0 < l41W n k ε := by
  have := l41R_pos (n := n) (k := k) hε
  have := l41Theta_pos (n := n) (k := k) hε
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold l41W; positivity

lemma δs41_pos (hn : 1 ≤ n) (hε : 0 < ε) : 0 < δs41 n k ε := by
  have hR := l41R_pos (n := n) (k := k) hε
  have hα := l41Alpha_pos (n := n) (k := k) hε
  have hc := coreEps_pos (n := n) (k := k + 1) (l41Eta_pos (n := n) (k := k) hε)
  have hϑ := l41Theta_pos (n := n) (k := k) hε
  have hW := l41W_pos (k := k) hn hε
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold δs41
  exact lt_min (by norm_num) (lt_min hα (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))

lemma δs41_lt_one (n k : ℕ) (ε : ℝ) : δs41 n k ε < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

lemma lt_L41 (hn : 1 ≤ n) (hε : 0 < ε) : ε⁻¹ < L41 n k ε := by
  have hR := l41R_pos (n := n) (k := k) hε
  have hϑ := l41Theta_pos (n := n) (k := k) hε
  have hW := l41W_pos (k := k) hn hε
  have hL := coreL_pos n (k + 1) (l41Eta n k ε)
  have : 0 ≤ 10 ^ 6 * l41R n k ε / l41Theta n k ε := by positivity
  have : 0 ≤ 4 * l41R n k ε * coreL n (k + 1) (l41Eta n k ε) := by positivity
  have : 0 ≤ 38400 * l41R n k ε ^ 2 * n / l41W n k ε := by positivity
  unfold L41; linarith

/-- The individual bounds packed in `δs41`. -/
lemma δs41_le (n k : ℕ) (ε : ℝ) : δs41 n k ε ≤ l41Alpha n k ε ∧
    δs41 n k ε ≤ 4 * coreEps n (k + 1) (l41Eta n k ε) / l41R n k ε ^ 2 ∧
    δs41 n k ε ≤ l41Theta n k ε * l41R n k ε / 200 ∧
    δs41 n k ε ≤ 1 / (1600 * n * l41R n k ε ^ 2) ∧
    δs41 n k ε ≤ (l41W n k ε / (2400 * l41R n k ε ^ 2)) ^ 2 / n ∧
    δs41 n k ε ≤ l41W n k ε / 27 := by
  unfold δs41
  refine ⟨(min_le_right _ _).trans (min_le_left _ _), ?_, ?_, ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))

/-- The individual lower bounds packed in `L41`. -/
lemma le_L41 (hn : 1 ≤ n) (hε : 0 < ε) : 10 ^ 6 * l41R n k ε / l41Theta n k ε ≤ L41 n k ε ∧
    4 * l41R n k ε * coreL n (k + 1) (l41Eta n k ε) ≤ L41 n k ε ∧
    38400 * l41R n k ε ^ 2 * n / l41W n k ε ≤ L41 n k ε ∧ 0 < L41 n k ε := by
  have hR := l41R_pos (n := n) (k := k) hε
  have hϑ := l41Theta_pos (n := n) (k := k) hε
  have hW := l41W_pos (k := k) hn hε
  have hL := coreL_pos n (k + 1) (l41Eta n k ε)
  have h1 : 0 ≤ 10 ^ 6 * l41R n k ε / l41Theta n k ε := by positivity
  have h2 : 0 ≤ 4 * l41R n k ε * coreL n (k + 1) (l41Eta n k ε) := by positivity
  have h3 : 0 ≤ 38400 * l41R n k ε ^ 2 * n / l41W n k ε := by positivity
  have h4 : 0 < ε⁻¹ := inv_pos.2 hε
  unfold L41
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end ConstFacts

/-! ### Arithmetic of the Abresch–Gromoll smallness -/

/-- The AG-1 smallness of `exists_splitFrame_of_segment` at `r = Rs/2`, `ℓ = Ls`, `δ = δ_s s`,
`κ = δ_s/s²`, from `L W ≥ 38400 R² n`, `n δ_s ≤ (W/(2400R²))²`, `27 δ_s ≤ W` and
`2^{n+2} W = 20 n R ϑ^{n+1}`. -/
lemma l41_small_arith {n : ℕ} (hn : 2 ≤ n) {R L W δs s ϑ : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hW : 0 < W) (hδ : 0 ≤ δs) (hs : 0 < s) (hLW : 38400 * R ^ 2 * n ≤ L * W)
    (hδ1 : n * δs ≤ (W / (2400 * R ^ 2)) ^ 2) (hδ2 : 27 * δs ≤ W)
    (hWdef : 2 ^ (n + 2) * W = 20 * n * R * ϑ ^ (n + 1)) :
    2 ^ (n + 2) * (agTau n (L * s / 16) (δs / s ^ 2) * (40 * (R * s / 2)) ^ 2 + 9 * (δs * s)) ≤
      n * ϑ ^ (n + 1) * (40 * (R * s / 2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnR : (0 : ℝ) < n := by linarith
  set X := W / (2400 * R ^ 2) with hX
  have hX0 : 0 ≤ X := by positivity
  have hsq : √(((n : ℝ) - 1) * (δs / s ^ 2)) ≤ X / s := by
    rw [show X / s = √((X / s) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hag : agTau n (L * s / 16) (δs / s ^ 2) * (40 * (R * s / 2)) ^ 2 ≤
      W * s / 3 + W * s / 3 := by
    unfold agTau
    have e1 : 2 * (((n : ℝ) - 1) / (L * s / 16) + √(((n : ℝ) - 1) * (δs / s ^ 2))) *
        (40 * (R * s / 2)) ^ 2 =
        12800 * ((n : ℝ) - 1) * R ^ 2 * s / L +
          800 * R ^ 2 * s ^ 2 * √(((n : ℝ) - 1) * (δs / s ^ 2)) := by
      field_simp; ring
    rw [e1]
    have t1 : 12800 * ((n : ℝ) - 1) * R ^ 2 * s / L ≤ W * s / 3 := by
      rw [div_le_iff₀ hL]
      nlinarith [mul_le_mul_of_nonneg_left hLW hs.le, mul_nonneg (sq_nonneg R) hs.le]
    have t2 : 800 * R ^ 2 * s ^ 2 * √(((n : ℝ) - 1) * (δs / s ^ 2)) ≤ W * s / 3 := by
      calc _ ≤ 800 * R ^ 2 * s ^ 2 * (X / s) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = W * s / 3 := by rw [hX]; field_simp; ring
    linarith
  have h9 : 9 * (δs * s) ≤ W * s / 3 := by nlinarith
  have e2 : (n : ℝ) * ϑ ^ (n + 1) * (40 * (R * s / 2)) = 2 ^ (n + 2) * W * s := by
    rw [hWdef]; ring
  rw [e2]
  have h2 : (0 : ℝ) < 2 ^ (n + 2) := by positivity
  have hin : agTau n (L * s / 16) (δs / s ^ 2) * (40 * (R * s / 2)) ^ 2 + 9 * (δs * s) ≤
      W * s := by linarith
  exact (mul_le_mul_of_nonneg_left hin h2.le).trans (le_of_eq (by ring))

/-! ### Analytic helpers -/

theorem ricciGE_mono_l41 {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    {κ κ' : ℝ} (h : RicciGE n M κ) (hκ : κ' ≤ κ) : RicciGE n M κ' := fun x e v =>
  le_trans (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)) (h x e v)

/-- The `ℓ²` product of a normed space and a geodesic space is geodesic. -/
theorem isGeodesicSpace_withLp_of_isGeodesicSpace {V Y : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MetricSpace Y] (hY : IsGeodesicSpace Y) :
    IsGeodesicSpace (WithLp 2 (V × Y)) := by
  intro x y
  obtain ⟨c, hc0, hc1, hc⟩ := hY x.snd y.snd
  set d₁ := dist x.fst y.fst with hd₁
  set d₂ := dist x.snd y.snd with hd₂
  have hDe : dist x y = √(d₁ ^ 2 + d₂ ^ 2) := dist_withLp_two x y
  set D := dist x y with hD
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ D) with h0 | hpos
  · have hxy : x = y := dist_eq_zero.1 h0.symm
    refine ⟨fun _ ↦ x, rfl, hxy, fun s hs t ht ↦ ?_⟩
    have hD0 : D = 0 := h0.symm
    rw [hD0] at hs ht
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simp only [hs0, ht0, sub_self, abs_zero, dist_self]
  have hposD : 0 < D := hpos
  have hD0 : D ≠ 0 := hposD.ne'
  have hD2 : d₁ ^ 2 + d₂ ^ 2 = D ^ 2 := by
    rw [hDe, Real.sq_sqrt (by positivity)]
  have hd₂0 : 0 ≤ d₂ := dist_nonneg
  have hd₂D : d₂ ≤ D := by rw [hD]; exact dist_snd_le_withLp_two x y
  refine ⟨fun t ↦ WithLp.toLp 2 (x.fst + (t / D) • (y.fst - x.fst), c (t * d₂ / D)), ?_, ?_,
    fun s hs t ht ↦ ?_⟩
  · simp only [zero_div, zero_smul, add_zero, zero_mul, hc0]; rfl
  · simp only [div_self hD0, one_smul, add_sub_cancel, mul_div_cancel_left₀ _ hD0, hc1]
    rfl
  · have hmem : ∀ a ∈ Icc 0 D, a * d₂ / D ∈ Icc 0 d₂ := fun a ha ↦
      ⟨by have := ha.1; positivity, by
        rw [div_le_iff₀ hposD]; nlinarith [ha.2]⟩
    rw [dist_withLp_two]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hc _ (hmem s hs) _ (hmem t ht), dist_add_left, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs, ← dist_eq_norm, dist_comm, ← hd₁]
    have e : (|s / D - t / D| * d₁) ^ 2 + |s * d₂ / D - t * d₂ / D| ^ 2 = (s - t) ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]
      field_simp
      linear_combination (s - t) ^ 2 * hD2
    rw [e, Real.sqrt_sq_eq_abs]

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `Hess(u + c) = Hess u`. -/
theorem rhess_add_const_l41 [T2Space M] {u : M → ℝ} (c : ℝ) {z : M}
    (huz : CMDiffAt 2 u z) : rhess (𝔼 n) (fun w ↦ u w + c) z = rhess (𝔼 n) u z := by
  have hgr : rgrad (E := 𝔼 n) (fun w ↦ u w + c) =ᶠ[𝓝 z] rgrad (E := 𝔼 n) u := by
    filter_upwards [eventually_mdifferentiableAt huz] with w hw
    exact rgrad_add_const c hw
  have hG := mdifferentiableAt_rgrad (E := 𝔼 n) huz
  exact cov_congr (hG.congr_of_eventuallyEq (eventuallyEq_totalSpace hgr)) hG hgr

/-- `|x| ≤ x²/(2λ) + λ/2`. -/
private lemma abs_le_sq_div_add {x l : ℝ} (hl : 0 < l) : |x| ≤ x ^ 2 / (2 * l) + l / 2 := by
  have h : 2 * l * |x| ≤ x ^ 2 + l ^ 2 := by nlinarith [sq_nonneg (|x| - l), sq_abs x]
  rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
  nlinarith

/-- `t √h ≤ r² h/(2λ) + λ t²/(2r²)`. -/
private lemma mul_sqrt_le {t r h l : ℝ} (hr : 0 < r) (hl : 0 < l) (hh : 0 ≤ h) :
    t * √h ≤ r ^ 2 * h / (2 * l) + l * t ^ 2 / (2 * r ^ 2) := by
  have hs := Real.sq_sqrt hh
  have e : (r ^ 2 * √h - l * t) ^ 2 = r ^ 4 * h - 2 * l * r ^ 2 * (t * √h) + l ^ 2 * t ^ 2 := by
    rw [sub_sq, mul_pow, hs]; ring
  have key : 2 * l * r ^ 2 * (t * √h) ≤ r ^ 4 * h + l ^ 2 * t ^ 2 := by
    nlinarith [sq_nonneg (r ^ 2 * √h - l * t)]
  rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

/-- **Pointwise AM–GM**: `splitDefect1 u t ≤ splitExcess u r / (2λ) + λ/2 (m² + m t²/r²)`. -/
theorem splitDefect1_le_splitExcess {m : ℕ} (u : Fin m → M → ℝ) {t r l : ℝ} (hr : 0 < r)
    (hl : 0 < l) (y : M) :
    splitDefect1 (n := n) u t y ≤
      splitExcess (n := n) u r y / (2 * l) + l / 2 * ((m : ℝ) ^ 2 + m * t ^ 2 / r ^ 2) := by
  set x : Fin m → Fin m → ℝ := fun a b ↦
    gramField (E := 𝔼 n) u y a b - if a = b then 1 else 0 with hx
  set h : Fin m → ℝ := fun a ↦ hsNormSq (rhess (𝔼 n) (u a) y) with hh
  have h1 : ∑ a, ∑ b, |x a b| ≤ ∑ a, ∑ b, (x a b ^ 2 / (2 * l) + l / 2) :=
    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ abs_le_sq_div_add hl
  have h2 : t * ∑ a, √(h a) ≤ ∑ a, (r ^ 2 * h a / (2 * l) + l * t ^ 2 / (2 * r ^ 2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ mul_sqrt_le hr hl (hsNormSq_nonneg _)
  have e1 : ∑ a, ∑ b, (x a b ^ 2 / (2 * l) + l / 2) =
      (∑ a, ∑ b, x a b ^ 2) / (2 * l) + (m : ℝ) ^ 2 * (l / 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have e2 : ∑ a, (r ^ 2 * h a / (2 * l) + l * t ^ 2 / (2 * r ^ 2)) =
      r ^ 2 * (∑ a, h a) / (2 * l) + (m : ℝ) * (l * t ^ 2 / (2 * r ^ 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
  have e3 : splitExcess (n := n) u r y = ∑ a, ∑ b, x a b ^ 2 + r ^ 2 * ∑ a, h a := rfl
  have e4 : splitDefect1 (n := n) u t y = ∑ a, ∑ b, |x a b| + t * ∑ a, √(h a) := rfl
  rw [e3, e4]
  rw [e1] at h1
  rw [e2] at h2
  have e5 : (∑ a, ∑ b, x a b ^ 2 + r ^ 2 * ∑ a, h a) / (2 * l) =
      (∑ a, ∑ b, x a b ^ 2) / (2 * l) + r ^ 2 * (∑ a, h a) / (2 * l) := by ring
  have e6 : l / 2 * ((m : ℝ) ^ 2 + m * t ^ 2 / r ^ 2) =
      (m : ℝ) ^ 2 * (l / 2) + (m : ℝ) * (l * t ^ 2 / (2 * r ^ 2)) := by
    ring
  rw [e5, e6]
  linarith

end IntermediateCurvature
