module

public import IntermediateCurvature.Splitting.QSAverages
public import IntermediateCurvature.Splitting.QSConst
public import IntermediateCurvature.Splitting.GoodSelection

/-!
# Good samples for the QS assembly (selection step)

Given a net `s` of
`B̄_{Rn t}(q)`, flow directions `v : s → ℝᵏ` and a finite direction set `D`, independent uniform
samples `z i ∈ B_{rt/2}(i)` are chosen (`exists_good_choice_mixed`) so that simultaneously:

* every off-diagonal cosine-law instance `(z j, A_{v i} z i, w)` (`j ≠ i`, `w ∈ D`) and
  `(A_{v i} z i, A_{v j} z j, v j)` (`i ≠ j`) has error `≤ (rt)²`;
* every flow-Gram instance `(i, w, b)` has error `≤ rt/(2k)` (stated as `k · err ≤ rt/2`).

Membership `z i ∈ B_{rt/2}(i)` is enforced by the instance `1_{B(i)ᶜ}` (average zero).
The constants are those of `QSConst` (`r = qsCell`, `W = qsW`, …), with `α ≤ qsAlpha5`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

attribute [local irreducible] qsFlow

open QSSetup (qsBack)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M} {k : ℕ}

/-- The Bishop–Gromov comparison of the defect ball with a sample ball. -/
theorem qs_measure_le (hμ : IsRiemannianVolume (m + 1) M μ) {K R Rg ε t α : ℝ} (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hRg : 0 ≤ Rg) (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 < t) (hα0 : 0 ≤ α)
    (hα : α ≤ qsAlpha5 (m + 1) k K R Rg ε) (hRic : RicciGE (m + 1) M (-(α / t ^ 2))) {q z : M}
    (hz : z ∈ closedEBall q (ENNReal.ofReal (qsRad5 k K R Rg * t))) :
    μ (eball q (ENNReal.ofReal (qsRad5 k K R Rg * t))) ≤
      ENNReal.ofReal (qsCBG (m + 1) k K R Rg ε) *
        μ (eball z (ENNReal.ofReal (qsCell k K R Rg ε * t / 2))) := by
  have hRp := two_le_qsRp (k := k) hK hR hRg
  have hr := qsCell_pos (k := k) hK hR hRg hε
  have hr1 := qsCell_le_one (k := k) hK hR hRg hε hε1
  have hL := qsL_nonneg (k := k) hK
  have hα1 : α ≤ 1 / (4 * qsRad5 k K R Rg ^ 2) := hα.trans (min_le_left _ _)
  have hR5 : qsRad5 k K R Rg = 4 * qsRp k K R Rg := rfl
  have hR50 : 0 < qsRad5 k K R Rg := by rw [hR5]; linarith
  have hδ : qsCell k K R Rg ε * t / 2 ≤ 2 * (qsRad5 k K R Rg * t) := by
    have : qsCell k K R Rg ε ≤ 1 := by nlinarith
    rw [hR5]; nlinarith [mul_pos (by linarith : (0 : ℝ) < qsRp k K R Rg) ht]
  have hκ : α / t ^ 2 * (2 * (qsRad5 k K R Rg * t)) ^ 2 ≤ 1 := by
    have e : α / t ^ 2 * (2 * (qsRad5 k K R Rg * t)) ^ 2 = α * (4 * qsRad5 k K R Rg ^ 2) := by
      field_simp; ring
    rw [e]
    rwa [le_div_iff₀ (by positivity)] at hα1
  have key := measure_eball_le_of_mem_closedEBall (n := m + 1) (by omega) hμ
    (κ := α / t ^ 2) (by positivity) hRic (δ := qsCell k K R Rg ε * t / 2) (by positivity) hδ hκ
    hz
  convert key using 4
  unfold qsCBG
  congr 2
  field_simp

/-- The uniform cosine-law bound. -/
theorem qs_B2_le {Rp t w c c₀ W C α : ℝ} (ht : 0 < t) (hw0 : 0 ≤ w) (hw : w ≤ W * t)
    (hc0 : 0 ≤ c) (hc : c ≤ c₀) (_hRp : 0 ≤ Rp) (hC : 0 ≤ C) (hα : 0 ≤ α) :
    (2 * (2 * (2 * (Rp * t) * w * (c * (Rp * t))) * t⁻¹) + 2 * (w * w)) * C * α ≤
      (8 * Rp ^ 2 * W * c₀ + 2 * W ^ 2) * t ^ 2 * C * α := by
  have e : 2 * (2 * (2 * (Rp * t) * w * (c * (Rp * t))) * t⁻¹) = 8 * Rp ^ 2 * t * w * c := by
    field_simp; ring
  rw [e]
  have hW : 0 ≤ W * t := hw0.trans hw
  calc (8 * Rp ^ 2 * t * w * c + 2 * (w * w)) * C * α
      ≤ (8 * Rp ^ 2 * t * (W * t) * c₀ + 2 * ((W * t) * (W * t))) * C * α := by gcongr
    _ = _ := by ring

theorem natCast_mul_ofReal_le {N : ℕ} {N' : ℕ} (hN : N ≤ N') {B : ℝ} (hB : 0 ≤ B) :
    (N : ℝ≥0∞) * 2 * ENNReal.ofReal B ≤ ENNReal.ofReal (N' * 2 * B) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by gcongr)

/-- **Good samples** (Q4 applied to the QS instance families). -/
theorem exists_good_samples (hm : 0 < m) (hμ : IsRiemannianVolume (m + 1) M μ)
    {K R Rg ε t α : ℝ} (hK : 0 < K) (hR : 0 ≤ R) (hRg : 0 ≤ Rg) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ht : 0 < t) (hα0 : 0 ≤ α) (hα : α ≤ qsAlpha5 (m + 1) k K R Rg ε)
    (hRic : RicciGE (m + 1) M (-(α / t ^ 2))) {q : M} {u ũ : Fin k → M → ℝ}
    (hS : QSSetup (n := m + 1) q u ũ K (2 * (qsRp k K R Rg * t)))
    (hdef : ∫⁻ y in eball q (ENNReal.ofReal (qsRad5 k K R Rg * t)),
        ENNReal.ofReal (splitDefect1 (n := m + 1) u t y) ∂μ ≤
      ENNReal.ofReal α * μ (eball q (ENNReal.ofReal (qsRad5 k K R Rg * t))))
    (s : Finset M) (hs : s.card ≤ qsNnet (m + 1) k K R Rg ε)
    (hsmem : ∀ z ∈ s, z ∈ closedEBall q (ENNReal.ofReal (qsRn k K R Rg * t)))
    (v : s → 𝔼 k) (D : Finset (𝔼 k)) (hvD : ∀ i, v i ∈ D)
    (hD : D.card ≤ qsNdir (m + 1) k K R Rg ε) (hDW : ∀ w ∈ D, ‖w‖ ≤ qsW k K R Rg * t) :
    ∃ z : s → M, (∀ i : s, z i ∈ eball (i : M) (ENNReal.ofReal (qsCell k K R Rg ε * t / 2))) ∧
      (∀ j i, j ≠ i → ∀ w ∈ D, cosLawErr (qsPot ũ w) (qsFlow (m + 1) ũ w) ‖w‖
        (qsBack m ũ 0 (z j)) (qsBack m ũ (v i) (z i)) ≤
          ENNReal.ofReal ((qsCell k K R Rg ε * t) ^ 2)) ∧
      (∀ i j, i ≠ j → cosLawErr (qsPot ũ (v j)) (qsFlow (m + 1) ũ (v j)) ‖v j‖
        (qsBack m ũ (v i) (z i)) (qsBack m ũ (v j) (z j)) ≤
          ENNReal.ofReal ((qsCell k K R Rg ε * t) ^ 2)) ∧
      (∀ i, ∀ w ∈ D, ∀ b, (k : ℝ) * |ũ b (qsFlow (m + 1) ũ w ‖w‖ (qsBack m ũ (v i) (z i))) -
        ũ b (qsBack m ũ (v i) (z i)) - ‖w‖ * qsCoef w b| ≤ qsCell k K R Rg ε * t / 2) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  set r := qsCell k K R Rg ε with hr_def
  set W := qsW k K R Rg with hW_def
  set Rn := qsRn k K R Rg with hRn_def
  set Rp := qsRp k K R Rg with hRp_def
  set C := qsCBG (m + 1) k K R Rg ε with hC_def
  set Ni := qsNinst (m + 1) k K R Rg ε with hNi_def
  set c₀ := segConst m (-1) with hc₀
  set L := qsL k K with hL_def
  have hr : 0 < r := qsCell_pos hK.le hR hRg hε
  have hr1 : (L + 1) * r ≤ 1 / 4000 := qsCell_le_one hK.le hR hRg hε hε1
  have hL : 0 ≤ L := qsL_nonneg hK.le
  have hW1 : 1 ≤ W := one_le_qsW hK.le hR hRg
  have hRp2 : 2 ≤ Rp := two_le_qsRp hK.le hR hRg
  have hC : 0 < C := qsCBG_pos (m + 1) hK.le hR hRg hε
  have hRpe : Rp = Rn + 2 + 2 * L * W := rfl
  have hLK : (k : ℝ) * K = L := rfl
  have hRn : 0 ≤ Rn := qsRn_nonneg hK.le hR hRg
  have hr' : r ≤ 1 / 4000 := by nlinarith
  have hc₀0 : 0 ≤ c₀ := (segConst_pos _ _).le
  set δ := r * t / 2 with hδ
  set B : s → Set M := fun i ↦ eball (i : M) (ENNReal.ofReal δ) with hB
  have hB0 : ∀ i, μ (B i) ≠ 0 := fun i ↦ (measure_eball_pos hμ _ (by positivity)).ne'
  have hBtop : ∀ i, μ (B i) ≠ ⊤ := fun i ↦ (measure_eball_lt_top hμ _ _).ne
  have hprob : ∀ i, IsProbabilityMeasure (smpl μ (B i)) := fun i ↦
    isProbabilityMeasure_smpl (hB0 i) (hBtop i)
  set ρs := (Rn + 1) * t with hρs
  have hBs : ∀ i, B i ⊆ eball q (ENNReal.ofReal ρs) := by
    intro i y hy
    have h1 := (mem_closedEBall_ofReal_iff_dist (by positivity)).1 (hsmem i i.2)
    rw [hB, mem_eball_ofReal_iff_dist] at hy
    rw [mem_eball_ofReal_iff_dist]
    have : δ ≤ t := by rw [hδ]; nlinarith
    linarith [dist_triangle (toMetricOf y) (toMetricOf (i : M)) (toMetricOf q)]
  -- the volume comparison and the defect bound
  set V := μ (eball q (ENNReal.ofReal (qsRad5 k K R Rg * t))) with hVdef
  have hR5 : qsRad5 k K R Rg = 4 * Rp := rfl
  have hRnRp : Rn ≤ Rp := by
    rw [hRpe]; nlinarith [mul_nonneg hL (zero_le_one.trans hW1)]
  have hRnt : Rn * t ≤ 4 * Rp * t := by nlinarith [mul_le_mul_of_nonneg_right hRnRp ht.le]
  have hV : ∀ i, V ≤ ENNReal.ofReal C * μ (B i) := fun i ↦
    qs_measure_le hμ hK.le hR hRg hε hε1 ht hα0 hα hRic
      (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by rw [hR5]; exact hRnt))
        (hsmem i i.2))
  have hDint : ∫⁻ z in eball q (ENNReal.ofReal (2 * (Rp * t))),
      ENNReal.ofReal (splitDefect1 (n := m + 1) u t z) ∂μ ≤ ENNReal.ofReal α * V :=
    (lintegral_mono_set (eball_subset_eball (ENNReal.ofReal_le_ofReal
      (by rw [hR5]; nlinarith [mul_pos (by linarith : (0 : ℝ) < Rp) ht])))).trans hdef
  -- Ricci in the normalisation of the segment inequality
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set κ := -(α / t ^ 2) / m with hκ_def
  have hκ : κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) hm'.le
  have hRic' : RicciGE (m + 1) M (m * κ) := by
    rwa [hκ_def, mul_div_cancel₀ _ hm'.ne']
  have hseg : segConst m (κ * (Rp * t) ^ 2) ≤ c₀ := by
    refine segConst_le_neg_one m ?_
    have hα1 : α ≤ 1 / (4 * qsRad5 k K R Rg ^ 2) := hα.trans (min_le_left _ _)
    rw [hR5, le_div_iff₀ (by positivity)] at hα1
    have e : κ * (Rp * t) ^ 2 = -(α * Rp ^ 2) / m := by rw [hκ_def]; field_simp
    rw [e, le_div_iff₀ hm']
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [sq_nonneg Rp]
  -- the instance families
  let Ja := {p : s × s × D // p.1 ≠ p.2.1}
  let Jb := {p : s × s // p.1 ≠ p.2}
  let J₁ := (s × D × Fin k) ⊕ s
  let pair : Ja ⊕ Jb → s × s := Sum.elim (fun p ↦ (p.1.1, p.1.2.1)) (fun p ↦ (p.1.1, p.1.2))
  let F : Ja ⊕ Jb → M → M → ℝ≥0∞ := Sum.elim
    (fun p x y ↦ cosLawErr (qsPot ũ (p.1.2.2 : 𝔼 k)) (qsFlow (m + 1) ũ (p.1.2.2 : 𝔼 k))
      ‖(p.1.2.2 : 𝔼 k)‖ (qsBack m ũ 0 x) (qsBack m ũ (v p.1.2.1) y))
    (fun p x y ↦ cosLawErr (qsPot ũ (v p.1.2)) (qsFlow (m + 1) ũ (v p.1.2)) ‖v p.1.2‖
      (qsBack m ũ (v p.1.1) x) (qsBack m ũ (v p.1.2) y))
  let idx : J₁ → s := Sum.elim (fun p ↦ p.1) id
  let F₁ : J₁ → M → ℝ≥0∞ := Sum.elim
    (fun p z ↦ ENNReal.ofReal |ũ p.2.2 (qsFlow (m + 1) ũ (p.2.1 : 𝔼 k) ‖(p.2.1 : 𝔼 k)‖
      (qsBack m ũ (v p.1) z)) - ũ p.2.2 (qsBack m ũ (v p.1) z) -
        ‖(p.2.1 : 𝔼 k)‖ * qsCoef (p.2.1 : 𝔼 k) p.2.2|)
    (fun i z ↦ (B i)ᶜ.indicator 1 z)
  set X := 8 * Rp ^ 2 * W * c₀ + 2 * W ^ 2 with hX
  set B2 := X * t ^ 2 * C * α with hB2
  set B1 := W * t * C * α with hB1
  have hB2n : 0 ≤ B2 := by positivity
  have hB1n : 0 ≤ B1 := by positivity
  let bound₁ : J₁ → ℝ≥0∞ := Sum.elim (fun _ ↦ ENNReal.ofReal B1) (fun _ ↦ 0)
  have hF : ∀ j, Measurable (Function.uncurry (F j)) := by
    rintro (p | p)
    · exact (hS.continuous_cosLaw_inst (p.1.2.2 : 𝔼 k) 0 (v p.1.2.1)).measurable
    · exact (hS.continuous_cosLaw_inst (v p.1.2) (v p.1.1) (v p.1.2)).measurable
  have hF₁ : ∀ j, Measurable (F₁ j) := by
    rintro (p | i)
    · exact (hS.continuous_flowGram_inst (p.2.1 : 𝔼 k) (v p.1) p.2.2).measurable
    · exact measurable_one.indicator measurableSet_eball.compl
  have hRpt : 0 < Rp * t := mul_pos (by linarith) ht
  have hdist : ∀ w ∈ D, ∀ w₁ ∈ D, ρs + k * K * ‖w₁‖ + k * K * ‖w‖ ≤ Rp * t := by
    intro w hw w₁ hw₁
    have a1 := mul_le_mul_of_nonneg_left (hDW w₁ hw₁) hL
    have a2 := mul_le_mul_of_nonneg_left (hDW w hw) hL
    rw [hLK, hρs, hRpe]
    linarith only [a1, a2, ht.le]
  have hc0 : ∀ R' : ℝ, 0 < R' → 0 ≤ segConst m (κ * R' ^ 2) * R' := fun R' hR' ↦
    mul_nonneg (segConst_pos _ _).le hR'.le
  have hint : ∀ j, ∫⁻ x, ∫⁻ y, F j x y ∂smpl μ (B (pair j).2) ∂smpl μ (B (pair j).1) ≤
      ENNReal.ofReal B2 := by
    rintro (⟨⟨j, i, w, hw⟩, hji⟩ | ⟨⟨i, j⟩, hij⟩)
    · have hρ₀ : ρs + k * K * ‖(0 : 𝔼 k)‖ + k * K * ‖w‖ ≤ Rp * t := by
        have := hdist w hw (v i) (hvD i)
        have : 0 ≤ k * K * ‖v i‖ := by positivity
        simp only [norm_zero, mul_zero, add_zero]
        linarith
      exact (hS.avg_cosLaw_inst_le hm hμ hK.le hκ hRic' ht w 0 (v i) hRpt
        le_rfl hρ₀ (hdist w hw (v i) (hvD i)) measurableSet_eball measurableSet_eball (hBs j)
        (hBs i) (hB0 j) (hB0 i) hC.le hα0 (hV j) (hV i) hDint).trans
        (ENNReal.ofReal_le_ofReal (qs_B2_le ht (norm_nonneg _) (hDW w hw) (segConst_pos _ _).le hseg
          (by linarith) hC.le hα0))
    · exact (hS.avg_cosLaw_inst_le hm hμ hK.le hκ hRic' ht (v j) (v i) (v j) hRpt
        le_rfl (hdist _ (hvD j) _ (hvD i)) (hdist _ (hvD j) _ (hvD j)) measurableSet_eball
        measurableSet_eball (hBs i) (hBs j) (hB0 i) (hB0 j) hC.le hα0 (hV i) (hV j) hDint).trans
        (ENNReal.ofReal_le_ofReal (qs_B2_le ht (norm_nonneg _) (hDW _ (hvD j)) (segConst_pos _ _).le hseg
          (by linarith) hC.le hα0))
  have hint₁ : ∀ j, ∫⁻ x, F₁ j x ∂smpl μ (B (idx j)) ≤ bound₁ j := by
    rintro (⟨i, ⟨w, hw⟩, b⟩ | i)
    · have hρ : ρs + k * K * ‖v i‖ + k * K * ‖w‖ ≤ 2 * (Rp * t) := by
        have := hdist w hw (v i) (hvD i); linarith
      exact (hS.avg_flowGram_inst_le hμ hK.le ht.le w (v i) b hρ measurableSet_eball (hBs i)
        (hB0 i) hC.le (hV i) hDint).trans
        (ENNReal.ofReal_le_ofReal (by rw [hB1]; have := hDW w hw; gcongr))
    · show ∫⁻ z, (B i)ᶜ.indicator 1 z ∂smpl μ (B i) ≤ 0
      rw [lintegral_smpl, lintegral_indicator measurableSet_eball.compl]
      simp only [Pi.one_apply, setLIntegral_const, one_mul,
        Measure.restrict_apply measurableSet_eball.compl]
      rw [compl_inter_self, measure_empty, mul_zero]
  have hoff : ∀ j, (pair j).1 ≠ (pair j).2 := by
    rintro (p | p)
    · exact p.2
    · exact p.2
  obtain ⟨z, hz, hz₁⟩ := exists_good_choice_mixed (fun i ↦ smpl μ (B i)) pair F hF
    (fun _ ↦ ENNReal.ofReal B2) hint hoff idx F₁ hF₁ bound₁ hint₁
  -- the number of instances
  have hN : Fintype.card (Ja ⊕ Jb) + Fintype.card J₁ ≤ Ni := by
    have hs' : Fintype.card s ≤ qsNnet (m + 1) k K R Rg ε := by
      rw [Fintype.card_coe]; exact hs
    have hD' : Fintype.card D ≤ qsNdir (m + 1) k K R Rg ε := by
      rw [Fintype.card_coe]; exact hD
    have ha : Fintype.card Ja ≤ Fintype.card s * Fintype.card s * Fintype.card D := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_prod, Fintype.card_prod, mul_assoc]
    have hb : Fintype.card Jb ≤ Fintype.card s * Fintype.card s := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_prod]
    have h1 : Fintype.card J₁ = Fintype.card s * Fintype.card D * k + Fintype.card s := by
      simp only [J₁, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_assoc]
    rw [Fintype.card_sum, h1, hNi_def, qsNinst]
    simp only [sq]
    calc Fintype.card Ja + Fintype.card Jb + (Fintype.card s * Fintype.card D * k + Fintype.card s)
        ≤ Fintype.card s * Fintype.card s * Fintype.card D + Fintype.card s * Fintype.card s +
          (Fintype.card s * Fintype.card D * k + Fintype.card s) := by gcongr
      _ ≤ _ := by gcongr
  -- the real thresholds
  have hα2 : α ≤ r / (4 * k * Ni * W * C + 1) :=
    hα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα3 : α ≤ r ^ 2 / (2 * Ni * X * C + 1) :=
    hα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hNi0 : (0 : ℝ) ≤ Ni := Nat.cast_nonneg _
  have hB2r : (Ni : ℝ) * 2 * B2 ≤ (r * t) ^ 2 := by
    have h3 : 2 * Ni * X * C * α ≤ r ^ 2 := by
      have := (le_div_iff₀ (by positivity)).1 hα3
      linarith only [this, hα0]
    calc (Ni : ℝ) * 2 * B2 = (2 * Ni * X * C * α) * t ^ 2 := by rw [hB2]; ring
      _ ≤ r ^ 2 * t ^ 2 := by gcongr
      _ = (r * t) ^ 2 := by ring
  have hB1r : (k : ℝ) * ((Ni : ℝ) * 2 * B1) ≤ r * t / 2 := by
    have h3 : 4 * k * Ni * W * C * α ≤ r := by
      have := (le_div_iff₀ (by positivity)).1 hα2
      linarith only [this, hα0]
    calc (k : ℝ) * ((Ni : ℝ) * 2 * B1) = (4 * k * Ni * W * C * α) * t / 2 := by rw [hB1]; ring
      _ ≤ r * t / 2 := by gcongr
  refine ⟨z, fun i ↦ ?_, fun j i hji w hw ↦ ?_, fun i j hij ↦ ?_, fun i w hw b ↦ ?_⟩
  · have h := hz₁ (Sum.inr i)
    dsimp only [F₁, idx, bound₁, Sum.elim_inr, id] at h
    rw [mul_zero] at h
    have h0 : (B i)ᶜ.indicator (1 : M → ℝ≥0∞) (z i) = 0 := le_antisymm h bot_le
    by_contra hzi
    rw [indicator_of_mem (show z i ∈ (B i)ᶜ from hzi)] at h0
    simp at h0
  · exact (hz (Sum.inl ⟨(j, i, ⟨w, hw⟩), hji⟩)).trans
      ((natCast_mul_ofReal_le hN hB2n).trans (ENNReal.ofReal_le_ofReal hB2r))
  · exact (hz (Sum.inr ⟨(i, j), hij⟩)).trans
      ((natCast_mul_ofReal_le hN hB2n).trans (ENNReal.ofReal_le_ofReal hB2r))
  · have h := (hz₁ (Sum.inl (i, ⟨w, hw⟩, b))).trans (natCast_mul_ofReal_le hN hB1n)
    dsimp only [F₁, idx, Sum.elim_inl] at h
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    calc (k : ℝ) * |_| ≤ (k : ℝ) * ((Ni : ℝ) * 2 * B1) := by gcongr
      _ ≤ r * t / 2 := hB1r


end IntermediateCurvature
