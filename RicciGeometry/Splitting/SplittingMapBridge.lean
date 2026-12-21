module

public import RicciGeometry.Splitting.SplittingMap
public import IntermediateCurvature.Analysis.Prop31
public import IntermediateCurvature.Splitting.QSSetup

/-!
# Splitting maps: bridges to the intermediate-curvature splitting bounds

Bridges between Definition 16.14
(`RicciGeometry.IsSplittingMap`) and the integral conditions of the intermediate-curvature source:

* `IntermediateCurvature.SplittingBound μ u x r η`:
  `∫_{B_{2r}(x)} (|G - I|²_HS + r² Σ_a |∇²u^a|²) ≤ η Vol(B_{2r}(x))` (`L²` Gram defect, ball of
  radius `2r` with the factor `r²` of the half radius, no harmonicity, no gradient bound);
* `IntermediateCurvature.splitDefect1 u t = Σ_{a,b} |G_ab - δ_ab| + t Σ_a |∇²u^a|` (entrywise `L¹`
  Gram defect, `L¹` Hessian), the hypothesis shape of `exists_product_approx_of_splitting`.

Results (all constants explicit):

* `IsSplittingMap.splittingBound`: a `(k, ε)`-splitting map on `B_{2r}(x)` satisfies
  `SplittingBound μ u x r (k² ((1 + ε)² + 1) ε + k ε / 4)` (uses clause (ii) pointwise);
* `isSplittingMap_of_splittingBound`: smooth harmonic `u` on `B_{2r}(x)` with
  `|∇u^a| ≤ 1 + ε'` and `SplittingBound μ u x r η` is a `(k, max (max √η (4η)) ε')`-splitting map
  on `B_{2r}(x)`;
* `IsSplittingMap.lintegral_splitDefect1_le`: a `(k, ε)`-splitting map on `B_R(q)`
  satisfies `∫_{B_R(q)} splitDefect1 u t ≤ (k² ε + t k √ε / R) Vol(B_R(q))`.

Auxiliary: `continuousOn_hsNormSq_rhess_of_contMDiffOn` (continuity of `|∇²w|²` on an open set
where `w` is smooth, without connectedness), `lintegral_finset_sum_le_ofReal_mul`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Summing bounds `∫ f_i ≤ c_i m` of a finite family of a.e.-measurable functions. -/
theorem lintegral_finset_sum_le_ofReal_mul {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) ν) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) {m : ℝ≥0∞} (h : ∀ i ∈ s, ∫⁻ y, f i y ∂ν ≤ ENNReal.ofReal (c i) * m) :
    ∫⁻ y, ∑ i ∈ s, f i y ∂ν ≤ ENNReal.ofReal (∑ i ∈ s, c i) * m := by
  rw [lintegral_finsetSum' s hf, ENNReal.ofReal_sum_of_nonneg hc, Finset.sum_mul]
  exact Finset.sum_le_sum h

/-- `|x| ≤ x² / (2s) + s / 2` for `s > 0`. -/
theorem abs_le_sq_div_add (x : ℝ) {s : ℝ} (hs : 0 < s) : |x| ≤ 1 / (2 * s) * x ^ 2 + s / 2 := by
  have h : 0 ≤ (|x| - s) ^ 2 := sq_nonneg _
  have e : 1 / (2 * s) * x ^ 2 + s / 2 - |x| = (|x| - s) ^ 2 / (2 * s) := by
    rw [← sq_abs x]; field_simp; ring
  have : 0 ≤ (|x| - s) ^ 2 / (2 * s) := by positivity
  linarith

/-- `√h ≤ h / (2s) + s / 2` for `h ≥ 0`, `s > 0`. -/
theorem sqrt_le_div_add {h : ℝ} (hh : 0 ≤ h) {s : ℝ} (hs : 0 < s) :
    √h ≤ 1 / (2 * s) * h + s / 2 := by
  have := abs_le_sq_div_add (√h) hs
  rwa [abs_of_nonneg (Real.sqrt_nonneg h), Real.sq_sqrt hh] at this

theorem amgm_identity {e : ℝ} (he : 0 < e) : 1 / (2 * e) * e ^ 2 + e / 2 = e := by
  field_simp; ring

theorem amgm_identity' {e R : ℝ} (he : 0 < e) (hR : 0 < R) :
    1 / (2 * (e / R)) * (e ^ 2 / R ^ 2) + e / R / 2 = e / R := by
  field_simp; ring

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `|∇²w|²` is continuous on an open set where `w` is smooth (no connectedness needed). -/
theorem continuousOn_hsNormSq_rhess_of_contMDiffOn {U : Set M} (hU : IsOpen U) {w : M → ℝ}
    (hw : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ w U) :
    ContinuousOn (fun y ↦ hsNormSq (rhess (𝔼 n) w y)) U := by
  intro y hy
  obtain ⟨g, hg, hgw⟩ := exists_contMDiff_eventuallyEq (k := 2)
    ((hw.contMDiffAt (hU.mem_nhds hy)).of_le (by simp))
  have hg2 : CMDiff 2 g := hg
  have heq : (fun z ↦ hsNormSq (rhess (𝔼 n) g z)) =ᶠ[𝓝 y]
      fun z ↦ hsNormSq (rhess (𝔼 n) w z) := by
    filter_upwards [hgw.eventuallyEq_nhds] with z hz
    rw [rhess_congr (hg2 z) hz.symm]
  exact ((continuous_hsNormSq_rhess (E := 𝔼 n) hg2).continuousAt.congr heq).continuousWithinAt

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {k : ℕ} {u : Fin k → M → ℝ}

/-- A.e.-measurability on a ball of `ofReal` of a function continuous on the ball. -/
theorem aemeasurable_ofReal_restrict_eball {f : M → ℝ} {p : M} {r : ℝ}
    (hf : ContinuousOn f (eball p (ENNReal.ofReal r))) :
    AEMeasurable (fun y ↦ ENNReal.ofReal (f y)) (μ.restrict (eball p (ENNReal.ofReal r))) :=
  (ENNReal.continuous_ofReal.comp_continuousOn hf).aemeasurable isOpen_eball.measurableSet

omit [BorelSpace M] in
/-- The Gram entries are continuous on the ball of a splitting map. -/
theorem IsSplittingMap.continuousOn_gram {ε r : ℝ} {p : M}
    (h : IsSplittingMap n μ k ε r p u) (i j : Fin k) :
    ContinuousOn (fun y ↦ |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
      if i = j then 1 else 0|) (eball p (ENNReal.ofReal r)) :=
  ((continuousOn_inner_rgrad isOpen_eball (h.smooth i) (h.smooth j)).sub
    continuousOn_const).abs

omit [BorelSpace M] in
/-- The Hessian norms are continuous on the ball of a splitting map. -/
theorem IsSplittingMap.continuousOn_hess {ε r : ℝ} {p : M}
    (h : IsSplittingMap n μ k ε r p u) (i : Fin k) :
    ContinuousOn (fun y ↦ hsNormSq (rhess (𝔼 n) (u i) y)) (eball p (ENNReal.ofReal r)) :=
  continuousOn_hsNormSq_rhess_of_contMDiffOn isOpen_eball (h.smooth i)

/-- **Bridge B1.** A `(k, ε)`-splitting map on `B_{2r}(x)` satisfies the integral bound (5) of
the intermediate-curvature source, `SplittingBound μ u x r η`, with
`η = k² ((1 + ε)² + 1) ε + k ε / 4`. -/
theorem IsSplittingMap.splittingBound {ε r : ℝ} {x : M}
    (h : IsSplittingMap n μ k ε (2 * r) x u) (hε : 0 ≤ ε) :
    SplittingBound (n := n) μ u x r
      ((k : ℝ) * ((k : ℝ) * (((1 + ε) ^ 2 + 1) * ε)) + (k : ℝ) * (ε / 4)) := by
  set B := eball x (ENNReal.ofReal (2 * r)) with hBdef
  have hBm : MeasurableSet B := isOpen_eball.measurableSet
  set C := (1 + ε) ^ 2 + 1 with hCdef
  have hC0 : 0 ≤ C := by positivity
  set E : Fin k → Fin k → M → ℝ := fun i j y ↦
    ⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ - if i = j then 1 else 0 with hEdef
  set H : Fin k → M → ℝ := fun i y ↦ hsNormSq (rhess (𝔼 n) (u i) y) with hHdef
  -- pointwise bound on the ball
  have hsq : ∀ y ∈ B, ∀ i j, E i j y ^ 2 ≤ C * |E i j y| := by
    intro y hy i j
    have h1 : |E i j y| ≤ C := by
      have hi := h.norm_rgrad_le i hy
      have hj := h.norm_rgrad_le j hy
      have hin := abs_real_inner_le_norm (rgrad (E := 𝔼 n) (u i) y) (rgrad (E := 𝔼 n) (u j) y)
      have hprod : ‖rgrad (E := 𝔼 n) (u i) y‖ * ‖rgrad (E := 𝔼 n) (u j) y‖ ≤ (1 + ε) ^ 2 := by
        rw [sq]; exact mul_le_mul hi hj (norm_nonneg _) (by linarith)
      have hd : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      calc |E i j y| ≤ |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫| +
            |(if i = j then (1 : ℝ) else 0)| := abs_sub _ _
        _ ≤ C := by rw [hCdef]; linarith
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hpt : ∀ y ∈ B, ENNReal.ofReal (splitExcess (n := n) u r y) ≤
      (∑ i, ∑ j, ENNReal.ofReal (C * |E i j y|)) + ∑ i, ENNReal.ofReal (r ^ 2 * H i y) := by
    intro y hy
    have hle : splitExcess (n := n) u r y ≤
        (∑ i, ∑ j, C * |E i j y|) + ∑ i, r ^ 2 * H i y := by
      have h1 : defectSq (gramField (E := 𝔼 n) u y) ≤ ∑ i, ∑ j, C * |E i j y| := by
        show ∑ a, ∑ b, (gramField (E := 𝔼 n) u y a b - if a = b then 1 else 0) ^ 2 ≤ _
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsq y hy i j
      have h2 : r ^ 2 * ∑ a, hsNormSq (rhess (𝔼 n) (u a) y) = ∑ i, r ^ 2 * H i y :=
        Finset.mul_sum _ _ _
      simp only [splitExcess]
      linarith
    refine (ENNReal.ofReal_le_ofReal hle).trans ((ENNReal.ofReal_add_le).trans ?_)
    gcongr
    · rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg hC0 (abs_nonneg _)]
      gcongr with i _
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg hC0 (abs_nonneg _)]
    · rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (sq_nonneg r) (hsNormSq_nonneg _)]
  -- measurability
  have hmE : ∀ i j, AEMeasurable (fun y ↦ ENNReal.ofReal (C * |E i j y|)) (μ.restrict B) :=
    fun i j ↦ aemeasurable_ofReal_restrict_eball ((h.continuousOn_gram i j).const_smul C)
  have hmH : ∀ i, AEMeasurable (fun y ↦ ENNReal.ofReal (r ^ 2 * H i y)) (μ.restrict B) :=
    fun i ↦ aemeasurable_ofReal_restrict_eball ((h.continuousOn_hess i).const_smul (r ^ 2))
  -- integral bounds of the pieces
  have hIE : ∀ i j, ∫⁻ y in B, ENNReal.ofReal (C * |E i j y|) ∂μ ≤
      ENNReal.ofReal (C * ε) * μ B := by
    intro i j
    simp_rw [ENNReal.ofReal_mul hC0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    gcongr
    exact h.lintegral_gram_le i j
  have hIH : ∀ i, ∫⁻ y in B, ENNReal.ofReal (r ^ 2 * H i y) ∂μ ≤
      ENNReal.ofReal (ε / 4) * μ B := by
    intro i
    simp_rw [ENNReal.ofReal_mul (sq_nonneg r)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h4 := h.lintegral_hess_le i
    have e4 : ENNReal.ofReal ((2 * r) ^ 2) = ENNReal.ofReal 4 * ENNReal.ofReal (r ^ 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    rw [e4, mul_assoc] at h4
    calc ENNReal.ofReal (r ^ 2) * ∫⁻ y in B, ENNReal.ofReal (H i y) ∂μ
        = ENNReal.ofReal (1 / 4) * (ENNReal.ofReal 4 *
            (ENNReal.ofReal (r ^ 2) * ∫⁻ y in B, ENNReal.ofReal (H i y) ∂μ)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal (1 / 4) * (ENNReal.ofReal ε * μ B) := by gcongr
      _ = ENNReal.ofReal (ε / 4) * μ B := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  -- assemble
  unfold SplittingBound
  rw [← hBdef]
  calc ∫⁻ y in B, ENNReal.ofReal (splitExcess (n := n) u r y) ∂μ
      ≤ ∫⁻ y in B, ((∑ i, ∑ j, ENNReal.ofReal (C * |E i j y|)) +
          ∑ i, ENNReal.ofReal (r ^ 2 * H i y)) ∂μ :=
        lintegral_mono_ae ((ae_restrict_iff' hBm).2 (Eventually.of_forall hpt))
    _ = (∫⁻ y in B, ∑ i, ∑ j, ENNReal.ofReal (C * |E i j y|) ∂μ) +
          ∫⁻ y in B, ∑ i, ENNReal.ofReal (r ^ 2 * H i y) ∂μ :=
        lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun i _ ↦
          Finset.aemeasurable_fun_sum _ fun j _ ↦ hmE i j) _
    _ ≤ ENNReal.ofReal (∑ _i : Fin k, ∑ _j : Fin k, C * ε) * μ B +
          ENNReal.ofReal (∑ _i : Fin k, ε / 4) * μ B := by
        gcongr
        · exact lintegral_finset_sum_le_ofReal_mul _
            (fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ hmE i j)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg hC0 hε)
            (fun i _ ↦ lintegral_finset_sum_le_ofReal_mul _ (fun j _ ↦ hmE i j)
              (fun j _ ↦ mul_nonneg hC0 hε) (fun j _ ↦ hIE i j))
        · exact lintegral_finset_sum_le_ofReal_mul _ (fun i _ ↦ hmH i)
            (fun i _ ↦ by positivity) (fun i _ ↦ hIH i)
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [BorelSpace M] in
/-- **Bridge B2.** A family `u` smooth and harmonic on `B_{2r}(x)` with `|∇u^a| ≤ 1 + ε'` there
and the source's bound `SplittingBound μ u x r η` (`η > 0`) is a
`(k, max (max √η (4η)) ε')`-splitting map on `B_{2r}(x)`. -/
theorem isSplittingMap_of_splittingBound {x : M} {r η ε' : ℝ} (hη : 0 < η)
    (hsm : ∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u i) (eball x (ENNReal.ofReal (2 * r))))
    (harm : ∀ i, ∀ y ∈ eball x (ENNReal.ofReal (2 * r)), rlap (𝔼 n) (u i) y = 0)
    (hgrad : ∀ i, ∀ y ∈ eball x (ENNReal.ofReal (2 * r)),
      ‖rgrad (E := 𝔼 n) (u i) y‖ ≤ 1 + ε')
    (hb : SplittingBound (n := n) μ u x r η) :
    IsSplittingMap n μ k (max (max √η (4 * η)) ε') (2 * r) x u := by
  set B := eball x (ENNReal.ofReal (2 * r)) with hBdef
  set F : M → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (splitExcess (n := n) u r y) with hFdef
  have hb' : ∫⁻ y in B, F y ∂μ ≤ ENNReal.ofReal η * μ B := hb
  set s := √η with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hη
  set ε₀ := max (max √η (4 * η)) ε' with hε₀
  have hdef : ∀ y, defectSq (gramField (E := 𝔼 n) u y) ≤ splitExcess (n := n) u r y := by
    intro y
    have : 0 ≤ r ^ 2 * ∑ a, hsNormSq (rhess (𝔼 n) (u a) y) :=
      mul_nonneg (sq_nonneg r) (Finset.sum_nonneg fun a _ ↦ hsNormSq_nonneg _)
    simp only [splitExcess]; linarith
  have hentry : ∀ y i j, (⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
      if i = j then 1 else 0) ^ 2 ≤ splitExcess (n := n) u r y := by
    intro y i j
    refine le_trans ?_ (hdef y)
    have hj : ∀ a, ∀ b, 0 ≤ (gramField (E := 𝔼 n) u y a b - if a = b then 1 else 0) ^ 2 :=
      fun _ _ ↦ sq_nonneg _
    calc _ = (gramField (E := 𝔼 n) u y i j - if i = j then 1 else 0) ^ 2 := by
            rw [gramField_apply]
      _ ≤ ∑ b, (gramField (E := 𝔼 n) u y i b - if i = b then 1 else 0) ^ 2 :=
          Finset.single_le_sum (f := fun b ↦ (gramField (E := 𝔼 n) u y i b -
            if i = b then 1 else 0) ^ 2) (fun b _ ↦ hj i b) (Finset.mem_univ j)
      _ ≤ defectSq (gramField (E := 𝔼 n) u y) :=
          Finset.single_le_sum (f := fun a ↦ ∑ b, (gramField (E := 𝔼 n) u y a b -
            if a = b then 1 else 0) ^ 2)
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hj a b) (Finset.mem_univ i)
  have hhess : ∀ y i, (2 * r) ^ 2 * hsNormSq (rhess (𝔼 n) (u i) y) ≤
      4 * splitExcess (n := n) u r y := by
    intro y i
    have h1 : hsNormSq (rhess (𝔼 n) (u i) y) ≤ ∑ a, hsNormSq (rhess (𝔼 n) (u a) y) :=
      Finset.single_le_sum (f := fun a ↦ hsNormSq (rhess (𝔼 n) (u a) y))
        (fun a _ ↦ hsNormSq_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ defectSq (gramField (E := 𝔼 n) u y) :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
    simp only [splitExcess]
    nlinarith [sq_nonneg r]
  have hgram : ∀ i j, ∫⁻ y in B,
      ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
        if i = j then 1 else 0| ∂μ ≤ ENNReal.ofReal √η * μ B := by
    intro i j
    have hpt : ∀ y, ENNReal.ofReal |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
        if i = j then 1 else 0| ≤ ENNReal.ofReal (1 / (2 * s)) * F y + ENNReal.ofReal (s / 2) := by
      intro y
      have h1 := abs_le_sq_div_add (⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ -
        if i = j then 1 else 0) hs
      refine (ENNReal.ofReal_le_ofReal (h1.trans (add_le_add (mul_le_mul_of_nonneg_left
        (hentry y i j) (by positivity : (0 : ℝ) ≤ 1 / (2 * s))) le_rfl))).trans ?_
      exact (ENNReal.ofReal_add_le).trans (le_of_eq (by rw [ENNReal.ofReal_mul (by positivity)]))
    calc _ ≤ ∫⁻ y in B, (ENNReal.ofReal (1 / (2 * s)) * F y + ENNReal.ofReal (s / 2)) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (1 / (2 * s)) * ∫⁻ y in B, F y ∂μ + ENNReal.ofReal (s / 2) * μ B := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal (1 / (2 * s)) * (ENNReal.ofReal η * μ B) +
            ENNReal.ofReal (s / 2) * μ B := by gcongr
      _ = ENNReal.ofReal (1 / (2 * s) * η + s / 2) * μ B := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal √η * μ B := by
          congr 2
          have := amgm_identity hs
          rwa [hsdef, Real.sq_sqrt hη.le] at this
  have hhs : ∀ i, ENNReal.ofReal ((2 * r) ^ 2) * ∫⁻ y in B,
      ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ ≤ ENNReal.ofReal (4 * η) * μ B := by
    intro i
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ y in B, ENNReal.ofReal ((2 * r) ^ 2) *
          ENNReal.ofReal (hsNormSq (rhess (𝔼 n) (u i) y)) ∂μ
        ≤ ∫⁻ y in B, ENNReal.ofReal 4 * F y ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hhess y i)
      _ = ENNReal.ofReal 4 * ∫⁻ y in B, F y ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal η * μ B) := by gcongr
      _ = ENNReal.ofReal (4 * η) * μ B := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  refine ⟨hsm, harm, fun i y hy ↦ (hgrad i y hy).trans (by simp [hε₀]), fun i j ↦ ?_,
    fun i ↦ ?_⟩
  · refine (hgram i j).trans ?_
    gcongr
    exact (le_max_left √η (4 * η)).trans (le_max_left _ ε')
  · refine (hhs i).trans ?_
    gcongr
    exact (le_max_right √η (4 * η)).trans (le_max_left _ ε')

/-- **Bridge B3.** A `(k, ε)`-splitting map on `B_R(q)` (`ε, R > 0`) has `L¹` splitting defect
`∫⁻_{B_R(q)} splitDefect1 u t ≤ (k² ε + t k √ε / R) μ(B_R(q))` (`t ≥ 0`, integral form); this is the hypothesis shape
of `IntermediateCurvature.exists_product_approx_of_splitting`. -/
theorem IsSplittingMap.lintegral_splitDefect1_le {ε R t : ℝ} {q : M}
    (h : IsSplittingMap n μ k ε R q u) (hε : 0 < ε) (hR : 0 < R) (ht : 0 ≤ t) :
    ∫⁻ y in eball q (ENNReal.ofReal R), ENNReal.ofReal (splitDefect1 (n := n) u t y) ∂μ ≤
      ENNReal.ofReal ((k : ℝ) * ((k : ℝ) * ε) + (k : ℝ) * (t * (√ε / R))) *
        μ (eball q (ENNReal.ofReal R)) := by
  set B := eball q (ENNReal.ofReal R) with hBdef
  set E : Fin k → Fin k → M → ℝ := fun i j y ↦
    |⟪rgrad (E := 𝔼 n) (u i) y, rgrad (E := 𝔼 n) (u j) y⟫ - if i = j then 1 else 0| with hEdef
  set H : Fin k → M → ℝ := fun i y ↦ hsNormSq (rhess (𝔼 n) (u i) y) with hHdef
  set s := √ε / R with hsdef
  have hs : 0 < s := div_pos (Real.sqrt_pos.2 hε) hR
  have hpt : ∀ y, ENNReal.ofReal (splitDefect1 (n := n) u t y) ≤
      (∑ i, ∑ j, ENNReal.ofReal (E i j y)) + ∑ i, ENNReal.ofReal (t * √(H i y)) := by
    intro y
    have he : splitDefect1 (n := n) u t y = (∑ i, ∑ j, E i j y) + ∑ i, t * √(H i y) := by
      simp only [splitDefect1, gramField_apply, Finset.mul_sum, hEdef, hHdef]
    rw [he]
    refine (ENNReal.ofReal_add_le).trans ?_
    gcongr
    · rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _]
      gcongr with i _
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ abs_nonneg _]
    · rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg ht (Real.sqrt_nonneg _)]
  have hmE : ∀ i j, AEMeasurable (fun y ↦ ENNReal.ofReal (E i j y)) (μ.restrict B) :=
    fun i j ↦ aemeasurable_ofReal_restrict_eball (h.continuousOn_gram i j)
  have hmH : ∀ i, AEMeasurable (fun y ↦ ENNReal.ofReal (t * √(H i y))) (μ.restrict B) :=
    fun i ↦ aemeasurable_ofReal_restrict_eball
      (((h.continuousOn_hess i).sqrt).const_smul t)
  have hIH : ∀ i, ∫⁻ y in B, ENNReal.ofReal (t * √(H i y)) ∂μ ≤
      ENNReal.ofReal (t * (√ε / R)) * μ B := by
    intro i
    have h4 := h.lintegral_hess_le i
    have hR2 : 0 < R ^ 2 := by positivity
    have hI : ∫⁻ y in B, ENNReal.ofReal (H i y) ∂μ ≤ ENNReal.ofReal (ε / R ^ 2) * μ B := by
      calc ∫⁻ y in B, ENNReal.ofReal (H i y) ∂μ
          = ENNReal.ofReal (1 / R ^ 2) * (ENNReal.ofReal (R ^ 2) *
              ∫⁻ y in B, ENNReal.ofReal (H i y) ∂μ) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div,
              inv_mul_cancel₀ hR2.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (1 / R ^ 2) * (ENNReal.ofReal ε * μ B) := by gcongr
        _ = ENNReal.ofReal (ε / R ^ 2) * μ B := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; ring_nf
    have hsq : ∀ y, ENNReal.ofReal (√(H i y)) ≤
        ENNReal.ofReal (1 / (2 * s)) * ENNReal.ofReal (H i y) + ENNReal.ofReal (s / 2) := by
      intro y
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_le_ofReal (sqrt_le_div_add (hsNormSq_nonneg _) hs)).trans
        ENNReal.ofReal_add_le
    simp_rw [ENNReal.ofReal_mul ht]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    gcongr
    calc ∫⁻ y in B, ENNReal.ofReal √(H i y) ∂μ
        ≤ ∫⁻ y in B, (ENNReal.ofReal (1 / (2 * s)) * ENNReal.ofReal (H i y) +
            ENNReal.ofReal (s / 2)) ∂μ := lintegral_mono hsq
      _ = ENNReal.ofReal (1 / (2 * s)) * ∫⁻ y in B, ENNReal.ofReal (H i y) ∂μ +
            ENNReal.ofReal (s / 2) * μ B := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal (1 / (2 * s)) * (ENNReal.ofReal (ε / R ^ 2) * μ B) +
            ENNReal.ofReal (s / 2) * μ B := by gcongr
      _ = ENNReal.ofReal (1 / (2 * s) * (ε / R ^ 2) + s / 2) * μ B := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (√ε / R) * μ B := by
          congr 2
          have := amgm_identity' (Real.sqrt_pos.2 hε) hR
          rwa [Real.sq_sqrt hε.le] at this
  calc ∫⁻ y in B, ENNReal.ofReal (splitDefect1 (n := n) u t y) ∂μ
      ≤ ∫⁻ y in B, ((∑ i, ∑ j, ENNReal.ofReal (E i j y)) +
          ∑ i, ENNReal.ofReal (t * √(H i y))) ∂μ := lintegral_mono hpt
    _ = (∫⁻ y in B, ∑ i, ∑ j, ENNReal.ofReal (E i j y) ∂μ) +
          ∫⁻ y in B, ∑ i, ENNReal.ofReal (t * √(H i y)) ∂μ :=
        lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun i _ ↦
          Finset.aemeasurable_fun_sum _ fun j _ ↦ hmE i j) _
    _ ≤ ENNReal.ofReal (∑ _i : Fin k, ∑ _j : Fin k, ε) * μ B +
          ENNReal.ofReal (∑ _i : Fin k, t * (√ε / R)) * μ B := by
        gcongr
        · exact lintegral_finset_sum_le_ofReal_mul _
            (fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ hmE i j)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hε.le)
            (fun i _ ↦ lintegral_finset_sum_le_ofReal_mul _ (fun j _ ↦ hmE i j)
              (fun j _ ↦ hε.le) (fun j _ ↦ h.lintegral_gram_le i j))
        · exact lintegral_finset_sum_le_ofReal_mul _ (fun i _ ↦ hmH i)
            (fun i _ ↦ by positivity) (fun i _ ↦ hIH i)
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsdef]

end RicciGeometry
