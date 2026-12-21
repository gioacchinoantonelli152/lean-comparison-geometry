module

public import RicciGeometry.Comparison.BishopGromovAnnulus
public import RicciGeometry.Comparison.RigidityPolar
public import RicciGeometry.Comparison.ModelBallVolume
public import IntermediateCurvature.PDE.Dirichlet2

/-!
# Bishop–Gromov rigidity: equality in Theorem 8.5 (ii), (iii)

Lecture notes, Theorem 8.5, equality clauses (pp. 48--49).

* `isModelBall_of_annulus_ratio_eq`: equality in (ii) with positive common ratio gives a model ball
  of radius `r₄` (Lemma 8.6 equality: the polar ratio is a positive constant on `(r₁, r₄)`);
* `isModelBall_of_volume_ratio_eq`: equality in (iii) gives a model ball of radius `R`
  (printed reduction to (ii) with `r₁ = 0`, `r₂ = r₃ = r`; positivity is automatic);
* `measure_eball_eq_volModel_of_isModelBall_le`: in a model ball of radius `R`,
  `μ(B_t(p)) = v(t)` for every `0 ≤ t ≤ R`.

Stated for `2 ≤ n` (the core uses connectedness of `S^{n-1}`). The registered
forms are the `_of_one_le` theorems (n ≥ 1) in `Comparison/RigidityDimOneVolume.lean`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix Metric MeasureTheory IntermediateCurvature
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace Real

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

section Succ

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
  {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {κ : ℝ}

/-- **Volume of a sub-ball of a model ball.** If `(B_R(p), g)` is a model ball for `κ`
(`IsModelBall`) with `R ≤ π / √κ` when `κ > 0`, then `μ(B_t(p)) = v(m + 1, κ, t)` for
`0 ≤ t ≤ R`. -/
theorem measure_eball_eq_volModel_of_isModelBall_le
    (hμ : IsRiemannianVolume (m + 1) M μ) {R : ℝ} (hL : IsOrthonormalCoord p L)
    (hκ : κ ≤ 0 ∨ R ≤ π / √κ) (hM : IsModelBall κ R p L) {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    μ (eball p (ENNReal.ofReal t)) = ENNReal.ofReal (volModel (m + 1) κ t) := by
  have hsn : ∀ s ∈ Ioo 0 R, 0 < sn κ s := by
    intro s hs
    by_cases hκ0 : κ ≤ 0
    · exact sn_pos_of_nonpos hκ0 hs.1
    · rcases hκ with h | h
      · exact absurd h hκ0
      · exact sn_pos_of_lt (not_le.mp hκ0) hs.1 (hs.2.trans_le h)
  have hsn0 : ∀ s ∈ Ioo 0 t, 0 ≤ sn κ s ^ m := fun s hs ↦
    pow_nonneg (hsn s ⟨hs.1, hs.2.trans_le htR⟩).le _
  have hθ : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, ‖(θ : 𝔼 (m + 1))‖ = 1 := fun θ ↦ by simp
  have htrunc : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, truncCutTime p (L θ) t = t := fun θ ↦ by
    rw [truncCutTime, min_eq_right ((ENNReal.ofReal_le_ofReal htR).trans
      (hM.cutTime_ge θ (hθ θ))), ENNReal.toReal_ofReal ht]
  rw [measure_eball_eq_polar' hμ hL t]
  calc ∫⁻ θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ s in Ioo 0 (truncCutTime p (L θ) t),
        ENNReal.ofReal (polarDensity p L θ s)) ∂(volume : Measure (𝔼 (m + 1))).toSphere
      = ∫⁻ _θ : sphere (0 : 𝔼 (m + 1)) 1, (∫⁻ s in Ioo 0 t, ENNReal.ofReal (sn κ s ^ m))
          ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
        refine lintegral_congr fun θ ↦ ?_
        rw [htrunc θ]
        exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [polarDensity_eq_sn_pow_of_isModelBall hL hM hsn (hθ θ) ⟨hs.1, hs.2.trans_le htR⟩]
    _ = ENNReal.ofReal (volModel (m + 1) κ t) := by
        rw [lintegral_const, toSphere_univ_eq,
          lintegral_Ioo_ofReal_eq (f := fun s ↦ sn κ s ^ m) ((continuous_sn κ).pow m) ht hsn0,
          volModel, Nat.add_sub_cancel,
          ENNReal.ofReal_mul (sphereArea_pos (Nat.add_one_pos m)).le, mul_comm]

/-- Equality in 8.5 (ii), `n = m + 1`. -/
theorem isModelBall_of_annulus_ratio_eq_succ (hm : 0 < m) (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r₁ r₂ r₃ r₄ : ℝ} (h01 : 0 ≤ r₁)
    (h12 : r₁ < r₂) (h23 : r₂ ≤ r₃) (h34 : r₃ < r₄) (hr₄ : κ ≤ 0 ∨ r₄ < π / √κ)
    (heq : (μ (eball p (ENNReal.ofReal r₄)) - μ (eball p (ENNReal.ofReal r₃))) /
        ENNReal.ofReal (volModel (m + 1) κ r₄ - volModel (m + 1) κ r₃) =
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁))
    (hpos : (μ (eball p (ENNReal.ofReal r₄)) - μ (eball p (ENNReal.ofReal r₃))) /
        ENNReal.ofReal (volModel (m + 1) κ r₄ - volModel (m + 1) κ r₃) ≠ 0) :
    ∀ L' : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)), IsOrthonormalCoord p L' → IsModelBall κ r₄ p L' := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have h13 : r₁ < r₃ := h12.trans_le h23
  have h14 : r₁ < r₄ := h13.trans h34
  have hw : ∀ t ∈ Ioo r₁ r₄, 0 < t ∧ (κ ≤ 0 ∨ t < π / √κ) := fun t ht ↦
    ⟨h01.trans_lt ht.1, hr₄.imp_right fun h ↦ ht.2.trans h⟩
  have hSpos : ∀ t ∈ Ioo r₁ r₄, 0 < modelArea (m + 1) κ t := fun t ht ↦
    modelArea_pos_anyK (Nat.add_one_pos m) (hw t ht).1 (hw t ht).2
  set f : ℝ → ℝ := fun t ↦ (polarPerimeter p L t).toReal with hf
  set g : ℝ → ℝ := modelArea (m + 1) κ with hg
  have hgc : IntervalIntegrable g volume r₁ r₄ :=
    (continuous_modelArea (m + 1) κ).intervalIntegrable _ _
  have hfi : IntervalIntegrable f volume r₁ r₄ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h14.le]
    refine integrable_toReal_of_lintegral_ne_top measurable_polarPerimeter.aemeasurable ?_
    rw [← measure_eball_sub_eq_lintegral_Ioc hμ hL h01 h14.le]
    exact ne_top_of_le_ne_top (measure_eball_ne_top_aux hμ p r₄) tsub_le_self
  have hanti : AntitoneOn (fun t ↦ f t / g t) (Ioo r₁ r₄) := by
    intro s hs t ht hst
    have h := antitoneOn_polarPerimeter_div_modelArea hRic hL (hw s hs) (hw t ht) hst
    have hne : ∀ u ∈ Ioo r₁ r₄, polarPerimeter p L u / ENNReal.ofReal (modelArea (m + 1) κ u) ≠ ⊤ :=
      fun u _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (polarPerimeter_div_modelArea_le_one hRic hL u)
    have := ENNReal.toReal_mono (hne s hs) h
    simp only [hf, hg]
    have e1 : (ENNReal.ofReal (modelArea (m + 1) κ s)).toReal = modelArea (m + 1) κ s :=
      ENNReal.toReal_ofReal (hSpos s hs).le
    have e2 : (ENNReal.ofReal (modelArea (m + 1) κ t)).toReal = modelArea (m + 1) κ t :=
      ENNReal.toReal_ofReal (hSpos t ht).le
    rw [ENNReal.toReal_div, ENNReal.toReal_div, e1, e2] at this
    exact this
  have hI : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ t in a..b, f t =
      (μ (eball p (ENNReal.ofReal b)) - μ (eball p (ENNReal.ofReal a))).toReal :=
    fun a b ha hab ↦ intervalIntegral_toReal_polarPerimeter hRic hμ hL ha hab
  have hd34 := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) (h01.trans h13.le) h34 hr₄
  have hd12 := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) h01 h12
    (hr₄.imp_right fun h ↦ (h23.trans_lt h34).trans h)
  have hμ34 : μ (eball p (ENNReal.ofReal r₄)) - μ (eball p (ENNReal.ofReal r₃)) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_eball_ne_top_aux hμ p r₄) tsub_le_self
  have hμ12 : μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁)) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_eball_ne_top_aux hμ p r₂) tsub_le_self
  have hreal : (∫ t in r₃..r₄, f t) / (∫ t in r₃..r₄, g t) =
      (∫ t in r₁..r₂, f t) / (∫ t in r₁..r₂, g t) := by
    rw [hI r₃ r₄ (h01.trans h13.le) h34.le, hI r₁ r₂ h01 h12.le, hg, integral_modelArea,
      integral_modelArea]
    have := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal hd34.le,
      ENNReal.toReal_ofReal hd12.le] at this
  have key := eq_of_integral_div_integral_eq h12 h23 h34 hfi hgc hSpos hanti hreal
  obtain hconst : ∀ t ∈ Ioo r₁ r₄,
      polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) =
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel (m + 1) κ r₂ - volModel (m + 1) κ r₁) := by
    intro t ht
    have hPt : polarPerimeter p L t ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (polarPerimeter_le_modelArea hRic hL t)
    rw [ennreal_div_ofReal_eq hPt (hSpos t ht), ennreal_div_ofReal_eq hμ12 hd12]
    congr 1
    have := key t ht
    rw [hI r₁ r₂ h01 h12.le, hg, integral_modelArea] at this
    exact this
  rw [heq] at hpos
  exact isModelBall_of_polarPerimeter_div_const hm hRic hL h01 h14 hr₄ hpos hconst

/-- Equality in 8.5 (iii), `n = m + 1`. -/
theorem isModelBall_of_volume_ratio_eq_succ (hm : 0 < m) (hRic : RicciGE (m + 1) M (m * κ))
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : κ ≤ 0 ∨ R < π / √κ)
    (heq : μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (volModel (m + 1) κ R) =
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel (m + 1) κ r)) :
    ∀ L' : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)), IsOrthonormalCoord p L' → IsModelBall κ R p L' := by
  have h0 : volModel (m + 1) κ 0 = 0 := by simp [volModel]
  have hμ0 : μ (eball p (ENNReal.ofReal 0)) = 0 := by simp
  have hDr := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) le_rfl hr
    (hR.imp_right fun h ↦ hrR.trans h)
  have hDR := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) le_rfl (hr.trans hrR) hR
  have hCD := volModel_sub_pos_anyK (κ := κ) (Nat.add_one_pos m) hr.le hrR hR
  rw [h0, sub_zero] at hDr hDR
  have hAtop := measure_eball_ne_top_aux hμ p R
  have hBtop := measure_eball_ne_top_aux hμ p r
  have hBA : μ (eball p (ENNReal.ofReal r)) ≤ μ (eball p (ENNReal.ofReal R)) :=
    measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal hrR.le))
  have hOpen := PDE.isOpenPosMeasure_of_isRiemannianVolume hμ
  have hB0 : μ (eball p (ENNReal.ofReal r)) ≠ 0 :=
    (isOpen_eball.measure_pos μ ⟨p, by simp [Metric.mem_eball, hr]⟩).ne'
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal hDR.le,
    ENNReal.toReal_ofReal hDr.le] at hreal
  have hcross : (μ (eball p (ENNReal.ofReal R))).toReal * volModel (m + 1) κ r =
      (μ (eball p (ENNReal.ofReal r))).toReal * volModel (m + 1) κ R := by
    field_simp at hreal
    linarith
  have heq' : (μ (eball p (ENNReal.ofReal R)) - μ (eball p (ENNReal.ofReal r))) /
        ENNReal.ofReal (volModel (m + 1) κ R - volModel (m + 1) κ r) =
      (μ (eball p (ENNReal.ofReal r)) - μ (eball p (ENNReal.ofReal 0))) /
        ENNReal.ofReal (volModel (m + 1) κ r - volModel (m + 1) κ 0) := by
    rw [hμ0, h0, tsub_zero, sub_zero, ennreal_div_ofReal_eq (ne_top_of_le_ne_top hAtop tsub_le_self) hCD,
      ennreal_div_ofReal_eq hBtop hDr, ENNReal.toReal_sub_of_le hBA hAtop]
    congr 1
    rw [div_eq_div_iff hCD.ne' hDr.ne']
    linarith
  have hpos' : (μ (eball p (ENNReal.ofReal R)) - μ (eball p (ENNReal.ofReal r))) /
        ENNReal.ofReal (volModel (m + 1) κ R - volModel (m + 1) κ r) ≠ 0 := by
    rw [heq', hμ0, h0, tsub_zero, sub_zero]
    exact (ENNReal.div_pos_iff.2 ⟨hB0, ENNReal.ofReal_ne_top⟩).ne'
  exact isModelBall_of_annulus_ratio_eq_succ hm hRic hμ p le_rfl hr le_rfl hrR hR heq' hpos'

end Succ

section General

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Equality in Theorem 8.5 (ii)** (p. 48): equality of the two annulus ratios, with positive
common ratio, forces a model ball of radius `r₄`.  Stated for `2 ≤ n`. -/
theorem isModelBall_of_annulus_ratio_eq (hn : 2 ≤ n) {k : ℝ}
    (hRic : RicciGE n M ((n - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M)
    {r₁ r₂ r₃ r₄ : ℝ} (h01 : 0 ≤ r₁) (h12 : r₁ < r₂) (h23 : r₂ ≤ r₃) (h34 : r₃ < r₄)
    (hr₄ : k ≤ 0 ∨ r₄ < Real.pi / √k)
    (heq : (μ (eball p (ENNReal.ofReal r₄)) - μ (eball p (ENNReal.ofReal r₃))) /
        ENNReal.ofReal (volModel n k r₄ - volModel n k r₃) =
      (μ (eball p (ENNReal.ofReal r₂)) - μ (eball p (ENNReal.ofReal r₁))) /
        ENNReal.ofReal (volModel n k r₂ - volModel n k r₁))
    (hpos : (μ (eball p (ENNReal.ofReal r₄)) - μ (eball p (ENNReal.ofReal r₃))) /
        ENNReal.ofReal (volModel n k r₄ - volModel n k r₃) ≠ 0) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k r₄ p L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isModelBall_of_annulus_ratio_eq_succ (by omega) (ricciGE_succ_iff.2 hRic) hμ p h01 h12 h23
    h34 hr₄ heq hpos

/-- **Equality in Theorem 8.5 (iii)** (p. 49): `μ(B_R)/v(R) = μ(B_r)/v(r)` for `0 < r < R < T_k`
forces a model ball of radius `R` (no positivity hypothesis).  Stated for `2 ≤ n`. -/
theorem isModelBall_of_volume_ratio_eq (hn : 2 ≤ n) {k : ℝ} (hRic : RicciGE n M ((n - 1) * k))
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : k ≤ 0 ∨ R < Real.pi / √k)
    (heq : μ (eball p (ENNReal.ofReal R)) / ENNReal.ofReal (volModel n k R) =
      μ (eball p (ENNReal.ofReal r)) / ENNReal.ofReal (volModel n k r)) :
    ∀ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L → IsModelBall k R p L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isModelBall_of_volume_ratio_eq_succ (by omega) (ricciGE_succ_iff.2 hRic) hμ p hr hrR hR heq

end General

end RicciGeometry
