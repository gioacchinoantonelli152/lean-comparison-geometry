module

public import RicciGeometry.BV.CoareaOpen
public import RicciGeometry.BV.CoareaMeasurable
public import RicciGeometry.BV.LipschitzVariation
public import RicciGeometry.Topology.SardRealManifold
public import RicciGeometry.Analysis.StrongMaxBarrierAux2

/-!
# Smooth bounded sets and level selection

* `IsSmoothBoundedSet n E`: `E = {u > 0}` for a smooth `u` with `0` a regular
  value, and `E` lies in a metric ball of finite radius.
* `exists_smoothBoundedSet_of_smooth_approx`: level selection.  Given a smooth `u` supported in a
  metric ball with `‖u − χ_E‖₁ ≤ ε` and `∫ |∇u| ≤ B`, and `θ ∈ (0,1)`, there is a regular value
  `t ∈ (0,1)` of `u` such that `F = {u > t}` is a smooth bounded set of finite perimeter with
  `‖χ_F − χ_E‖₁ ≤ (2/θ) ε` and `P(F) ≤ B/(1−θ)`.  (Coarea + layer cake + one Chebyshev step on
  `(0,1)` + Morse–Sard.)  The smooth approximant is a hypothesis of this helper.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

variable (n) in
/-- A smooth bounded set: the open superlevel set `{u > 0}` of a smooth function
for which `0` is a regular value, contained in a metric ball of finite radius. -/
def IsSmoothBoundedSet (E : Set M) : Prop :=
  (∃ u : M → ℝ, CMDiff ∞ u ∧ E = {x | 0 < u x} ∧
      ∀ x, u x = 0 → mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
    ∃ p : M, ∃ R : ℝ, E ⊆ Metric.eball p (ENNReal.ofReal R)

/-- The level set `{u > t}` of a smooth function with `t` a regular value is a smooth set
(`u − t` is smooth with `0` as a regular value). -/
theorem isSmoothBoundedSet_levelSet {u : M → ℝ} (hu : CMDiff ∞ u) {t : ℝ}
    (ht : ∀ x, u x = t → mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) u x ≠ 0) {p : M} {R : ℝ}
    (hR : {x | t < u x} ⊆ Metric.eball p (ENNReal.ofReal R)) :
    IsSmoothBoundedSet n {x | t < u x} := by
  refine ⟨⟨fun x ↦ u x - t, hu.sub contMDiff_const, ?_, ?_⟩, p, R, hR⟩
  · ext x; simp
  · intro x hx
    have hxt : u x = t := by linarith
    have hd : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) u x := (hu x).mdifferentiableAt (by simp)
    have : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) (fun x ↦ u x - t) x = mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) u x := by
      have h := (hd.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓘(ℝ, 𝔼 n)) (I' := 𝓘(ℝ, ℝ)) t x)).mfderiv
      exact h.trans (sub_zero _)
    rw [this]; exact ht x hxt

/-- Pointwise layer-cake estimate: for `e ∈ {0, 1}`,
`∫_0^1 |χ_{t < c} − e| dt ≤ |c − e|`. -/
theorem lintegral_levels_le (c e : ℝ) (he : e = 0 ∨ e = 1) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ‖(if t < c then (1 : ℝ) else 0) - e‖ₑ ≤ ‖c - e‖ₑ := by
  rcases he with rfl | rfl
  · have h1 : ∀ t : ℝ, ‖(if t < c then (1 : ℝ) else 0) - 0‖ₑ = (Iio c).indicator 1 t := by
      intro t; by_cases h : t < c <;> simp [h]
    simp_rw [h1]
    rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
    calc volume (Iio c ∩ Ioo 0 1) ≤ volume (Ioo (0 : ℝ) c) := by
          refine measure_mono fun t ht ↦ ⟨ht.2.1, ht.1⟩
      _ = ENNReal.ofReal c := by simp
      _ ≤ ‖c - 0‖ₑ := by
          rw [sub_zero, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (le_abs_self c)
  · have h1 : ∀ t : ℝ, ‖(if t < c then (1 : ℝ) else 0) - 1‖ₑ = (Ici c).indicator 1 t := by
      intro t; by_cases h : t < c
      · simp [h, not_le.2 h]
      · simp [h, not_lt.1 h]
    simp_rw [h1]
    rw [lintegral_indicator_one measurableSet_Ici, Measure.restrict_apply measurableSet_Ici]
    calc volume (Ici c ∩ Ioo 0 1) ≤ volume (Icc c 1) := by
          refine measure_mono fun t ht ↦ ⟨ht.1, ht.2.2.le⟩
      _ = ENNReal.ofReal (1 - c) := by simp
      _ ≤ ‖c - 1‖ₑ := by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_sub_comm]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)

section Level

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- The `L¹` distance between the superlevel set `{u > t}` and `E`. -/
def smoothLevelDist (μ : Measure M) (u : M → ℝ) (E : Set M) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖{y | t < u y}.indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ

theorem indicator_levelSet_eq (u : M → ℝ) (t : ℝ) (x : M) :
    {y | t < u y}.indicator (1 : M → ℝ) x = if t < u x then 1 else 0 := by
  by_cases h : t < u x <;> simp [Set.indicator, h]

theorem measurable_levelFun {u : M → ℝ} (hu : Continuous u) {E : Set M} (hE : MeasurableSet E) :
    Measurable (fun q : ℝ × M ↦
      ‖(if q.1 < u q.2 then (1 : ℝ) else 0) - E.indicator (1 : M → ℝ) q.2‖ₑ) := by
  refine Measurable.enorm (Measurable.sub ?_ ?_)
  · exact Measurable.ite (measurableSet_lt measurable_fst (hu.measurable.comp measurable_snd))
      measurable_const measurable_const
  · exact (measurable_one.indicator hE).comp measurable_snd

theorem measurable_smoothLevelDist (hμ : IsRiemannianVolume n M μ) {u : M → ℝ} (hu : Continuous u)
    {E : Set M} (hE : MeasurableSet E) : Measurable (smoothLevelDist μ u E) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  unfold smoothLevelDist
  simp_rw [indicator_levelSet_eq]
  exact (measurable_levelFun hu hE).lintegral_prod_right'

/-- **Layer cake.** `∫_0^1 ‖χ_{u>t} − χ_E‖₁ dt ≤ ‖u − χ_E‖₁`. -/
theorem lintegral_smoothLevelDist_le (hμ : IsRiemannianVolume n M μ) {u : M → ℝ} (hu : Continuous u)
    {E : Set M} (hE : MeasurableSet E) :
    ∫⁻ t in Ioo (0 : ℝ) 1, smoothLevelDist μ u E t ≤ ∫⁻ x, ‖u x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  unfold smoothLevelDist
  simp_rw [indicator_levelSet_eq]
  rw [lintegral_lintegral_swap (measurable_levelFun hu hE).aemeasurable]
  refine lintegral_mono fun x ↦ ?_
  exact lintegral_levels_le (u x) _ (by by_cases h : x ∈ E <;> simp [h, Set.indicator])

theorem le_of_mul_inv_mul_lt {κ ε a : ℝ≥0∞} (hκ0 : κ ≠ 0) (hκ : κ ≠ ⊤) (hε0 : ε ≠ 0)
    (hε : ε ≠ ⊤) (h : κ * ε⁻¹ * a < 1) : a ≤ κ⁻¹ * ε := by
  have h1 : κ⁻¹ * ε * (κ * ε⁻¹) = 1 := by
    calc κ⁻¹ * ε * (κ * ε⁻¹) = (κ⁻¹ * κ) * (ε * ε⁻¹) := by ring
      _ = 1 := by rw [ENNReal.inv_mul_cancel hκ0 hκ, ENNReal.mul_inv_cancel hε0 hε, one_mul]
  calc a = (κ⁻¹ * ε) * (κ * ε⁻¹ * a) := by rw [← mul_assoc, h1, one_mul]
    _ ≤ κ⁻¹ * ε * 1 := by gcongr
    _ = κ⁻¹ * ε := mul_one _

/-- **Level selection.**  Let `u` be smooth, vanishing outside the metric ball
`eball p (ofReal ρ)`, with `∫ |u − χ_E| ≤ ε` and `∫ |∇u| ≤ B` (`0 < ε, B < ∞`), and `θ ∈ (0,1)`.
Then there is a regular value `t ∈ (0,1)` of `u` such that `F = {u > t}` is a smooth bounded set of
finite perimeter with `∫ |χ_F − χ_E| ≤ (2/θ) ε` and `P(F) ≤ B/(1−θ)`.
The smooth approximant `u` is a hypothesis (helper; the strict approximation is a separate result). -/
theorem exists_smoothBoundedSet_of_smooth_approx (hμ : IsRiemannianVolume n M μ) {E : Set M}
    (hE : MeasurableSet E) (hEμ : μ E < ⊤) {u : M → ℝ} (hu : CMDiff ∞ u) {p : M} {ρ : ℝ}
    (hsupp : ∀ x, x ∉ Metric.eball p (ENNReal.ofReal ρ) → u x = 0)
    {ε B : ℝ≥0∞} (hε0 : 0 < ε) (hεt : ε < ⊤) (hB0 : 0 < B) (hBt : B < ⊤)
    (hε : ∫⁻ x, ‖u x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ ≤ ε)
    (hB : ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ ≤ B)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧
      (∀ x, u x = t → mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      IsSmoothBoundedSet n {x | t < u x} ∧ HasFinitePerimeter n μ {x | t < u x} ∧
      ∫⁻ x, ‖{y | t < u y}.indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ ∂μ ≤
        ENNReal.ofReal (2 / θ) * ε ∧
      perimeter n μ {x | t < u x} ≤ ENNReal.ofReal (1 / (1 - θ)) * B := by
  have hlf := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have huc : Continuous u := hu.continuous
  have hli : LocallyIntegrable u μ := huc.locallyIntegrable
  -- coarea
  have hbm : Measurable (fun t : ℝ ↦ perimeter n μ {x | t < u x}) :=
    measurable_perimeterIn_levelSets hμ isOpen_univ hli
  have hcoa : ∫⁻ t, perimeter n μ {x | t < u x} ≤ B := by
    have h1 := tvOpen_eq_lintegral_perimeterIn hμ isOpen_univ hli
    have h2 := tvOpen_eq_lintegral_norm_rgrad hμ isOpen_univ (locallyLipschitzOn_of_contMDiff hu univ)
    rw [Measure.restrict_univ] at h2
    exact (h1.symm.trans h2).le.trans hB
  have hP : ∫⁻ t in Ioo (0 : ℝ) 1, perimeter n μ {x | t < u x} ≤ B :=
    (setLIntegral_le_lintegral _ _).trans hcoa
  have hA : ∫⁻ t in Ioo (0 : ℝ) 1, smoothLevelDist μ u E t ≤ ε :=
    (lintegral_smoothLevelDist_le hμ huc hE).trans hε
  have hAm := measurable_smoothLevelDist hμ huc hE
  -- the weight
  set κ : ℝ≥0∞ := ENNReal.ofReal (θ / 2) with hκ
  set κ' : ℝ≥0∞ := ENNReal.ofReal (1 - θ) with hκ'
  have hκ0 : κ ≠ 0 := by simp [hκ]; linarith
  have hκ'0 : κ' ≠ 0 := by simp [hκ']; linarith
  have hε0' : ε ≠ 0 := hε0.ne'
  have hεt' : ε ≠ ⊤ := hεt.ne
  have hB0' : B ≠ 0 := hB0.ne'
  have hBt' : B ≠ ⊤ := hBt.ne
  set w : ℝ → ℝ≥0∞ := fun t ↦ κ * ε⁻¹ * smoothLevelDist μ u E t +
    κ' * B⁻¹ * perimeter n μ {x | t < u x} with hw
  have hwm : Measurable w := ((hAm.const_mul _).add (hbm.const_mul _))
  have hwint : ∫⁻ t in Ioo (0 : ℝ) 1, w t < 1 := by
    rw [hw]
    simp only
    rw [lintegral_add_left (hAm.const_mul _), lintegral_const_mul _ hAm,
      lintegral_const_mul _ hbm]
    have e1 : κ * ε⁻¹ * ∫⁻ t in Ioo (0 : ℝ) 1, smoothLevelDist μ u E t ≤ κ := by
      calc _ ≤ κ * ε⁻¹ * ε := by gcongr
        _ = κ := by rw [mul_assoc, ENNReal.inv_mul_cancel hε0' hεt', mul_one]
    have e2 : κ' * B⁻¹ * ∫⁻ t in Ioo (0 : ℝ) 1, perimeter n μ {x | t < u x} ≤ κ' := by
      calc _ ≤ κ' * B⁻¹ * B := by gcongr
        _ = κ' := by rw [mul_assoc, ENNReal.inv_mul_cancel hB0' hBt', mul_one]
    calc _ ≤ κ + κ' := add_le_add e1 e2
      _ = ENNReal.ofReal (θ / 2 + (1 - θ)) := by
          rw [hκ, hκ', ENNReal.ofReal_add (by linarith) (by linarith)]
      _ < 1 := by rw [ENNReal.ofReal_lt_one]; linarith
  -- Chebyshev on (0,1)
  set ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1) with hν
  have hνuniv : ν univ = 1 := by simp [hν]
  have hmark := mul_meas_ge_le_lintegral₀ (μ := ν) hwm.aemeasurable 1
  have hbad : ν {t | 1 ≤ w t} < 1 := by
    rw [one_mul] at hmark; exact lt_of_le_of_lt hmark hwint
  have hgood : ν {t | w t < 1} ≠ 0 := by
    intro h0
    have hs : MeasurableSet {t | 1 ≤ w t} := measurableSet_le measurable_const hwm
    have hc := measure_add_measure_compl hs (μ := ν)
    have hcompl : {t | 1 ≤ w t}ᶜ = {t | w t < 1} := by ext t; simp
    rw [hcompl, h0, add_zero, hνuniv] at hc
    exact absurd hc (ne_of_lt hbad)
  have hgood' : volume ({t | w t < 1} ∩ Ioo (0 : ℝ) 1) ≠ 0 := by
    rwa [hν, Measure.restrict_apply (measurableSet_lt hwm measurable_const)] at hgood
  have hcrit := ae_iff.1 (ae_forall_mfderiv_ne_zero hu)
  obtain ⟨t, ⟨htw, ht01⟩, htreg⟩ : ∃ t, t ∈ {t | w t < 1} ∩ Ioo (0 : ℝ) 1 ∧
      ∀ x, u x = t → mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) u x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hgood' (measure_mono_null (fun t ht ↦ ?_) hcrit)
    simp only [not_forall, not_not]
    obtain ⟨x, hx, h⟩ := hcon t ht
    exact ⟨x, hx, h⟩
  have htw' : w t < 1 := htw
  have ha : smoothLevelDist μ u E t ≤ ENNReal.ofReal (2 / θ) * ε := by
    have := le_of_mul_inv_mul_lt hκ0 ENNReal.ofReal_ne_top hε0' hεt'
      (lt_of_le_of_lt le_self_add htw')
    have hk : κ⁻¹ = ENNReal.ofReal (2 / θ) := by
      rw [hκ, ← ENNReal.ofReal_inv_of_pos (by linarith), inv_div]
    rwa [hk] at this
  have hb : perimeter n μ {x | t < u x} ≤ ENNReal.ofReal (1 / (1 - θ)) * B := by
    have := le_of_mul_inv_mul_lt hκ'0 ENNReal.ofReal_ne_top hB0' hBt'
      (lt_of_le_of_lt le_add_self htw')
    have hk : κ'⁻¹ = ENNReal.ofReal (1 / (1 - θ)) := by
      rw [hκ', ← ENNReal.ofReal_inv_of_pos (by linarith), one_div]
    rwa [hk] at this
  have hFo : IsOpen {x | t < u x} := isOpen_lt continuous_const huc
  have hFm : MeasurableSet {x | t < u x} := hFo.measurableSet
  have hFμ : μ {x | t < u x} < ⊤ := by
    have hpt : ∀ x, ‖{y | t < u y}.indicator (1 : M → ℝ) x‖ₑ ≤
        E.indicator (1 : M → ℝ≥0∞) x +
          ‖{y | t < u y}.indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ := by
      intro x
      by_cases h1 : x ∈ E <;> by_cases h2 : t < u x <;> simp [Set.indicator, h1, h2]
    calc μ {x | t < u x} = ∫⁻ x, ‖{y | t < u y}.indicator (1 : M → ℝ) x‖ₑ ∂μ := by
          rw [← lintegral_indicator_one hFm]
          refine lintegral_congr fun x ↦ ?_
          by_cases h : t < u x <;> simp [Set.indicator, h]
      _ ≤ ∫⁻ x, (E.indicator (1 : M → ℝ≥0∞) x +
          ‖{y | t < u y}.indicator (1 : M → ℝ) x - E.indicator (1 : M → ℝ) x‖ₑ) ∂μ :=
          lintegral_mono hpt
      _ = μ E + smoothLevelDist μ u E t := by
          rw [lintegral_add_left (measurable_one.indicator hE), lintegral_indicator_one hE]; rfl
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hEμ, lt_of_le_of_lt ha
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hεt)⟩
  have hRbd : {x | t < u x} ⊆ Metric.eball p (ENNReal.ofReal ρ) := by
    intro x hx
    by_contra hn
    have h0 := hsupp x hn
    have : t < 0 := by simpa [h0] using hx
    linarith [ht01.1]
  refine ⟨t, ht01, htreg, isSmoothBoundedSet_levelSet hu htreg hRbd, ?_, ha, hb⟩
  exact hasFinitePerimeter_iff.2 ⟨hFm, hFμ, lt_of_le_of_lt hb
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBt)⟩

end Level

end RicciGeometry
