module

public import RicciGeometry.Cone.VolumePinching
public import RicciGeometry.Cone.AnnulusSup

/-!
# Lemma 18.11 (printed form)

Lecture notes, Lemma 18.11 (p. 126, restated p. 130): "Let `(Mⁿ, g)` be a complete Riemannian
manifold satisfying (#0), (#1), (#2′) for `δ, ν > 0`. Let `ε > 0`. Then, for every
`x ∈ B_1(p) ∖ B_ε(p)`, there exists a minimizing unit-speed geodesic `γ : [0, 1] → M`, with
`γ(0) = p`, such that `d(x, γ(s)) ≤ Ψ(δ | n, ν, ε)` for some `s ∈ [0, 1]`."

Readings: `Ψ(δ | n, ν, ε)` as
`∀ τ > 0, ∃ δ₀ > 0, ∀ δ ∈ (0, δ₀]`; "minimizing unit-speed geodesic `γ : [0, 1] → M`" read
metrically: `γ : ℝ → M` with `d(γ s, γ t) = |s − t|` for `s, t ∈ [0, 1]` (as `edist = ofReal`);
`d(x, γ(s)) ≤ τ` as `edist x (γ s) ≤ ofReal τ`; `M` complete, not necessarily connected;
hypotheses (#0), (#1), (#2′) as in `lemma_18_10`.

**Route.** The notes prove only (37); the printed lemma is left as an exercise. The
proof here is a direct volume argument in polar coordinates (no limit space is needed): by
Bishop–Gromov along each ray, the pinching (#2′) bounds the volume carried by the rays from `p`
whose cut time is `≤ 2` by `K δ`; the ball `B_ρ(x)` has volume `≥ c₀(n, ν, ρ) > 0`; so for small
`δ` some ray of cut time `> 2` meets `B_ρ(x)`, and its first unit of length is the required
geodesic.

* `lemma_18_11_connected` — connected `M`, `n = m + 1`;
* **`lemma_18_11`** — Lemma 18.11.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Real

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclidean1811 (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

/-- The uniform constant `K = (cosh(16)^m V₀(16))² / (V₀(16) − V₀(2))` with
`V(2) V(16) ≤ K (V(16) − V(2))` for the models `−δ`, `0 < δ ≤ 1`. -/
def k1811 (m : ℕ) : ℝ :=
  (Real.cosh 16 ^ m * volModel (m + 1) 0 16) ^ 2 / (volModel (m + 1) 0 16 - volModel (m + 1) 0 2)

theorem k1811_bound (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < k1811 m ∧ volModel (m + 1) (-δ) 2 * volModel (m + 1) (-δ) 16 ≤
      k1811 m * (volModel (m + 1) (-δ) 16 - volModel (m + 1) (-δ) 2) := by
  have hA0 : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.add_one_pos m)
  have hκ : -δ ≤ 0 := by linarith
  have hn1 : 0 < m + 1 := Nat.add_one_pos m
  set V0 := volModel (m + 1) 0 with hV0
  set c16 := Real.cosh 16 ^ m with hc16
  set D0 := V0 16 - V0 2 with hD0
  have hD0pos : 0 < D0 := by
    rw [hD0, hV0, volModel_zero_curv hn1, volModel_zero_curv hn1, ← sub_div]
    apply div_pos _ (by positivity)
    rw [← mul_sub]
    exact mul_pos hA0 (sub_pos.2 (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)))
  set V := volModel (m + 1) (-δ) with hV
  have hV16 : 0 < V 16 := volModel_pos hn1 hκ (by norm_num)
  have hV16le : V 16 ≤ c16 * V0 16 := by
    have h := volModel_le_mul_volModel_zero (n := m + 1) hκ (r := 16) (by norm_num)
      (L := 16 ^ 2) (by nlinarith)
    rwa [Real.sqrt_sq (by norm_num), Nat.add_sub_cancel] at h
  have hD : D0 ≤ V 16 - V 2 := by
    rw [hD0, hV0, hV, ← integral_modelArea, ← integral_modelArea]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_modelArea _ _).intervalIntegrable _ _)
      ((continuous_modelArea _ _).intervalIntegrable _ _) fun t ht ↦ ?_
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    simp only [modelArea, sn_zero_curv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 (self_le_sn hκ ht0) _) hA0.le
  have hV2le : V 2 ≤ V 16 := by
    have := volModel_sub_nonneg (m + 1) hκ (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) ≤ 16)
    linarith
  have hV2 : 0 < V 2 := volModel_pos hn1 hκ (by norm_num)
  have hK0 : 0 < k1811 m := by
    unfold k1811
    have : 0 < c16 * V0 16 := by
      have : 0 < V0 16 := by rw [hV0, volModel_zero_curv hn1]; positivity
      positivity
    positivity
  refine ⟨hK0, ?_⟩
  have hKD : k1811 m * D0 = (c16 * V0 16) ^ 2 := div_mul_cancel₀ _ hD0pos.ne'
  have h1 : k1811 m * D0 ≤ k1811 m * (V 16 - V 2) := mul_le_mul_of_nonneg_left hD hK0.le
  have h2 : V 16 ^ 2 ≤ (c16 * V0 16) ^ 2 := pow_le_pow_left₀ hV16.le hV16le 2
  have h3 : V 2 * V 16 ≤ V 16 * V 16 := mul_le_mul_of_nonneg_right hV2le hV16.le
  nlinarith

section Connected

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- The radial integral `F_θ(r) = ∫₀ʳ 1_{t < c(θ)} J(θ, t) dt` (cut time truncated at `16`). -/
def radialMass (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))) (θ : sphere (0 : 𝔼 (m + 1)) 1)
    (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, (Iio (truncCutTime p (L θ) 16)).indicator (polarDensity p L θ) t

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem radialMass_nonneg (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)))
    (θ : sphere (0 : 𝔼 (m + 1)) 1) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radialMass p L θ r := by
  refine intervalIntegral.integral_nonneg hr fun t ht ↦ ?_
  by_cases h : t ∈ Iio (truncCutTime p (L θ) 16)
  · rw [indicator_of_mem h]; exact polarDensity_nonneg p L θ ht.1
  · rw [indicator_of_notMem h]

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- For rays with cut time `≤ 2`, the radial mass is constant after `2`. -/
theorem radialMass_eq_of_le (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)))
    (θ : sphere (0 : 𝔼 (m + 1)) 1) (hc : truncCutTime p (L θ) 16 ≤ 2) {r : ℝ} (hr : 2 ≤ r) :
    radialMass p L θ r = radialMass p L θ 2 := by
  unfold radialMass
  have hint : ∀ a b : ℝ, IntervalIntegrable
      ((Iio (truncCutTime p (L θ) 16)).indicator (polarDensity p L θ)) volume a b := fun a b ↦
    ((continuous_polarDensity p L θ).norm.intervalIntegrable a b).mono_fun'
      (((continuous_polarDensity p L θ).aestronglyMeasurable.indicator measurableSet_Iio))
      (Eventually.of_forall fun t ↦ by
        dsimp only
        rw [norm_indicator_eq_indicator_norm]
        exact indicator_le_self' (fun _ _ ↦ norm_nonneg _) t)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 2) (hint 2 r)]
  have h0 : ∫ t in (2 : ℝ)..r, (Iio (truncCutTime p (L θ) 16)).indicator (polarDensity p L θ) t
      = 0 := by
    rw [intervalIntegral.integral_of_le hr]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [indicator_of_notMem]
    simp only [mem_Iio, not_lt]
    linarith [ht.1]
  rw [h0, add_zero]

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- Bishop–Gromov along one ray: `r ↦ F_θ(r)/V(r)` is nonincreasing on `(0, 16]`. -/
theorem antitoneOn_radialMass_div {κ : ℝ} (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ)) {p : M}
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L)
    (θ : sphere (0 : 𝔼 (m + 1)) 1) :
    AntitoneOn (fun r ↦ radialMass p L θ r / volModel (m + 1) κ r) (Ioc 0 16) := by
  have hc : min (truncCutTime p (L θ) 16) 16 = truncCutTime p (L θ) 16 :=
    min_eq_left (truncCutTime_le p _ (by norm_num))
  have hg0 : ∀ t ∈ Ioo (0 : ℝ) 16, 0 < modelArea (m + 1) κ t := fun t ht ↦
    modelArea_pos (Nat.add_one_pos m) hκ ht.1
  have hA0 : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.add_one_pos m)
  have hray := (polarDensity_ray hRic hL θ 16).1
  have hJg : AntitoneOn (fun t ↦ polarDensity p L θ t / modelArea (m + 1) κ t)
      (Ioo 0 (min (truncCutTime p (L θ) 16) 16)) := by
    rw [hc]
    intro a ha b hb hab
    have := hray ha hb hab
    simp only [modelArea, Nat.add_sub_cancel, div_mul_eq_div_div_swap] at this ⊢
    exact div_le_div_of_nonneg_right this hA0.le
  have hfg := antitoneOn_indicator_div (c := truncCutTime p (L θ) 16) (R := 16)
    (fun t ht ↦ polarDensity_nonneg p L θ ht.1.le) hg0 hJg
  have hf : IntervalIntegrable ((Iio (truncCutTime p (L θ) 16)).indicator (polarDensity p L θ))
      volume 0 16 :=
    intervalIntegrable_indicator_Iio (by norm_num)
      ((continuous_polarDensity p L θ).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have h := antitoneOn_integral_div_integral hf
    ((continuous_modelArea (m + 1) κ).intervalIntegrable 0 16) hg0 hfg
  intro a ha b hb hab
  have := h ha hb hab
  simp only [integral_modelArea, volModel_zero_radius, sub_zero] at this
  exact this


end Connected

/-- **Lemma 18.11 on a connected manifold** (`n = m + 1`), for every `x ∈ B_1(p)`. -/
theorem lemma_18_11_connected (m : ℕ) {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ)) →
        ∀ p : M,
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel (m + 1) (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel (m + 1) (-δ) 16 < δ →
        ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ x : M, edist p x < ENNReal.ofReal 1 → ∃ γ : ℝ → M, γ 0 = p ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
          ∃ s ∈ Icc (0 : ℝ) 1, edist x (γ s) ≤ ENNReal.ofReal τ := by
  set ρ : ℝ := min (τ / 2) 1 with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρτ : 2 * ρ ≤ τ := by have := min_le_left (τ / 2) 1; linarith
  set c₀ : ℝ := ν * volModel (m + 1) (-1) ρ / volModel (m + 1) (-1) 2 with hc₀def
  have hc₀ : 0 < c₀ := by
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) hρ
    have := volModel_pos (n := m + 1) (by omega) (κ := -1) (by norm_num) (r := 2) (by norm_num)
    positivity
  obtain ⟨hK0, -⟩ := k1811_bound m one_pos le_rfl
  refine ⟨min 1 (c₀ / (2 * k1811 m)), lt_min one_pos (by positivity), ?_⟩
  intro δ hδ hδ₀ M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p h2' hν1 x hx
  have hδ1 : δ ≤ 1 := hδ₀.trans (min_le_left _ _)
  have hδc : δ ≤ c₀ / (2 * k1811 m) := hδ₀.trans (min_le_right _ _)
  have hκ : -δ ≤ 0 := by linarith
  have hR := ricciGE_mul_neg_of_pinching hRic
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  obtain ⟨-, hKb⟩ := k1811_bound m hδ hδ1
  set K := k1811 m with hKdef
  set V := volModel (m + 1) (-δ) with hV
  have hVpos : ∀ r : ℝ, 0 < r → 0 < V r := fun r hr ↦ volModel_pos (Nat.add_one_pos m) hκ hr
  set σ : Measure (sphere (0 : 𝔼 (m + 1)) 1) := (volume : Measure (𝔼 (m + 1))).toSphere with hσ
  set F := radialMass p L with hF
  set c₂ : sphere (0 : 𝔼 (m + 1)) 1 → ℝ := fun θ ↦ truncCutTime p (L θ) 16 with hc₂
  set g : sphere (0 : 𝔼 (m + 1)) 1 → ℝ≥0∞ := fun θ ↦
    if c₂ θ ≤ 2 then ENNReal.ofReal (F θ 2) else 0 with hg
  -- per-ray inequality
  have hKinv : 1 / V 16 + K⁻¹ ≤ 1 / V 2 := by
    have h2 := hVpos 2 (by norm_num)
    have h16 := hVpos 16 (by norm_num)
    have : K⁻¹ * (V 2 * V 16) ≤ V 16 - V 2 := (inv_mul_le_iff₀ hK0).2 hKb
    rw [div_add' _ _ _ h16.ne', div_le_div_iff₀ h16 h2]
    nlinarith
  have hpt : ∀ θ, ENNReal.ofReal (F θ 16 / V 16) + ENNReal.ofReal K⁻¹ * g θ ≤
      ENNReal.ofReal (F θ δ / V δ) := by
    intro θ
    have hanti := antitoneOn_radialMass_div hκ hR hL θ
    have hδ16 : F θ 16 / V 16 ≤ F θ δ / V δ :=
      hanti ⟨hδ, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
    have hδ2 : F θ 2 / V 2 ≤ F θ δ / V δ :=
      hanti ⟨hδ, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
    by_cases hb : c₂ θ ≤ 2
    · simp only [hg, hb, ↓reduceIte]
      have h16 : F θ 16 = F θ 2 := radialMass_eq_of_le p L θ hb (by norm_num)
      have hF2 := radialMass_nonneg p L θ (r := 2) (by norm_num)
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hK0.le), ← ENNReal.ofReal_add
        (div_nonneg (radialMass_nonneg p L θ (by norm_num)) (hVpos 16 (by norm_num)).le)
        (mul_nonneg (inv_nonneg.2 hK0.le) hF2)]
      apply ENNReal.ofReal_le_ofReal
      rw [show radialMass p L θ 16 = radialMass p L θ 2 from h16]
      calc F θ 2 / V 16 + K⁻¹ * F θ 2 = F θ 2 * (1 / V 16 + K⁻¹) := by ring
        _ ≤ F θ 2 * (1 / V 2) := mul_le_mul_of_nonneg_left hKinv hF2
        _ = F θ 2 / V 2 := by ring
        _ ≤ _ := hδ2
    · simp only [hg, hb, ↓reduceIte, mul_zero, add_zero]
      exact ENNReal.ofReal_le_ofReal hδ16
  have hint : ∫⁻ θ, ENNReal.ofReal (F θ 16 / V 16) ∂σ + ENNReal.ofReal K⁻¹ * ∫⁻ θ, g θ ∂σ ≤
      ∫⁻ θ, ENNReal.ofReal (F θ δ / V δ) ∂σ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (le_lintegral_add _ _).trans (lintegral_mono hpt)
  have hdivint : ∀ r : ℝ, 0 < r → r ≤ 16 → ∫⁻ θ, ENNReal.ofReal (F θ r / V r) ∂σ =
      ENNReal.ofReal ((μ (eball p (ENNReal.ofReal r))).toReal / V r) := by
    intro r hr hr16
    have hRn : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-δ)) := by
      rw [mul_neg]; exact hRic
    have hfin : μ (eball p (ENNReal.ofReal r)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (measure_eball_le_volModel_of_ricciGE_of_le (by omega) hRn hμ p hr.le (Or.inl hκ))
    rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      measure_eball_eq_polar_integral hμ hL hr.le hr16, ← lintegral_mul_const' _ _
        ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ ↦ ?_
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (radialMass_nonneg p L θ hr.le)]
    rfl
  have hpin : ENNReal.ofReal ((μ (eball p (ENNReal.ofReal δ))).toReal / V δ) <
      ENNReal.ofReal ((μ (eball p (ENNReal.ofReal 16))).toReal / V 16) + ENNReal.ofReal δ := by
    have h0 : 0 ≤ (μ (eball p (ENNReal.ofReal 16))).toReal / V 16 :=
      div_nonneg ENNReal.toReal_nonneg (hVpos 16 (by norm_num)).le
    rw [← ENNReal.ofReal_add h0 hδ.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hX : ENNReal.ofReal K⁻¹ * ∫⁻ θ, g θ ∂σ < ENNReal.ofReal δ := by
    have h1 := hint
    rw [hdivint 16 (by norm_num) le_rfl, hdivint δ hδ (by linarith)] at h1
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).1 (h1.trans_lt hpin)
  -- a ray of cut time `> 2` meets `B_ρ(x)`
  have hgood : ∃ θ : sphere (0 : 𝔼 (m + 1)) 1, 2 < c₂ θ ∧ ∃ t ∈ Ioo (0 : ℝ) 2,
      expMap (E := 𝔼 (m + 1)) p (t • L θ) ∈ eball x (ENNReal.ofReal ρ) := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hAm : MeasurableSet (eball x (ENNReal.ofReal ρ)) := isOpen_eball.measurableSet
    have hsub : eball x (ENNReal.ofReal ρ) ⊆ eball p (ENNReal.ofReal 2) := fun y hy ↦ by
      rw [mem_eball'] at hy ⊢
      calc edist p y ≤ edist p x + edist x y := edist_triangle _ _ _
        _ < ENNReal.ofReal 1 + ENNReal.ofReal ρ := ENNReal.add_lt_add hx hy
        _ = ENNReal.ofReal (1 + ρ) := (ENNReal.ofReal_add zero_le_one hρ.le).symm
        _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
    have hpolar := measure_inter_eball_eq_polar (Nat.add_one_pos m) hμ hL hAm 2
    rw [inter_eq_left.2 hsub] at hpolar
    have hle : μ (eball x (ENNReal.ofReal ρ)) ≤ ∫⁻ θ, g θ ∂σ := by
      rw [hpolar]
      refine lintegral_mono fun θ ↦ ?_
      have htr : truncCutTime p (L θ) 2 = min (c₂ θ) 2 :=
        truncCutTime_eq_min p (L θ) (by norm_num) (by norm_num)
      by_cases hb : c₂ θ ≤ 2
      · simp only [hg, hb, ↓reduceIte]
        calc ∫⁻ t in Ioo 0 (truncCutTime p (L θ) 2),
              (eball x (ENNReal.ofReal ρ)).indicator 1 (expMap (E := 𝔼 (m + 1)) p (t • L θ)) *
                ENNReal.ofReal (polarDensity p L θ t) ∂volume
            ≤ ∫⁻ t in Ioo 0 (min (c₂ θ) 2), ENNReal.ofReal (polarDensity p L θ t) := by
              rw [htr]
              refine lintegral_mono fun t ↦ ?_
              by_cases ht : expMap (E := 𝔼 (m + 1)) p (t • L θ) ∈ eball x (ENNReal.ofReal ρ)
              · rw [indicator_of_mem ht, Pi.one_apply, one_mul]
              · rw [indicator_of_notMem ht, zero_mul]; exact bot_le
          _ = ENNReal.ofReal (F θ 2) :=
              lintegral_Ioo_min_eq (continuous_polarDensity p L θ)
                (fun t ht ↦ polarDensity_nonneg p L θ ht.le) _ (by norm_num)
      · simp only [hg, hb, ↓reduceIte]
        rw [htr, min_eq_right (by linarith : (2 : ℝ) ≤ c₂ θ)]
        refine le_of_eq ((setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans
          (lintegral_zero))
        rw [indicator_of_notMem (hno θ (lt_of_not_ge hb) t ht), zero_mul]
    have hRic1 : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-1)) := fun z e v ↦ by
      have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
      have h1 : (((m + 1 : ℕ) : ℝ) - 1) * (-1) ≤ -((((m + 1 : ℕ) : ℝ) - 1) * δ) := by
        rw [hm1]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
      exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (hRic z e v)
    have hνB : ENNReal.ofReal ν ≤ μ (eball p (ENNReal.ofReal 1)) :=
      (ENNReal.ofReal_le_ofReal hν1).trans ENNReal.ofReal_toReal_le
    have hc₀μ := ofReal_le_measure_eball_of_mem (by omega) hRic1 hμ hx hνB hρ (by linarith)
    have hlt : ENNReal.ofReal K⁻¹ * ENNReal.ofReal c₀ < ENNReal.ofReal δ :=
      lt_of_le_of_lt (by gcongr; exact hc₀μ.trans hle) hX
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hK0.le),
      ENNReal.ofReal_lt_ofReal_iff hδ] at hlt
    have : c₀ / (2 * K) < K⁻¹ * c₀ := by
      rw [div_eq_inv_mul, mul_inv, mul_comm 2⁻¹ K⁻¹, mul_assoc]
      have : 2⁻¹ * c₀ < c₀ := by linarith
      exact mul_lt_mul_of_pos_left this (inv_pos.2 hK0)
    linarith
  -- the geodesic
  obtain ⟨θ, hθc, t₀, ht₀, hmem⟩ := hgood
  have hθ1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := by rw [hL.tnorm]; simp
  have hcut : ENNReal.ofReal 2 < cutTime p (L θ) := by
    have h16 : min (cutTime p (L θ)) (ENNReal.ofReal 16) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    have : ENNReal.ofReal 2 < min (cutTime p (L θ)) (ENNReal.ofReal 16) :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) h16).2 hθc
    exact lt_of_lt_of_le this (min_le_left _ _)
  obtain ⟨s₁, hs₁, hsd⟩ := (smul_mem_segInt_iff (p := p) (θ := L θ) two_pos).2 hcut
  have hT : ((s₁ * 2 : ℝ) • L θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by
    rw [mul_smul]; exact hsd
  have hT2 : (2 : ℝ) ≤ s₁ * 2 := by nlinarith
  set γ : ℝ → M := fun r ↦ expMap (E := 𝔼 (m + 1)) p (r • L θ) with hγ
  have hγd : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 2 → b ∈ Icc (0 : ℝ) 2 →
      edist (γ a) (γ b) = ENNReal.ofReal |a - b| := fun a b ha hb ↦
    edist_expMap_smul_of_mem_segDom hθ1 hT ⟨ha.1, ha.2.trans hT2⟩ ⟨hb.1, hb.2.trans hT2⟩
  have ht₀2 : t₀ ∈ Icc (0 : ℝ) 2 := ⟨ht₀.1.le, ht₀.2.le⟩
  have hpt₀ : edist p (γ t₀) = ENNReal.ofReal t₀ :=
    edist_expMap_smul_eq_of_mem_segDom hθ1 hT ⟨ht₀.1.le, ht₀.2.le.trans hT2⟩
  have hxt : edist x (γ t₀) < ENNReal.ofReal ρ := by rw [edist_comm]; exact hmem
  have ht₀1 : t₀ < 1 + ρ := by
    have : ENNReal.ofReal t₀ < ENNReal.ofReal (1 + ρ) := by
      rw [← hpt₀, ENNReal.ofReal_add zero_le_one hρ.le]
      exact (edist_triangle _ _ _).trans_lt (ENNReal.add_lt_add hx hxt)
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 this
  refine ⟨γ, expMap_zero_smul p (L θ), fun a ha b hb ↦ hγd a b ⟨ha.1, by linarith [ha.2]⟩
    ⟨hb.1, by linarith [hb.2]⟩, ?_⟩
  rcases le_or_gt t₀ 1 with h1 | h1
  · exact ⟨t₀, ⟨ht₀.1.le, h1⟩, hxt.le.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have h2 : edist (γ t₀) (γ 1) = ENNReal.ofReal (t₀ - 1) := by
      rw [hγd t₀ 1 ht₀2 ⟨zero_le_one, by norm_num⟩, abs_of_pos (by linarith)]
    calc edist x (γ 1) ≤ edist x (γ t₀) + edist (γ t₀) (γ 1) := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal ρ + ENNReal.ofReal (t₀ - 1) := add_le_add hxt.le h2.le
      _ = ENNReal.ofReal (ρ + (t₀ - 1)) := (ENNReal.ofReal_add hρ.le (by linarith)).symm
      _ ≤ ENNReal.ofReal τ := ENNReal.ofReal_le_ofReal (by linarith)

/-- **Lemma 18.11** (lecture notes, p. 126, restated p. 130), as printed: for every `n`, `ν > 0`,
`ε > 0` and `τ > 0` there is `δ₀ > 0` such that for every `δ ∈ (0, δ₀]`, every complete
Riemannian `n`-manifold `M` with Riemannian volume `μ` and `Ric ≥ −(n − 1)δ` (#0), every `p` with
(#2′) and `|B_1(p)| ≥ ν` (#1), and every `x ∈ B_1(p) ∖ B_ε(p)`, there is a minimizing unit-speed
geodesic `γ : [0, 1] → M` (`d(γ s, γ t) = |s − t|` on `[0, 1]`) with `γ(0) = p` and
`d(x, γ(s)) ≤ τ` for some `s ∈ [0, 1]`. -/
theorem lemma_18_11 (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M,
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∀ x ∈ annulus p ε 1, ∃ γ : ℝ → M, γ 0 = p ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
          ∃ s ∈ Icc (0 : ℝ) 1, edist x (γ s) ≤ ENNReal.ofReal τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the annulus is empty
    refine ⟨1, one_pos, fun δ _ _ M _ _ _ _ _ _ _ _ _ μ _ _ p _ _ x hx ↦ ?_⟩
    exfalso
    have hx1 : edist p x ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hx.1)
    have := eq_of_edist_ne_top_of_dim_zero hx1
    subst this
    exact hx.2 (mem_eball_self (ENNReal.ofReal_pos.2 hε))
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨δ₀, hδ₀, hmain⟩ := lemma_18_11_connected.{u} m hν hτ
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ M _ _ _ _ _ _ _ _ _ μ hμ hRic p h2' hν1 x hx ↦ ?_⟩
  set U := componentOpens (𝔼 (m + 1)) p with hUdef
  set pU : U := ⟨p, mem_componentOpens _ p⟩ with hpU
  have hball : ∀ r : ℝ, μ.comap Subtype.val (eball pU (ENNReal.ofReal r)) =
      μ (eball p (ENNReal.ofReal r)) := fun r ↦
    comap_eball_component (𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) μ p _
  have hxU : x ∈ (U : Set M) :=
    mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 (m + 1)))
      (ne_top_of_lt (mem_eball'.1 hx.1))
  obtain ⟨γ, hγ0, hγd, s, hs, hxs⟩ := hmain δ hδ hδδ₀ U (μ.comap Subtype.val)
    (isRiemannianVolume_comap U hμ) (ricciGE_restrict U hRic) pU
    (by simp only [hball]; exact h2') (by rw [hball]; exact hν1) ⟨x, hxU⟩ (mem_eball'.1 hx.1)
  exact ⟨fun r ↦ (γ r : M), congrArg Subtype.val hγ0, fun a ha b hb ↦ hγd a ha b hb, s, hs, hxs⟩

end RicciGeometry
