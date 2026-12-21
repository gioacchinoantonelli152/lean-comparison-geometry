module

public import RicciGeometry.Cone.PolarPerimeter
public import RicciGeometry.Comparison.BishopGromovFull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Volume pinching toolkit for Lecture 18: (#2′) ⇒ (#2), (α₀) and (35)

Lecture notes, proof of Theorem 18.7, p. 122 ("Step 1: From (#2′) to a control of boundaries").
Notation: `Ric ≥ −(n − 1)δ` (#0), `|B_1(p)| ≥ ν` (#1),
(#2′) `|B_δ(p)|/V(n,−δ,δ) − |B_16(p)|/V(n,−δ,16) < δ`,
(#2) `|B_8(p)|/V(n,−δ,8) − |B_16(p)|/V(n,−δ,16) < δ`;
`V(n,k,r) = volModel n k r`, `S(n,k,r) = modelArea n k r`, `|·|` the Riemannian volume read as a
real number (`ballVolume`, finite on a complete manifold). `Per(B_s(p))` is replaced by the polar
perimeter `P(s)` (`RicciGeometry.polarPerimeter`).

* `pinching_eight_of_pinching` — "(#2′) is stronger than (#2)": for `0 < δ ≤ 8`, (#0) and (#2′)
  imply (#2) (Bishop–Gromov monotonicity; every `n`, `M` not necessarily connected).
* `perimeter_ratio_ge` — the first three lines of the display on p. 122: for `δ ≤ s < 16`,
  `P(s)/S(s) ≥ |B_s|/V(s) − δ V(16)/(V(16) − V(s))`.
* `alpha_zero` — **(α₀)** in the explicit form of the last line of that display at `s = δ`:
  `P(δ)/S(δ) ≥ |B_δ|/V(δ) · (1 − δ V(16) V(1)/(ν (V(16) − V(δ))))`, `δ ≤ 1`.
* `eq_thirtyfive` — **(35)** ("Exercise!"): under (#0) and (#2) there is `C = C(n)` with
  `|n |B_s(p)| − s P(s)| ≤ C δ` for all `0 < s ≤ 8`, uniformly in `δ ∈ (0, 1]`. Proof:
  `H(s) = V(s) P(s)/S(s) − |B_s|` satisfies `H ≤ 0`, `H` nonincreasing, and (#2) bounds
  `−H(8)`; the model term `n V(s) − s S(s)` is `O(δ)`.

The polar statements are for `M` complete **and connected** (the polar coordinates of
`intermediate_curvature` are stated on connected manifolds), dimension `n = m + 1`, with orthonormal
coordinates `L` at `p`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal Manifold ContDiff Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The volume `|B_s(p)|` of the open ball, as a real number. -/
def ballVolume {M : Type u} [EMetricSpace M] [MeasurableSpace M] (μ : Measure M) (p : M)
    (s : ℝ) : ℝ :=
  (μ (eball p (ENNReal.ofReal s))).toReal

theorem ballVolume_zero {M : Type u} [EMetricSpace M] [MeasurableSpace M] (μ : Measure M)
    (p : M) : ballVolume μ p 0 = 0 := by
  simp [ballVolume]

theorem volModel_zero_radius (n : ℕ) (κ : ℝ) : volModel n κ 0 = 0 := by
  simp [volModel]

section General

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- Bishop–Gromov monotonicity for the real ratios `|B_r|/V(r)` (`n ≥ 1`, `k ≤ 0`). -/
theorem ballVolume_div_volModel_antitone [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (p : M) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    ballVolume μ p s / volModel n k s ≤ ballVolume μ p r / volModel n k r := by
  have hs : 0 < s := hr.trans_le hrs
  have h := antitoneOn_measure_eball_div_volModel_of_ricciGE hn hRic hμ p ⟨hr, Or.inl hk⟩
    ⟨hs, Or.inl hk⟩ hrs
  simp only at h
  have hVr : 0 < volModel n k r := volModel_pos hn hk hr
  have hVs : 0 < volModel n k s := volModel_pos hn hk hs
  have hfin : μ (eball p (ENNReal.ofReal r)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (measure_eball_le_volModel_of_ricciGE_of_le hn hRic hμ p hr.le (Or.inl hk))
  have := ENNReal.toReal_mono (ENNReal.div_ne_top hfin (ENNReal.ofReal_pos.2 hVr).ne') h
  rwa [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal hVs.le,
    ENNReal.toReal_ofReal hVr.le] at this

/-- **(#2′) implies (#2)** (p. 122: "We will assume the stronger (#2′)"): for `0 < δ ≤ 8`, under
`Ric ≥ −(n − 1)δ` on a complete manifold, (#2′) implies (#2). -/
theorem pinching_eight_of_pinching [CompleteSpace M] {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 8)
    (hRic : RicciGE n M (-(((n : ℝ) - 1) * δ))) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    (p : M)
    (h2' : ballVolume μ p δ / volModel n (-δ) δ - ballVolume μ p 16 / volModel n (-δ) 16 < δ) :
    ballVolume μ p 8 / volModel n (-δ) 8 - ballVolume μ p 16 / volModel n (-δ) 16 < δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ r, volModel 0 (-δ) r = 0 := fun r ↦ by simp [volModel, sphereArea]
    simp only [h0, div_zero, sub_zero]
    exact hδ
  · have hRic' : RicciGE n M (((n : ℝ) - 1) * (-δ)) := by rw [mul_neg]; exact hRic
    have := ballVolume_div_volModel_antitone hn (by linarith) hRic' hμ p hδ hδ8
    linarith

end General

section Polar

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]
  {μ : Measure M} {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {κ : ℝ}

theorem volModel_sub_nonneg (n : ℕ) {κ a b : ℝ} (hκ : κ ≤ 0) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ volModel n κ b - volModel n κ a := by
  rw [← integral_modelArea]
  exact intervalIntegral.integral_nonneg hab fun t ht ↦ modelArea_nonneg n hκ (ha.trans ht.1)

theorem volModel_sub_pos {n : ℕ} (hn : 0 < n) {κ a b : ℝ} (hκ : κ ≤ 0) (ha : 0 ≤ a)
    (hab : a < b) : 0 < volModel n κ b - volModel n κ a := by
  rw [← integral_modelArea]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_modelArea n κ).intervalIntegrable _ _)
    (fun t ht ↦ modelArea_pos hn hκ (ha.trans_lt ht.1)) hab

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
theorem lintegral_Ioc_polarPerimeter_le (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ))
    (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, polarPerimeter p L t ≤
      ENNReal.ofReal (volModel (m + 1) κ b - volModel (m + 1) κ a) := by
  rw [← lintegral_Ioc_modelArea (m + 1) hκ ha hab]
  exact setLIntegral_mono' measurableSet_Ioc fun t ht ↦
    polarPerimeter_le_modelArea hRic hL t

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
theorem lintegral_Ioc_polarPerimeter_ne_top (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ))
    (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, polarPerimeter p L t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_Ioc_polarPerimeter_le hκ hRic hL ha hab)

/-- `|B_b| − |B_a| = ∫_{(a,b]} P` (real form), `0 ≤ a ≤ b`. -/
theorem ballVolume_sub_eq (hμ : IsRiemannianVolume (m + 1) M μ) (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ballVolume μ p b - ballVolume μ p a = (∫⁻ t in Ioc a b, polarPerimeter p L t).toReal := by
  unfold ballVolume
  rw [measure_eball_eq_lintegral_polarPerimeter hμ hL (ha.trans hab),
    measure_eball_eq_lintegral_polarPerimeter hμ hL ha, ← Ioc_union_Ioc_eq_Ioc ha hab,
    lintegral_union (A := Ioc 0 a) (B := Ioc a b) measurableSet_Ioc
      (Set.disjoint_left.2 fun x (hx : x ∈ Ioc 0 a) (hx' : x ∈ Ioc a b) ↦
        absurd hx.2 (not_le.2 hx'.1)),
    ENNReal.toReal_add (lintegral_Ioc_polarPerimeter_ne_top hκ hRic hL le_rfl ha)
      (lintegral_Ioc_polarPerimeter_ne_top hκ hRic hL ha hab)]
  ring

/-- Real form of the inner integrated comparison: `P(r)(V(b) − V(a)) ≤ S(r)(|B_b| − |B_a|)` for
`0 ≤ a ≤ b ≤ r`, `0 < r`. -/
theorem perimeter_mul_volModel_le (hμ : IsRiemannianVolume (m + 1) M μ) (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {a b r : ℝ} (hr : 0 < r)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbr : b ≤ r) :
    (polarPerimeter p L r).toReal * (volModel (m + 1) κ b - volModel (m + 1) κ a) ≤
      modelArea (m + 1) κ r * (ballVolume μ p b - ballVolume μ p a) := by
  have h := modelArea_le_lintegral_Ioc hκ hRic hL ha hab hbr
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (lintegral_Ioc_polarPerimeter_ne_top hκ hRic hL ha hab)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (volModel_sub_nonneg _ hκ ha hab), ENNReal.toReal_ofReal (modelArea_nonneg _ hκ hr.le),
    ← ballVolume_sub_eq hμ hκ hRic hL ha hab] at this

/-- Real form of the outer integrated comparison: `S(r)(|B_b| − |B_a|) ≤ P(r)(V(b) − V(a))` for
`0 < r ≤ a ≤ b`. -/
theorem volModel_mul_le_perimeter (hμ : IsRiemannianVolume (m + 1) M μ) (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {a b r : ℝ} (hr : 0 < r)
    (hra : r ≤ a) (hab : a ≤ b) :
    modelArea (m + 1) κ r * (ballVolume μ p b - ballVolume μ p a) ≤
      (polarPerimeter p L r).toReal * (volModel (m + 1) κ b - volModel (m + 1) κ a) := by
  have ha : 0 ≤ a := hr.le.trans hra
  have h := lintegral_Ioc_le_modelArea hκ hRic hL hr hra hab
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (polarPerimeter_ne_top hRic hL r)
    ENNReal.ofReal_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (volModel_sub_nonneg _ hκ ha hab), ENNReal.toReal_ofReal (modelArea_nonneg _ hκ hr.le),
    ← ballVolume_sub_eq hμ hκ hRic hL ha hab] at this

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
theorem perimeter_mul_le_real (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ))
    (hL : IsOrthonormalCoord p L) {t t' : ℝ} (ht : 0 < t) (htt' : t ≤ t') :
    (polarPerimeter p L t').toReal * modelArea (m + 1) κ t ≤
      (polarPerimeter p L t).toReal * modelArea (m + 1) κ t' := by
  have h := polarPerimeter_mul_le hκ hRic hL ht htt'
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (polarPerimeter_ne_top hRic hL t)
    ENNReal.ofReal_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (modelArea_nonneg _ hκ ht.le), ENNReal.toReal_ofReal
    (modelArea_nonneg _ hκ (ht.le.trans htt'))] at this

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
theorem perimeter_le_modelArea_real (hκ : κ ≤ 0) (hRic : RicciGE (m + 1) M (m * κ))
    (hL : IsOrthonormalCoord p L) {t : ℝ} (ht : 0 < t) :
    (polarPerimeter p L t).toReal ≤ modelArea (m + 1) κ t := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (polarPerimeter_le_modelArea hRic hL t)
  rwa [ENNReal.toReal_ofReal (modelArea_nonneg _ hκ ht.le)] at this

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
  [ConnectedSpace M] in
theorem ricciGE_mul_neg_of_pinching {δ : ℝ}
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) : RicciGE (m + 1) M (m * (-δ)) := by
  convert hRic using 1
  push_cast
  ring

/-- First three lines of the display on p. 122: under (#0) and (#2′), for `δ ≤ s < 16`,
`P(s)/S(s) ≥ |B_s|/V(s) − δ V(16)/(V(16) − V(s))`. -/
theorem perimeter_ratio_ge {δ : ℝ} (hδ : 0 < δ) (hμ : IsRiemannianVolume (m + 1) M μ)
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (hL : IsOrthonormalCoord p L)
    (h2' : ballVolume μ p δ / volModel (m + 1) (-δ) δ -
      ballVolume μ p 16 / volModel (m + 1) (-δ) 16 < δ) {s : ℝ} (hδs : δ ≤ s) (hs16 : s < 16) :
    ballVolume μ p s / volModel (m + 1) (-δ) s -
        δ * volModel (m + 1) (-δ) 16 / (volModel (m + 1) (-δ) 16 - volModel (m + 1) (-δ) s) ≤
      (polarPerimeter p L s).toReal / modelArea (m + 1) (-δ) s := by
  have hκ : -δ ≤ 0 := by linarith
  have hs : 0 < s := hδ.trans_le hδs
  have hR := ricciGE_mul_neg_of_pinching hRic
  have hRn : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-δ)) := by rw [mul_neg]; exact hRic
  set V := volModel (m + 1) (-δ) with hV
  set B := ballVolume μ p with hB
  set S := modelArea (m + 1) (-δ) with hS
  set Ps := (polarPerimeter p L s).toReal with hPs
  have hVs : 0 < V s := volModel_pos (Nat.add_one_pos m) hκ hs
  have hV16 : 0 < V 16 := volModel_pos (Nat.add_one_pos m) hκ (by norm_num)
  have hD : 0 < V 16 - V s := volModel_sub_pos (Nat.add_one_pos m) hκ hs.le hs16
  have hSs : 0 < S s := modelArea_pos (Nat.add_one_pos m) hκ hs
  -- outer comparison on `(s, 16]`
  have h1 : S s * (B 16 - B s) ≤ Ps * (V 16 - V s) :=
    volModel_mul_le_perimeter hμ hκ hR hL hs le_rfl hs16.le
  -- Bishop–Gromov: `|B_s|/V(s) ≤ |B_δ|/V(δ)`
  have h2 : B s / V s ≤ B δ / V δ := ballVolume_div_volModel_antitone (by omega) hκ hRn hμ p hδ hδs
  set r := B s / V s with hr
  have h3 : V 16 * (r - δ) ≤ B 16 := by
    have : r - δ < B 16 / V 16 := by linarith
    have := (lt_div_iff₀ hV16).1 this
    linarith
  have hBs : B s = r * V s := (div_mul_cancel₀ _ hVs.ne').symm
  have h4 : S s * (r * (V 16 - V s) - δ * V 16) ≤ Ps * (V 16 - V s) := by
    refine le_trans ?_ h1
    apply mul_le_mul_of_nonneg_left _ hSs.le
    nlinarith
  rw [le_div_iff₀ hSs]
  have h5 : (r - δ * V 16 / (V 16 - V s)) * (V 16 - V s) = r * (V 16 - V s) - δ * V 16 := by
    rw [sub_mul, div_mul_cancel₀ _ hD.ne']
  have h6 : (r - δ * V 16 / (V 16 - V s)) * S s * (V 16 - V s) ≤ Ps * (V 16 - V s) := by
    calc (r - δ * V 16 / (V 16 - V s)) * S s * (V 16 - V s)
        = S s * (r * (V 16 - V s) - δ * V 16) := by rw [← h5]; ring
      _ ≤ _ := h4
  exact le_of_mul_le_mul_right h6 hD

/-- **(α₀)** (p. 122), in the explicit form of the last line of the display at `s = δ`:
under (#0), (#1), (#2′) with `0 < δ ≤ 1`,
`P(δ)/S(δ) ≥ |B_δ|/V(δ) · (1 − δ V(16) V(1)/(ν (V(16) − V(δ))))`. -/
theorem alpha_zero {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hμ : IsRiemannianVolume (m + 1) M μ)
    (hRic : RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ))) (hL : IsOrthonormalCoord p L)
    (h1 : ν ≤ ballVolume μ p 1)
    (h2' : ballVolume μ p δ / volModel (m + 1) (-δ) δ -
      ballVolume μ p 16 / volModel (m + 1) (-δ) 16 < δ) :
    ballVolume μ p δ / volModel (m + 1) (-δ) δ *
        (1 - δ * volModel (m + 1) (-δ) 16 * volModel (m + 1) (-δ) 1 /
          (ν * (volModel (m + 1) (-δ) 16 - volModel (m + 1) (-δ) δ))) ≤
      (polarPerimeter p L δ).toReal / modelArea (m + 1) (-δ) δ := by
  have hκ : -δ ≤ 0 := by linarith
  have hRn : RicciGE (m + 1) M ((((m + 1 : ℕ) : ℝ) - 1) * (-δ)) := by rw [mul_neg]; exact hRic
  set V := volModel (m + 1) (-δ) with hV
  have hV1 : 0 < V 1 := volModel_pos (Nat.add_one_pos m) hκ one_pos
  have hD : 0 < V 16 - V δ := volModel_sub_pos (Nat.add_one_pos m) hκ hδ.le (by linarith)
  -- `ν / V(1) ≤ |B_δ|/V(δ)`
  have hBG : ballVolume μ p 1 / V 1 ≤ ballVolume μ p δ / V δ :=
    ballVolume_div_volModel_antitone (by omega) hκ hRn hμ p hδ hδ1
  set r := ballVolume μ p δ / V δ with hr
  have hνr : ν ≤ r * V 1 := by
    have : ν / V 1 ≤ r := (div_le_div_of_nonneg_right h1 hV1.le).trans hBG
    rwa [div_le_iff₀ hV1] at this
  set q := δ * V 16 / (V 16 - V δ) with hq
  have h : r - q ≤ (polarPerimeter p L δ).toReal / modelArea (m + 1) (-δ) δ :=
    perimeter_ratio_ge hδ hμ hRic hL h2' le_rfl (by linarith)
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hδ.le (volModel_pos (Nat.add_one_pos m) hκ
    (by norm_num)).le) hD.le
  have hexpr : δ * V 16 * V 1 / (ν * (V 16 - V δ)) = q * (V 1 / ν) := by
    rw [hq, div_mul_div_comm, mul_comm (V 16 - V δ) ν]
  rw [hexpr]
  have h1' : 1 ≤ r * (V 1 / ν) := by
    rw [mul_div_assoc', le_div_iff₀ hν, one_mul]; exact hνr
  have : q ≤ r * (q * (V 1 / ν)) := by nlinarith
  nlinarith

end Polar

/-- Uniform model bound: `|n V(s) − s S(s)| ≤ C₁ δ` for `0 < s ≤ 8`, `0 < δ ≤ 1`, curvature `−δ`. -/
theorem abs_volModel_sub_modelArea_le (m : ℕ) {δ s : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s)
    (hs8 : s ≤ 8) :
    |((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ) s - s * modelArea (m + 1) (-δ) s| ≤
      sphereArea (m + 1) * 8 ^ (m + 1) * (32 * m * Real.exp (32 * m)) * δ := by
  have hκ : -δ ≤ 0 := by linarith
  have hA0 : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.add_one_pos m)
  set A := sphereArea (m + 1) with hA
  set c := Real.cosh √(δ * 8 ^ 2) ^ m with hc
  have hL : -(-δ) * s ^ 2 ≤ δ * 8 ^ 2 := by
    have : s ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ hs.le hs8 2
    nlinarith
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  set X := A * s ^ (m + 1) with hX
  have hX0 : 0 ≤ X := mul_nonneg hA0.le (pow_nonneg hs.le _)
  have hNV0 : ((m + 1 : ℕ) : ℝ) * volModel (m + 1) 0 s = X := by
    rw [volModel_zero_curv (Nat.add_one_pos m) s, ← hA, hX]
    field_simp
  have hc1 : 1 ≤ c := one_le_pow₀ (Real.one_le_cosh _)
  have i1 : X ≤ ((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ) s := by
    rw [← hNV0]
    exact mul_le_mul_of_nonneg_left (volModel_zero_le (Nat.add_one_pos m) hκ hs.le)
      (Nat.cast_nonneg _)
  have i2 : ((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ) s ≤ c * X := by
    have h : volModel (m + 1) (-δ) s ≤ c * volModel (m + 1) 0 s := by
      have h' := volModel_le_mul_volModel_zero (n := m + 1) hκ hs.le hL
      rwa [Nat.add_sub_cancel] at h'
    rw [← hNV0]
    calc ((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ) s
        ≤ ((m + 1 : ℕ) : ℝ) * (c * volModel (m + 1) 0 s) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring
  have hsn1 : s ≤ sn (-δ) s := self_le_sn hκ hs.le
  have hsn2 : sn (-δ) s ≤ Real.cosh √(δ * 8 ^ 2) * s := sn_le_cosh_mul hκ hs.le hL
  have hSdef : s * modelArea (m + 1) (-δ) s = A * s * sn (-δ) s ^ m := by
    simp only [modelArea, Nat.add_sub_cancel, ← hA]; ring
  have hXdef : X = A * s * s ^ m := by rw [hX, pow_succ]; ring
  have i3 : X ≤ s * modelArea (m + 1) (-δ) s := by
    rw [hSdef, hXdef]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsn1 m)
      (mul_nonneg hA0.le hs.le)
  have i4 : s * modelArea (m + 1) (-δ) s ≤ c * X := by
    rw [hSdef, hXdef]
    have h := pow_le_pow_left₀ (hs.le.trans hsn1) hsn2 m
    rw [mul_pow, ← hc] at h
    calc A * s * sn (-δ) s ^ m ≤ A * s * (c * s ^ m) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg hA0.le hs.le)
      _ = c * (A * s * s ^ m) := by ring
  -- `|n V − s S| ≤ (c − 1) X`
  have hab : |((m + 1 : ℕ) : ℝ) * volModel (m + 1) (-δ) s - s * modelArea (m + 1) (-δ) s| ≤
      (c - 1) * X := by
    rw [abs_le]; constructor <;> nlinarith
  -- `c − 1 ≤ 32 m exp(32 m) δ`
  have hcexp : c ≤ Real.exp (m * (32 * δ)) := by
    rw [hc, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.cosh_pos _).le ?_ m
    refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
    rw [Real.sq_sqrt (by positivity)]
    ring_nf
  have hu : 0 ≤ (m : ℝ) * (32 * δ) := by positivity
  have hexp1 : Real.exp (m * (32 * δ)) - 1 ≤ m * (32 * δ) * Real.exp (m * (32 * δ)) := by
    have h := Real.add_one_le_exp (-(m * (32 * δ)))
    have he : Real.exp (-(m * (32 * δ))) * Real.exp (m * (32 * δ)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (m * (32 * δ))).le]
  have hexp2 : Real.exp (m * (32 * δ)) ≤ Real.exp (32 * m) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hc' : c - 1 ≤ 32 * m * Real.exp (32 * m) * δ := by
    have : m * (32 * δ) * Real.exp (m * (32 * δ)) ≤ m * (32 * δ) * Real.exp (32 * m) :=
      mul_le_mul_of_nonneg_left hexp2 hu
    nlinarith
  have hs8' : X ≤ A * 8 ^ (m + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hs8 _) hA0.le
  calc _ ≤ (c - 1) * X := hab
    _ ≤ (32 * m * Real.exp (32 * m) * δ) * (A * 8 ^ (m + 1)) :=
        mul_le_mul hc' hs8' hX0 (mul_nonneg (by positivity) hδ.le)
    _ = _ := by ring

/-- Real-algebra core of (35): from the comparison inequalities at radii `s ≤ 8 ≤ 16`, the
pinching (#2) and the model bound, `|N |B_s| − s P(s)| ≤ (N K + C₁) δ`. -/
theorem thirtyfive_core {N s Bs Ps Ss Vs B8 P8 S8 V8 B16 V16 δ K C₁ : ℝ}
    (hN0 : 0 ≤ N) (hSs : 0 < Ss) (hS8 : 0 < S8) (hVs0 : 0 ≤ Vs) (hV8 : 0 < V8)
    (hV16 : 0 < V16) (hδ : 0 ≤ δ) (hD : 0 < V16 - V8) (hPs0 : 0 ≤ Ps) (hPsS : Ps ≤ Ss)
    (hcross : P8 * Ss ≤ Ps * S8) (hB : Ps * Vs ≤ Ss * Bs)
    (hstep : P8 * (V8 - Vs) ≤ S8 * (B8 - Bs)) (hout : S8 * (B16 - B8) ≤ P8 * (V16 - V8))
    (h2 : B8 / V8 - B16 / V16 < δ) (hK : V8 * V16 ≤ K * (V16 - V8))
    (hmodel : |N * Vs - s * Ss| ≤ C₁ * δ) :
    |N * Bs - s * Ps| ≤ (N * K + C₁) * δ := by
  set as := Ps / Ss with has
  set a8 := P8 / S8 with ha8
  have hPs : Ps = as * Ss := (div_mul_cancel₀ _ hSs.ne').symm
  have hP8 : P8 = a8 * S8 := (div_mul_cancel₀ _ hS8.ne').symm
  have has0 : 0 ≤ as := div_nonneg hPs0 hSs.le
  have has1 : as ≤ 1 := (div_le_one hSs).2 hPsS
  have ha8s : a8 ≤ as := by rw [ha8, has, div_le_div_iff₀ hS8 hSs]; linarith
  have hHs : as * Vs ≤ Bs := by
    rw [hPs] at hB
    exact le_of_mul_le_mul_left (by linarith) hSs
  have hstep' : a8 * (V8 - Vs) ≤ B8 - Bs := by
    rw [hP8] at hstep
    exact le_of_mul_le_mul_left (by linarith) hS8
  have hout' : B16 - B8 ≤ a8 * (V16 - V8) := by
    rw [hP8] at hout
    exact le_of_mul_le_mul_left (by linarith) hS8
  have hA : Bs - Vs * as ≤ B8 - V8 * a8 := by
    have := mul_le_mul_of_nonneg_left ha8s hVs0
    linarith
  have h2' : B8 * V16 - V8 * B16 < δ * (V8 * V16) := by
    rw [div_sub_div _ _ hV8.ne' hV16.ne', div_lt_iff₀ (mul_pos hV8 hV16)] at h2
    exact h2
  have hXC : (B8 - V8 * a8) * (V16 - V8) < δ * (V8 * V16) := by
    have := mul_le_mul_of_nonneg_left hout' hV8.le
    linarith
  have hE1 : 0 ≤ Bs - Vs * as := by linarith
  have hXK : B8 - V8 * a8 ≤ δ * K := by
    have h1 : δ * (V8 * V16) ≤ δ * (K * (V16 - V8)) := mul_le_mul_of_nonneg_left hK hδ
    have : (B8 - V8 * a8) * (V16 - V8) ≤ (δ * K) * (V16 - V8) := by linarith
    exact le_of_mul_le_mul_right this hD
  have hdecomp : N * Bs - s * Ps = N * (Bs - Vs * as) + as * (N * Vs - s * Ss) := by
    rw [hPs]; ring
  rw [hdecomp]
  calc |N * (Bs - Vs * as) + as * (N * Vs - s * Ss)|
      ≤ |N * (Bs - Vs * as)| + |as * (N * Vs - s * Ss)| := abs_add_le _ _
    _ = N * (Bs - Vs * as) + as * |N * Vs - s * Ss| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hN0, abs_of_nonneg hE1, abs_of_nonneg has0]
    _ ≤ N * (δ * K) + 1 * (C₁ * δ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) hN0)
          (mul_le_mul has1 hmodel (abs_nonneg _) zero_le_one)
    _ = (N * K + C₁) * δ := by ring

/-- **(35)** (p. 122, "Exercise!"): there is `C = C(n)`, `n = m + 1`, such that for every
`δ ∈ (0, 1]`, every complete connected Riemannian `n`-manifold with `Ric ≥ −(n − 1)δ` (#0) and
(#2) at `p`, and orthonormal coordinates `L` at `p`:
`|n |B_s(p)| − s P(s)| ≤ C δ` for all `0 < s ≤ 8` (`P` the polar perimeter). -/
theorem eq_thirtyfive (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ)) →
        ∀ (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))), IsOrthonormalCoord p L →
        ballVolume μ p 8 / volModel (m + 1) (-δ) 8 -
          ballVolume μ p 16 / volModel (m + 1) (-δ) 16 < δ →
        ∀ s : ℝ, 0 < s → s ≤ 8 →
          |((m + 1 : ℕ) : ℝ) * ballVolume μ p s - s * (polarPerimeter p L s).toReal| ≤ C * δ := by
  have hA0 : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.add_one_pos m)
  set A := sphereArea (m + 1) with hA
  set V0 := volModel (m + 1) 0 with hV0
  set c16 := Real.cosh 16 ^ m with hc16
  set D0 := V0 16 - V0 8 with hD0
  have hD0pos : 0 < D0 := by
    rw [hD0, hV0, volModel_zero_curv (Nat.add_one_pos m), volModel_zero_curv (Nat.add_one_pos m),
      ← sub_div]
    apply div_pos _ (by positivity)
    rw [← mul_sub]
    exact mul_pos hA0 (sub_pos.2 (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)))
  set K := (c16 * V0 16) ^ 2 / D0 with hK
  set C₁ := A * 8 ^ (m + 1) * (32 * m * Real.exp (32 * m)) with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (mul_nonneg hA0.le (by positivity)) (by positivity)
  have hK0 : 0 ≤ K := div_nonneg (sq_nonneg _) hD0pos.le
  refine ⟨((m + 1 : ℕ) : ℝ) * K + C₁, add_nonneg (mul_nonneg (Nat.cast_nonneg _) hK0) hC₁0, ?_⟩
  intro δ hδ hδ1 M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p L hL h2 s hs hs8
  have hκ : -δ ≤ 0 := by linarith
  have hR := ricciGE_mul_neg_of_pinching hRic
  have hn1 : 0 < m + 1 := Nat.add_one_pos m
  set V := volModel (m + 1) (-δ) with hV
  have hV8 : 0 < V 8 := volModel_pos hn1 hκ (by norm_num)
  have hV16 : 0 < V 16 := volModel_pos hn1 hκ (by norm_num)
  -- uniform constant: `V(8) V(16) ≤ K (V(16) − V(8))`
  have hV16le : V 16 ≤ c16 * V0 16 := by
    have h := volModel_le_mul_volModel_zero (n := m + 1) hκ (r := 16) (by norm_num)
      (L := 16 ^ 2) (by nlinarith)
    rwa [Real.sqrt_sq (by norm_num), Nat.add_sub_cancel] at h
  have hD : D0 ≤ V 16 - V 8 := by
    rw [hD0, hV0, hV, ← integral_modelArea, ← integral_modelArea]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_modelArea _ _).intervalIntegrable _ _)
      ((continuous_modelArea _ _).intervalIntegrable _ _) fun t ht ↦ ?_
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    simp only [modelArea, sn_zero_curv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 (self_le_sn hκ ht0) _) hA0.le
  have hV8le : V 8 ≤ V 16 := by
    have := volModel_sub_nonneg (m + 1) hκ (by norm_num : (0 : ℝ) ≤ 8)
      (by norm_num : (8 : ℝ) ≤ 16)
    linarith
  have hKb : V 8 * V 16 ≤ K * (V 16 - V 8) := by
    have hKD : K * D0 = (c16 * V0 16) ^ 2 := div_mul_cancel₀ _ hD0pos.ne'
    have h1 : K * D0 ≤ K * (V 16 - V 8) := mul_le_mul_of_nonneg_left hD hK0
    have h2 : V 16 ^ 2 ≤ (c16 * V0 16) ^ 2 := pow_le_pow_left₀ hV16.le hV16le 2
    have h3 : V 8 * V 16 ≤ V 16 * V 16 := mul_le_mul_of_nonneg_right hV8le hV16.le
    linarith
  have hDpos : 0 < V 16 - V 8 := hD0pos.trans_le hD
  exact thirtyfive_core (Nat.cast_nonneg _) (modelArea_pos hn1 hκ hs)
    (modelArea_pos hn1 hκ (by norm_num)) (volModel_pos hn1 hκ hs).le hV8 hV16 hδ.le hDpos
    ENNReal.toReal_nonneg (perimeter_le_modelArea_real hκ hR hL hs)
    (perimeter_mul_le_real hκ hR hL hs hs8)
    (by simpa [volModel_zero_radius, ballVolume_zero] using
      perimeter_mul_volModel_le hμ hκ hR hL hs le_rfl hs.le le_rfl)
    (perimeter_mul_volModel_le hμ hκ hR hL (r := 8) (by norm_num) hs.le hs8 le_rfl)
    (volModel_mul_le_perimeter hμ hκ hR hL (r := 8) (by norm_num) le_rfl
      (by norm_num : (8 : ℝ) ≤ 16))
    h2 hKb (abs_volModel_sub_modelArea_le m hδ hδ1 hs hs8)

end RicciGeometry
