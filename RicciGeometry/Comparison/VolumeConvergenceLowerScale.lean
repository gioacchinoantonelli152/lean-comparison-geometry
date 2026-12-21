module

public import RicciGeometry.Comparison.VolumeConvergenceLowerPair
public import RicciGeometry.Cone.Lemma1810Data
public import RicciGeometry.Cone.AnnulusLipschitz
public import RicciGeometry.Splitting.Lemma172Flow

/-!
# Separation at one scale from small averages

Proof route, step 3 (good point; Wang–Zhu
(4.22)–(4.27)). On a complete connected Riemannian `n`-manifold (`n = m + 1`) with
`Ric ≥ −(n − 1)`, let `u : M → ℝⁿ` be smooth on an open `U` with `|∇u_i| ≤ L`. Let `x, y` with
`d(x, y) = r > 0` and `B_{3r}(x) ⊆ U`. If, at `x`,

* the Gram defect `F = ∑_{ij} |⟨∇u_i, ∇u_j⟩ − δ_ij|` has average `≤ ζ/2` on `B_{θr}(x)`, and
* `f = ∑_i |Hess u_i|` (extended by `0` off `U`) has average `≤ β` on `B_{5r/2}(x)`,

and the balls `B_{θr}(x)`, `B_{θr}(y)` carry a fixed fraction `1/Dc` of `B_{5r/2}(x)`, then for
`H > 4 C_seg(5r/4) β Dc²` the segment inequality gives a pair `b ∈ B_{θr}(y)`,
`a ∈ B_{θr}(x)` with `F(a) ≤ ζ` joined by a segment with `∫ f < H`; the separation estimate
`le_norm_sub_of_isUnitSegment` and the gradient bound then give

  `r ((1 − 2θ)(√(1 − nζ) − nH) − 2nLθ) ≤ ‖u(y) − u(x)‖`.

* `gramDefect`, `hessSumE` — the two integrands;
* `exists_mem_prod_lt_of_setLIntegral_lt` — selection from a small product integral;
* **`le_norm_sub_of_small_averages`** — the one-scale separation.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Defs

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The Gram defect `∑_{ij} |⟨∇u_i, ∇u_j⟩ − δ_ij|` of `u : M → ℝⁿ`. -/
def gramDefect (u : M → 𝔼 n) (y : M) : ℝ :=
  ∑ i, ∑ j, |⟪rgrad (E := 𝔼 n) (fun z ↦ u z i) y, rgrad (E := 𝔼 n) (fun z ↦ u z j) y⟫ -
    if i = j then 1 else 0|

theorem gramDefect_nonneg (u : M → 𝔼 n) (y : M) : 0 ≤ gramDefect u y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem abs_gram_le_gramDefect (u : M → 𝔼 n) (y : M) (i j : Fin n) :
    |⟪rgrad (E := 𝔼 n) (fun z ↦ u z i) y, rgrad (E := 𝔼 n) (fun z ↦ u z j) y⟫ -
      if i = j then 1 else 0| ≤ gramDefect u y := by
  unfold gramDefect
  refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j ↦ |⟪rgrad (E := 𝔼 n) (fun z ↦ u z i) y,
      rgrad (E := 𝔼 n) (fun z ↦ u z j) y⟫ - if i = j then 1 else 0|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The sum of the Hessian norms `∑_i |Hess u_i|`, as an extended real. -/
def hessSumE (u : M → 𝔼 n) (y : M) : ℝ≥0∞ := ∑ i, hessNormE (𝔼 n) (fun z ↦ u z i) y

theorem continuousOn_gramDefect {U : Set M} (hU : IsOpen U) {u : M → 𝔼 n}
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun y ↦ u y i) U) :
    ContinuousOn (gramDefect u) U := by
  unfold gramDefect
  refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
  exact ((continuousOn_inner_rgrad hU (hs i) (hs j)).sub continuousOn_const).abs

end Defs

/-- **Selection from a small product integral**: if `∫_{A × B} Φ < c μ(A) μ(B)`, some
`z ∈ A × B` has `Φ z < c` (no measurability of `Φ` is needed). -/
theorem exists_mem_prod_lt_of_setLIntegral_lt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) {Φ : X × X → ℝ≥0∞}
    {c : ℝ≥0∞} (h : ∫⁻ z in A ×ˢ B, Φ z ∂(μ.prod μ) < c * (μ A * μ B)) :
    ∃ z ∈ A ×ˢ B, Φ z < c := by
  by_contra hcon
  push Not at hcon
  have h1 : ∫⁻ _z in A ×ˢ B, c ∂(μ.prod μ) ≤ ∫⁻ z in A ×ˢ B, Φ z ∂(μ.prod μ) :=
    setLIntegral_mono' (hA.prod hB) hcon
  rw [setLIntegral_const, Measure.prod_prod] at h1
  exact absurd (h1.trans_lt h) (lt_irrefl _)

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

/-- **Separation at one scale from small averages.** See the module docstring. -/
theorem le_norm_sub_of_small_averages {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ)
    (hRic : RicciGE (m + 1) M (m * (-1))) {U : Set M} (hU : IsOpen U) {u : M → 𝔼 (m + 1)}
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ (fun y ↦ u y i) U) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y ∈ U, ∀ i, ‖rgrad (E := 𝔼 (m + 1)) (fun z ↦ u z i) y‖ ≤ L)
    {x y : M} {r θ ζ β H Dc : ℝ} (hr : 0 < r) (hxy : (edist x y).toReal = r)
    (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hU3 : eball x (ENNReal.ofReal (3 * r)) ⊆ U)
    (hζ : 0 < ζ) (hnζ : ((m + 1 : ℕ) : ℝ) * ζ < 1) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hDc : 0 < Dc)
    (hDx : μ (eball x (ENNReal.ofReal (5 / 2 * r))) ≤
      ENNReal.ofReal Dc * μ (eball x (ENNReal.ofReal (θ * r))))
    (hDy : μ (eball x (ENNReal.ofReal (5 / 2 * r))) ≤
      ENNReal.ofReal Dc * μ (eball y (ENNReal.ofReal (θ * r))))
    (hF : ∫⁻ z in eball x (ENNReal.ofReal (θ * r)), ENNReal.ofReal (gramDefect u z) ∂μ ≤
      ENNReal.ofReal (ζ / 2) * μ (eball x (ENNReal.ofReal (θ * r))))
    (hf : ∫⁻ z in eball x (ENNReal.ofReal (2 * (5 / 4 * r))), U.indicator (hessSumE u) z ∂μ ≤
      ENNReal.ofReal β * μ (eball x (ENNReal.ofReal (5 / 2 * r))))
    (hHbig : 4 * (segConst m (-1 * (5 / 4 * r) ^ 2) * (5 / 4 * r)) * β * Dc ^ 2 < H) :
    r * ((1 - 2 * θ) * (√(1 - ((m + 1 : ℕ) : ℝ) * ζ) - ((m + 1 : ℕ) : ℝ) * H) -
      2 * ((m + 1 : ℕ) : ℝ) * L * θ) ≤ ‖u y - u x‖ := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set X : ℝ := √(1 - N * ζ) - N * H with hX
  -- trivial case: the claimed lower bound is negative
  by_cases hX0 : X < 0
  · have : r * ((1 - 2 * θ) * X - 2 * N * L * θ) ≤ 0 := by
      have h1 : (1 - 2 * θ) * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hX0.le
      have h2 : 0 ≤ 2 * N * L * θ := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
    exact this.trans (norm_nonneg _)
  push Not at hX0
  -- the balls
  set B5 := eball x (ENNReal.ofReal (5 / 2 * r)) with hB5
  set Bx := eball x (ENNReal.ofReal (θ * r)) with hBx
  set By := eball y (ENNReal.ofReal (θ * r)) with hBy
  have hfinB : ∀ (z : M) (ρ : ℝ), μ (eball z (ENNReal.ofReal ρ)) ≠ ⊤ := fun z ρ ↦
    ((measure_mono eball_subset_closedEBall).trans_lt
      (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) z
        ENNReal.ofReal_ne_top).measure_lt_top).ne
  have hθr : 0 < θ * r := mul_pos hθ hr
  have hθr4 : θ * r ≤ 1 / 4 * r := by nlinarith
  have hB5pos : 0 < μ B5 := measure_eball_pos hμ x (by positivity)
  have hxyfin : edist x y ≠ ⊤ := edist_ne_top_of_connectedSpace x y
  -- the bad set of the Gram defect
  set bad := (U ∩ gramDefect u ⁻¹' Ioi ζ) ∩ Bx with hbad
  have hbadm : MeasurableSet bad :=
    ((continuousOn_gramDefect hU hs).isOpen_inter_preimage hU isOpen_Ioi).measurableSet.inter
      isOpen_eball.measurableSet
  have hbadle : ENNReal.ofReal ζ * μ bad ≤ ENNReal.ofReal (ζ / 2) * μ Bx := by
    refine le_trans ?_ hF
    have hind : ∀ z ∈ Bx, bad.indicator (fun _ ↦ ENNReal.ofReal ζ) z ≤
        ENNReal.ofReal (gramDefect u z) := by
      intro z _
      by_cases hz : z ∈ bad
      · rw [indicator_of_mem hz]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hz.1.2)
      · rw [indicator_of_notMem hz]; exact bot_le
    calc ENNReal.ofReal ζ * μ bad
        = ∫⁻ z in Bx, bad.indicator (fun _ ↦ ENNReal.ofReal ζ) z ∂μ := by
          rw [lintegral_indicator_const hbadm, Measure.restrict_apply hbadm,
            inter_eq_left.2 inter_subset_right]
      _ ≤ _ := setLIntegral_mono' isOpen_eball.measurableSet hind
  set A := By with hA
  set B := Bx \ bad with hB
  have hAm : MeasurableSet A := isOpen_eball.measurableSet
  have hBm : MeasurableSet B := isOpen_eball.measurableSet.diff hbadm
  -- real measures
  set a := (μ A).toReal with ha
  set b := (μ B).toReal with hb
  set c5 := (μ B5).toReal with hc5
  set cx := (μ Bx).toReal with hcx
  have hc5pos : 0 < c5 := ENNReal.toReal_pos hB5pos.ne' (hfinB x _)
  have hBfin : μ B ≠ ⊤ := ne_top_of_le_ne_top (hfinB x (θ * r)) (measure_mono sdiff_subset)
  have hbadfin : μ bad ≠ ⊤ := ne_top_of_le_ne_top (hfinB x (θ * r)) (measure_mono inter_subset_right)
  have hb_eq : μ B = μ Bx - μ bad := measure_sdiff inter_subset_right hbadm.nullMeasurableSet hbadfin
  have hbad_real : (μ bad).toReal ≤ cx / 2 := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinB x _)) hbadle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hζ.le,
      ENNReal.toReal_ofReal (by positivity)] at h
    have : ζ * (μ bad).toReal ≤ ζ * (cx / 2) := by linarith
    exact le_of_mul_le_mul_left this hζ
  have hb_ge : cx / 2 ≤ b := by
    rw [hb, hb_eq, ENNReal.toReal_sub_of_le (measure_mono inter_subset_right) (hfinB x _)]
    linarith
  have hcx_ge : c5 ≤ Dc * cx := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinB x _)) hDx
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hDc.le] at h
  have ha_ge : c5 ≤ Dc * a := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinB y _)) hDy
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hDc.le] at h
  -- inclusions
  have hA5 : A ⊆ eball x (ENNReal.ofReal (5 / 4 * r)) := by
    intro z hz
    have h1 := toReal_edist_lt_of_mem_eball hz
    have t := toReal_edist_triangle x y z
    rw [mem_eball, edist_comm, ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace x z)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hB5' : B ⊆ eball x (ENNReal.ofReal (5 / 4 * r)) := fun z hz ↦
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hz.1
  have hAle : μ A ≤ μ B5 := by
    refine measure_mono fun z hz ↦ ?_
    exact eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) (hA5 hz)
  have hBle : μ B ≤ μ B5 :=
    measure_mono fun z hz ↦ eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hz.1
  have ha_le : a ≤ c5 := ENNReal.toReal_mono (hfinB x _) hAle
  have hb_le : b ≤ c5 := ENNReal.toReal_mono (hfinB x _) hBle
  -- the segment inequality
  set f : M → ℝ≥0∞ := U.indicator (hessSumE u) with hfdef
  have hflsc : LowerSemicontinuous f := by
    refine lowerSemicontinuous_indicator_of_continuousOn hU ?_
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have h1 := continuousOn_hsNormSq_rhess_of_contMDiffOn hU (hs i)
    exact ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn h1)
  set C := segConst m (-1 * (5 / 4 * r) ^ 2) with hC
  have hCpos : 0 < C := segConst_pos _ _
  have hseg := segment_inequality_all hμ (by norm_num : (-1 : ℝ) ≤ 0) hRic hflsc x
    (by positivity : 0 < 5 / 4 * r) hAm hBm hA5 hB5'
  rw [← hC] at hseg
  have hbound : ∫⁻ z in A ×ˢ B, segmentIntegral f z.1 z.2 ∂(μ.prod μ) <
      ENNReal.ofReal H * (μ A * μ B) := by
    refine hseg.trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hf bot_le).trans_lt ?_
    rw [← ENNReal.ofReal_toReal (hfinB x (5 / 2 * r)), ← ENNReal.ofReal_toReal hBfin,
      ← ENNReal.ofReal_toReal (hfinB y (θ * r))]
    rw [← hc5, ← hb]
    change _ < ENNReal.ofReal H * (ENNReal.ofReal a * ENNReal.ofReal b)
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
    have hCr : 0 ≤ C * (5 / 4 * r) := by positivity
    rw [← ENNReal.ofReal_add ha0 hb0, ← ENNReal.ofReal_mul hCr, ← ENNReal.ofReal_mul hβ,
      ← ENNReal.ofReal_mul (mul_nonneg hCr (add_nonneg ha0 hb0)), ← ENNReal.ofReal_mul ha0,
      ← ENNReal.ofReal_mul hH]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_
    -- the real inequality
    have hab : a + b ≤ 2 * c5 := by linarith
    have hpos : 0 < C * (5 / 4 * r) := by positivity
    have hcx2 : c5 ≤ 2 * Dc * b := by nlinarith
    have hprod : c5 ^ 2 ≤ 2 * Dc ^ 2 * (a * b) := by
      have := mul_le_mul ha_ge hcx2 hc5pos.le (by positivity)
      nlinarith
    calc C * (5 / 4 * r) * (a + b) * (β * c5)
        ≤ C * (5 / 4 * r) * (2 * c5) * (β * c5) := by
          have : 0 ≤ β * c5 := by positivity
          gcongr
      _ = 4 * (C * (5 / 4 * r)) * β * Dc ^ 2 * (c5 ^ 2 / (2 * Dc ^ 2)) := by
          field_simp
          ring
      _ < H * (c5 ^ 2 / (2 * Dc ^ 2)) := by
          have : 0 < c5 ^ 2 / (2 * Dc ^ 2) := by positivity
          gcongr
      _ ≤ H * (a * b) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          linarith
  obtain ⟨⟨bp, ap⟩, ⟨hbA, haB⟩, hlt⟩ := exists_mem_prod_lt_of_setLIntegral_lt μ hAm hBm hbound
  simp only at hbA haB hlt
  rw [segmentIntegral, iInf_lt_iff] at hlt
  obtain ⟨γ, hγ'⟩ := hlt
  rw [iInf_lt_iff] at hγ'
  obtain ⟨hγ, hint⟩ := hγ'
  -- distances
  have hxa : (edist x ap).toReal < θ * r := toReal_edist_lt_of_mem_eball haB.1
  have hyb : (edist y bp).toReal < θ * r := toReal_edist_lt_of_mem_eball hbA
  set D := (edist bp ap).toReal with hDdef
  have hD_le : D ≤ (1 + 2 * θ) * r := by
    have t1 := toReal_edist_triangle bp y ap
    have t2 := toReal_edist_triangle y x ap
    rw [edist_comm bp y, ← hDdef] at t1
    rw [edist_comm y x, hxy] at t2
    linarith
  have hD_ge : (1 - 2 * θ) * r ≤ D := by
    have t1 := toReal_edist_triangle x ap y
    have t2 := toReal_edist_triangle ap bp y
    rw [edist_comm ap bp, edist_comm bp y, ← hDdef] at t2
    rw [hxy] at t1
    linarith
  have hD : 0 < D := by linarith
  -- the segment stays in `U`
  have hγU : ∀ t ∈ Icc 0 D, γ t ∈ U := by
    intro t ht
    apply hU3
    have hbt : (edist bp (γ t)).toReal = t := by
      have h := hγ.2.2 0 ⟨le_rfl, ENNReal.toReal_nonneg⟩ t ht
      rw [hγ.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
      rw [h, ENNReal.toReal_ofReal ht.1]
    have t1 := toReal_edist_triangle x bp (γ t)
    have t2 := toReal_edist_triangle x y bp
    rw [mem_eball, edist_comm, ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace x _)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hD2 : D ≤ (1 + 2 * θ) * r := hD_le
    have h2θ : (1 + 2 * θ) * r ≤ 3 / 2 * r := by nlinarith
    rw [hbt] at t1
    rw [hxy] at t2
    linarith [ht.2]
  -- the gram defect at `a`
  have haU : ap ∈ U := hU3 (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) haB.1)
  have hgram : ∀ i j, |⟪rgrad (E := 𝔼 (m + 1)) (fun z ↦ u z i) ap,
      rgrad (E := 𝔼 (m + 1)) (fun z ↦ u z j) ap⟫ - if i = j then 1 else 0| ≤ ζ := by
    intro i j
    refine (abs_gram_le_gramDefect u ap i j).trans ?_
    by_contra hcon
    exact haB.2 ⟨⟨haU, lt_of_not_ge hcon⟩, haB.1⟩
  -- the Hessian integrals
  have hint_i : ∀ i, ∫⁻ t in Ioo 0 D, hessNormE (𝔼 (m + 1)) (fun z ↦ u z i) (γ t) ≤
      ENNReal.ofReal H := by
    intro i
    refine le_trans ?_ hint.le
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    rw [hfdef, indicator_of_mem (hγU t (Ioo_subset_Icc_self ht))]
    exact Finset.single_le_sum (f := fun i ↦ hessNormE (𝔼 (m + 1)) (fun z ↦ u z i) (γ t))
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  have hsep := le_norm_sub_of_isUnitSegment hU hs hγ hγU hD hζ.le hnζ hH hgram hint_i
  -- the gradient bound near `x` and `y`
  have hlip : ∀ (c z : M), eball c (ENNReal.ofReal (θ * r)) ⊆ U →
      z ∈ eball c (ENNReal.ofReal (θ * r)) → ‖u z - u c‖ ≤ N * L * (θ * r) := by
    intro c z hcU hz
    refine (norm_le_sum_abs_coord _).trans ?_
    have hdz := toReal_edist_lt_of_mem_eball hz
    calc ∑ i, |(u z - u c) i| ≤ ∑ _i : Fin (m + 1), L * (θ * r) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h := abs_sub_le_of_norm_rgrad_le_of_eball hU ((hs i).of_le (by simp)) hL0
            (fun y hy ↦ hL y hy i) hcU hz
          simp only [PiLp.sub_apply]
          exact h.trans (mul_le_mul_of_nonneg_left hdz.le hL0)
      _ = N * L * (θ * r) := by simp [hN]; ring
  have hxU : eball x (ENNReal.ofReal (θ * r)) ⊆ U := fun z hz ↦
    hU3 (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hz)
  have hyU : eball y (ENNReal.ofReal (θ * r)) ⊆ U := by
    intro z hz
    apply hU3
    have h1 := toReal_edist_lt_of_mem_eball hz
    have t := toReal_edist_triangle x y z
    rw [mem_eball, edist_comm, ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace x z)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have ha' := hlip x ap hxU haB.1
  have hb' := hlip y bp hyU hbA
  -- assemble
  have htri : ‖u ap - u bp‖ ≤ ‖u y - u x‖ + ‖u ap - u x‖ + ‖u bp - u y‖ := by
    have e : u ap - u bp = (u ap - u x) - (u y - u x) - (u bp - u y) := by abel
    rw [e]
    have h1 := norm_sub_le ((u ap - u x) - (u y - u x)) (u bp - u y)
    have h2 := norm_sub_le (u ap - u x) (u y - u x)
    linarith
  have hXD : (1 - 2 * θ) * r * X ≤ D * X := mul_le_mul_of_nonneg_right hD_ge hX0
  have hsep' : D * X ≤ ‖u ap - u bp‖ := hsep
  change r * ((1 - 2 * θ) * X - 2 * N * L * θ) ≤ ‖u y - u x‖
  have e1 : r * ((1 - 2 * θ) * X - 2 * N * L * θ) = (1 - 2 * θ) * r * X - 2 * (N * L * (θ * r)) := by
    ring
  rw [e1]
  linarith

end RicciGeometry
