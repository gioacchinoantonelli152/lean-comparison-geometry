module

public import RicciGeometry.Cone.VolumeConeSmall
public import RicciGeometry.Cone.VolumeConeFixedLimit
public import RicciGeometry.Cone.VolumeConeFixedBalls

/-!
# Volume close to Euclidean ⇒ GH close to Euclidean at the radius `1/16`

Converse part of Theorem 16.18 (p. 100), an
intermediate statement with `c(n) = 1/16` in place of the printed `1/2`, pointed at the
centres, quantifiers `∀ n ∀ ε ∃ Λ > 0 ∃ δ > 0`, `Ric ≥ −Λ` = `RicciGE n M (-Λ)`.

Proof (contradiction): with `Λ_i, δ_i → 0`, the pointed components of `p_i` converge to `(X, x)`;
the volume ratios of `B_t(p_i)` (model `κ_i ∈ [−Λ_i, 0]`) tend to `1` for `t ≤ 1`, so Lemma 18.10
and (37) at the fixed scale `1/16` (`h1810_rescaled_curv`, `h37_rescaled_curv`) make the unit ball
of `(X, 16 d)` an exact cone ball (`exists_isometryEquiv_coneBall`). By dilation,
`d_pGH(B_{ρ/16}(x), B_{ρ/16}(0)) = (ρ/16) D` for `ρ ≤ 1`, `D = d_pGH(B_1(tip), B_1(0))`. The small-radius
theorem (`exists_pghEDist_lt_of_volume_small_le`) passed to the limit gives `D ≤ ε'` for every
`ε' > 0`, so `D = 0`, and `B_{1/16}(p_i) → B_{1/16}(x)` contradicts the choice of the sequence.

* `tendsto_ratio_of_volume` — `|B_t(p_i)|/V(n, κ_i, t) → 1`, `0 < t ≤ 1`;
* **`exists_pghEDist_lt_of_volume_sixteenth`** — the statement with the hypothesis `Vol(B_1(p)) ≥ ω_n − δ`;
* **`theorem_16_18_gh_sixteenth`** — the statement with the printed hypothesis `|Vol(B_1(p)) − ω_n| ≤ δ`
  (`V(n, 0, 1) = ω_n`), every `n` (for `n = 0` the balls are points);
* `exists_pghEDist_lt_of_volume_small_abs` — the small-radius theorem with the printed hypothesis.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature MetricCone

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **Volume ratios at fixed radii tend to `1`** (model `κ_i ∈ [−Λ_i, 0]`). -/
theorem tendsto_ratio_of_volume (hn : 1 ≤ n) {μ : ∀ i, Measure (M i)}
    (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i)) {Λ δ κ : ℕ → ℝ}
    (hΛ : Tendsto Λ atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (hκΛ : ∀ i, -Λ i ≤ κ i)
    (hκ0 : ∀ i, κ i ≤ 0) (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * κ i)) {p : ∀ i, M i}
    (hvol : ∀ i, unitBallVolume n - δ i ≤ ballVolume (μ i) (p i) 1) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    Tendsto (fun i ↦ ballVolume (μ i) (p i) t / volModel n (κ i) t) atTop (𝓝 1) := by
  have hn0 : 0 < n := hn
  have hω : 0 < (unitBallVolume n : ℝ) := unitBallVolume_pos (Nat.cast_nonneg n)
  have hV01 : volModel n 0 1 = unitBallVolume n := by
    rw [volModel_zero_curv hn0, sphereArea_eq_mul_unitBallVolume hn0, one_pow, mul_one]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    field_simp
  have hΛ0 : ∀ i, 0 ≤ Λ i := fun i ↦ by linarith [hκΛ i, hκ0 i]
  set L : ℕ → ℝ := fun i ↦ (unitBallVolume n - δ i) /
    (Real.cosh √(Λ i) ^ (n - 1) * unitBallVolume n) with hLdef
  have hL : Tendsto L atTop (𝓝 1) := by
    have h1 : Tendsto (fun i ↦ Real.cosh √(Λ i) ^ (n - 1)) atTop (𝓝 1) := by
      have := ((Real.continuous_cosh.comp Real.continuous_sqrt).tendsto 0).comp hΛ
      simpa [Real.cosh_zero] using this.pow (n - 1)
    have h3 := ((tendsto_const_nhds (x := (unitBallVolume n : ℝ))).sub hδ).div
      (h1.mul (tendsto_const_nhds (x := (unitBallVolume n : ℝ)))) (by simp [hω.ne'])
    rw [sub_zero, one_mul, div_self hω.ne'] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_
    (Eventually.of_forall fun i ↦ ?_)
  · filter_upwards [hδ.eventually (ge_mem_nhds hω)] with i hδi
    have hVκ1 : volModel n (κ i) 1 ≤ Real.cosh √(Λ i) ^ (n - 1) * volModel n 0 1 :=
      volModel_le_mul_volModel_zero (hκ0 i) zero_le_one (by linarith [hκΛ i])
    rw [hV01] at hVκ1
    have hVκ1p : 0 < volModel n (κ i) 1 := volModel_pos hn0 (hκ0 i) one_pos
    have hnum : 0 ≤ unitBallVolume n - δ i := by linarith
    calc L i ≤ (unitBallVolume n - δ i) / volModel n (κ i) 1 :=
          div_le_div_of_nonneg_left hnum hVκ1p hVκ1
      _ ≤ ballVolume (μ i) (p i) 1 / volModel n (κ i) 1 :=
          div_le_div_of_nonneg_right (hvol i) hVκ1p.le
      _ ≤ _ := ballVolume_div_volModel_antitone hn (hκ0 i) (hRic i) (hμ i) (p i) ht ht1
  · have hV := volModel_pos hn0 (hκ0 i) ht
    rw [div_le_one hV]
    exact ENNReal.toReal_le_of_le_ofReal hV.le
      (measure_eball_le_volModel_of_ricciGE hn (hRic i) (hμ i) (p i) ht (Or.inl (hκ0 i)))

end Sequence

/-- **Volume close to Euclidean ⇒ GH close to Euclidean at the radius `1/16`** (an
intermediate statement for the converse part of Theorem 16.18, p. 100, with `c(n) = 1/16`). For
`n ≥ 1` and `ε > 0` there are `Λ > 0` and `δ > 0` such that for every complete Riemannian
`n`-manifold `M` with Riemannian volume `μ`, `Ric ≥ −Λ` and every `p` with
`Vol(B_1(p)) ≥ ω_n − δ`, `d_pGH((B_{1/16}(p), p), (B_{1/16}(0), 0)) < ε`. -/
theorem exists_pghEDist_lt_of_volume_sixteenth (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
        (μ : Measure M), IsRiemannianVolume n M μ → RicciGE n M (-Λ) →
        ∀ p : M, unitBallVolume n - δ ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
          pghEDist (EBall p (1 / 16)) (EBall (0 : 𝔼 n) (1 / 16))
            (EBall.center p (by norm_num)) (EBall.center 0 (by norm_num)) < ENNReal.ofReal ε := by
  have h16 : (0 : ℝ) < 1 / 16 := by norm_num
  by_contra hcon
  push Not at hcon
  set a : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2) with ha
  have ha0 : ∀ j, 0 < a j := fun j ↦ by positivity
  have ha1 : ∀ j, a j ≤ 1 := fun j ↦ by
    rw [ha, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hat : Tendsto a atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ ↦ (j : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h2
  choose M i1 i2 i3 i4 i5 i6 i7 i8 i9 μ hμ hRic p hvol hfar using
    fun j : ℕ ↦ hcon (a j) (ha0 j) (a j) (ha0 j)
  have hRic1 : ∀ j, RicciGE n (M j) (((n : ℝ) - 1) * (-1)) := fun j ↦ by
    refine ricciGE_normalize hn fun x e v ↦ le_trans ?_ (hRic j x e v)
    exact mul_le_mul_of_nonneg_right (by linarith [ha1 j]) (sq_nonneg _)
  choose κ hκΛ hκ0 hRicκ using fun j ↦ exists_model_curv hn (ha0 j).le (hRic j)
  have hκt : Tendsto κ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j ↦ -a j) (h := fun _ ↦ 0) ?_
      tendsto_const_nhds hκΛ hκ0
    simpa using hat.neg
  obtain ⟨φ, hφ, X, _, _, x, hXg, hconv⟩ :=
    exists_subseq_pointedGHConverges_of_ricciGE_geodesic hn (-1) hRic1 p
  have hφt := hφ.tendsto_atTop
  have hn0 : 0 < n := hn
  -- volume ratios along the subsequence
  have hratio : ∀ t : ℝ, 0 < t → t ≤ 1 → Tendsto (fun j ↦ ballVolume (μ (φ j)) (p (φ j)) t /
      volModel n (κ (φ j)) t) atTop (𝓝 1) := fun t ht ht1 ↦
    (tendsto_ratio_of_volume hn hμ hat hat hκΛ hκ0 hRicκ (fun j ↦ hvol j) ht ht1).comp hφt
  -- the cone structure of the limit at the scale `1/16`
  have hν : 0 < sphereArea n / n / 2 := by
    have := sphereArea_pos hn0
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    positivity
  have hnc : ∀ᶠ j in atTop, sphereArea n / n / 2 ≤
      ballVolume (μ (φ j)) (pcVal (PointedComponent.base n (p (φ j)))) (1 / 16) /
        (1 / 16 : ℝ) ^ n := by
    filter_upwards [(hratio (1 / 16) h16 (by norm_num)).eventually
      (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))] with j hj
    have hV := volModel_pos hn0 (hκ0 (φ j)) h16
    have h0 : sphereArea n * (1 / 16 : ℝ) ^ n / n ≤ volModel n (κ (φ j)) (1 / 16) := by
      rw [← volModel_zero_curv hn0]
      exact volModel_zero_le hn0 (hκ0 (φ j)) h16.le
    rw [lt_div_iff₀ hV] at hj
    rw [le_div_iff₀ (by positivity)]
    show _ ≤ ballVolume (μ (φ j)) (p (φ j)) (1 / 16)
    calc sphereArea n / n / 2 * (1 / 16 : ℝ) ^ n = sphereArea n * (1 / 16 : ℝ) ^ n / n / 2 := by
          ring
      _ ≤ volModel n (κ (φ j)) (1 / 16) / 2 := by linarith
      _ ≤ _ := by linarith
  have hpinch : Tendsto (fun j ↦
      ballVolume (μ (φ j)) (pcVal (PointedComponent.base n (p (φ j)))) (8 * (1 / 16)) /
        volModel n (κ (φ j)) (8 * (1 / 16)) -
      ballVolume (μ (φ j)) (pcVal (PointedComponent.base n (p (φ j)))) (16 * (1 / 16)) /
        volModel n (κ (φ j)) (16 * (1 / 16))) atTop (𝓝 0) := by
    have h1 := hratio (8 * (1 / 16)) (by norm_num) (by norm_num)
    have h2 := hratio (16 * (1 / 16)) (by norm_num) (by norm_num)
    have := h1.sub h2
    rw [sub_self] at this
    exact this
  have hconvR := hconv.pointedGHCloseConverges.rescale h16
  have hCone : IsConeLimitData (toRescaled (1 / 16) x) :=
    isConeLimitData_of_pointedGHCloseConverges (isGeodesicSpace_rescaled hXg) hconvR
      (h1810_rescaled_curv (M := fun j ↦ M (φ j))
        (q := fun j ↦ PointedComponent.base n (p (φ j))) (s := fun _ ↦ 1 / 16)
        (κ := fun j ↦ κ (φ j)) hn hν (fun j ↦ hμ (φ j)) (fun j ↦ hκ0 (φ j)) (hκt.comp hφt)
        (fun j ↦ hRicκ (φ j)) (fun _ ↦ h16) (fun _ ↦ by norm_num) hnc hpinch)
      (h37_rescaled_curv (M := fun j ↦ M (φ j))
        (q := fun j ↦ PointedComponent.base n (p (φ j))) (s := fun _ ↦ 1 / 16)
        (κ := fun j ↦ κ (φ j)) hn hν (fun j ↦ hμ (φ j)) (fun j ↦ hκ0 (φ j)) (hκt.comp hφt)
        (fun j ↦ hRicκ (φ j)) (fun _ ↦ h16) (fun _ ↦ by norm_num) hnc hpinch)
  obtain ⟨Z, _, -, e, he⟩ := exists_isometryEquiv_coneBall hCone
  set D := pghEDist (EBall (tip : MetricCone Z) 1) (EBall (0 : 𝔼 n) 1)
    (EBall.center _ one_pos) (EBall.center _ one_pos) with hD
  -- the balls of the limit at radii `≤ 1/16` are dilations of one cone ball
  have hX : ∀ r : ℝ, ∀ hr : 0 < r, r ≤ 1 / 16 →
      pghEDist (EBall x r) (EBall (0 : 𝔼 n) r) (EBall.center x hr) (EBall.center 0 hr) =
        ENNReal.ofReal (1 / 16) * (ENNReal.ofReal (16 * r) * D) := by
    intro r hr hr16
    have hρ : 0 < 16 * r := by positivity
    have hρ1 : 16 * r ≤ 1 := by linarith
    rw [pghEDist_eball_toRescaled' x h16 hρ hr (by ring) n, ← pghEDist_eball_cone_scale Z hρ n]
    congr 1
    have hr' := pghEDist_congr (EBall.restrictIsometryEquiv e he hρ1)
      (IsometryEquiv.refl (EBall (0 : 𝔼 n) (16 * r))) (EBall.center _ hρ) (EBall.center _ hρ)
    have hc : EBall.restrictIsometryEquiv e he hρ1 (EBall.center _ hρ) = EBall.center _ hρ :=
      by have h := congrArg Subtype.val he; exact Subtype.ext h
    rw [hc] at hr'
    exact hr'.symm
  have hballs : ∀ r : ℝ, ∀ hr : 0 < r, Tendsto (fun j ↦ pghEDist
      (EBall (PointedComponent.base n (p (φ j))) r) (EBall x r) (EBall.center _ hr)
      (EBall.center _ hr)) atTop (𝓝 0) := fun r hr ↦
    tendsto_pghEDist_eball_of_pointedGHConverges hconv
      (fun j ↦ (isGeodesicSpace_pointedComponent (p (φ j))).hasApproxSegments)
      hXg.hasApproxSegments hr
  have hpc : ∀ j r (hr : 0 < r), pghEDist (EBall (PointedComponent.base n (p (φ j))) r)
      (EBall (0 : 𝔼 n) r) (EBall.center _ hr) (EBall.center _ hr) =
      pghEDist (EBall (p (φ j)) r) (EBall (0 : 𝔼 n) r) (EBall.center _ hr)
        (EBall.center _ hr) := fun j r hr ↦
    pghEDist_congr (eballIsometryEquiv (n := n) (p (φ j)) r) (IsometryEquiv.refl _)
      (EBall.center _ hr) (EBall.center _ hr)
  -- `D = 0`
  have hD0 : D = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε' hε' _ ↦ ?_) bot_le
    rw [zero_add]
    obtain ⟨r, hr, hr16, -, Λ', hΛ', δ', hδ', hsmall⟩ :=
      exists_pghEDist_lt_of_volume_small_le.{u} n hn (ε := ε') (NNReal.coe_pos.2 hε') h16
    have hev : ∀ᶠ j in atTop,
        pghEDist (EBall x r) (EBall (0 : 𝔼 n) r) (EBall.center x hr) (EBall.center 0 hr) ≤
          pghEDist (EBall (PointedComponent.base n (p (φ j))) r) (EBall x r)
            (EBall.center _ hr) (EBall.center _ hr) + ENNReal.ofReal (ε' * r) := by
      filter_upwards [(hat.comp hφt).eventually (ge_mem_nhds hΛ'),
        (hat.comp hφt).eventually (ge_mem_nhds hδ')] with j hj1 hj2
      have hj1' : a (φ j) ≤ Λ' := hj1
      have hj2' : a (φ j) ≤ δ' := hj2
      have hRicj : RicciGE n (M (φ j)) (-Λ') := fun y v w ↦
        le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (hRic (φ j) y v w)
      have hvolj : unitBallVolume n - δ' ≤ (μ (φ j) (eball (p (φ j)) (ENNReal.ofReal 1))).toReal :=
        by have := hvol (φ j); linarith
      have hlt := hsmall (M (φ j)) (μ (φ j)) (hμ (φ j)) hRicj (p (φ j)) hvolj
      calc _ ≤ pghEDist (EBall x r) (EBall (PointedComponent.base n (p (φ j))) r)
              (EBall.center _ hr) (EBall.center _ hr) +
            pghEDist (EBall (PointedComponent.base n (p (φ j))) r) (EBall (0 : 𝔼 n) r)
              (EBall.center _ hr) (EBall.center _ hr) := pghEDist_triangle _ _ _
        _ ≤ _ := by
          rw [pghEDist_comm (EBall.center (PointedComponent.base n (p (φ j))) hr)
            (EBall.center x hr), hpc j r hr]
          exact add_le_add le_rfl hlt.le
    have hlim := (hballs r hr).add (tendsto_const_nhds (x := ENNReal.ofReal (ε' * r)))
    rw [zero_add] at hlim
    have hle := ge_of_tendsto hlim hev
    rw [hX r hr hr16, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      show 1 / 16 * (16 * r) = r by ring, ENNReal.ofReal_mul (NNReal.coe_nonneg ε'),
      mul_comm (ENNReal.ofReal (ε' : ℝ))] at hle
    have hpos : ENNReal.ofReal r ≠ 0 := by simpa using hr
    have h' : (ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r * D) ≤
        (ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r * ENNReal.ofReal (ε' : ℝ)) := by gcongr
    simp only [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul,
      ENNReal.ofReal_coe_nnreal] at h'
    exact h'
  -- contradiction at the radius `1/16`
  have hball16 := hX (1 / 16) h16 le_rfl
  rw [hD0, mul_zero, mul_zero] at hball16
  obtain ⟨j, hj⟩ := ((hballs (1 / 16) h16).eventually (gt_mem_nhds
    (show (0 : ℝ≥0∞) < ENNReal.ofReal ε by simpa using hε))).exists
  have hf := hfar (φ j)
  have htri := pghEDist_triangle (EBall.center (PointedComponent.base n (p (φ j))) h16)
    (EBall.center x h16) (EBall.center (0 : 𝔼 n) h16)
  rw [hball16, add_zero, hpc j (1 / 16) h16] at htri
  exact absurd (hf.trans htri) (not_le.2 hj)

end RicciGeometry
