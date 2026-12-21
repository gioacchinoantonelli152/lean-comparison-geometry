module

public import IntermediateCurvature.Splitting.Doubling
public import IntermediateCurvature.Analysis.LipCalculus
public import IntermediateCurvature.Analysis.Prop31Aux
public import IntermediateCurvature.Paper.Split

/-!
# Nets of balls and local Lipschitz bounds on a manifold

* `coverNum n R θ = ⌊bgDoublingConst n · ((2R + θ)/(θ/2))ⁿ⌋₊` (universe-free).
* **`exists_finset_cover_closedEBall`**: under `Ric ≥ -κ` with `κ (2R + θ)² ≤ 1`, the closed ball
  `B̄_R(x)` is covered by at most `coverNum n R θ` closed `θ`-balls centred in `B̄_R(x)`
  (a maximal `θ`-separated subset; the disjoint `θ/2`-balls are counted by Bishop–Gromov,
  `measure_eball_le_mul_pow`).
* `measure_eball_le_of_mem_closedEBall`: for `z ∈ B̄_R(q)`, `0 < δ ≤ 2R`,
  `κ (2R)² ≤ 1`: `μ(B_R(q)) ≤ bgDoublingConst n · (2R/δ)ⁿ · μ(B_δ(z))`.
* **`lipschitzOnWith_of_norm_rgrad_le_on_eball`**: a `C¹` function on `B_{2ρ}(x)`
  with `‖∇f‖ ≤ K` there is `K`-Lipschitz on `B_ρ(x)` (almost-minimising `C¹` paths between points
  of `B_ρ(x)` stay in `B_{2ρ}(x)`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Local Lipschitz bound -/

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [ConnectedSpace M]

set_option backward.isDefEq.respectTransparency false in
omit [IsRiemannianManifold 𝓘(ℝ, E) M] [ConnectedSpace M] in
/-- Along a `C¹` path in an open set where `f` is `C¹` and `‖∇f‖ ≤ K`, `f` changes by at most
`K` times the length. -/
theorem edist_le_mul_pathELength_of_mapsTo {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f U) {K : ℝ≥0}
    (hK : ∀ y ∈ U, ‖rgrad (E := E) f y‖ ≤ K) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) (hγU : MapsTo γ (Icc 0 1) U) :
    edist (f (γ 0)) (f (γ 1)) ≤ K * pathELength 𝓘(ℝ, E) γ 0 1 := by
  have hg : ContDiffOn ℝ 1 (f ∘ γ) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp hγ hγU)
  have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hg zero_le_one
  rw [Function.comp_apply, Function.comp_apply, ← edist_eq_enorm_sub, edist_comm] at h
  refine h.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    ← restrict_Ioo_eq_restrict_Icc]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t :=
    ((hγ t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
      one_ne_zero
  have hmem : γ t ∈ U := hγU (Ioo_subset_Icc_self ht)
  have hft : MDiffAt f (γ t) :=
    ((hf (γ t) hmem).contMDiffAt (hU.mem_nhds hmem)).mdifferentiableAt one_ne_zero
  rw [(hasDerivAt_comp_curve hγt hft).deriv]
  set v := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1
  have hb : |mvfderiv 𝓘(ℝ, E) f (γ t) v| ≤ K * ‖v‖ :=
    (abs_mvfderiv_le_norm_rgrad f (γ t) v).trans
      (mul_le_mul_of_nonneg_right (hK (γ t) hmem) (norm_nonneg _))
  rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hb

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A `C¹` path from `y` to `y'` (points of `B_ρ(x)`) of length `< 4ρ - d(x,y) - d(x,y')` stays
in `B_{2ρ}(x)`. -/
theorem mapsTo_eball_of_pathELength_lt {x y y' : M} {ρ : ℝ} {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) (h0 : γ 0 = y) (h1 : γ 1 = y')
    (hlen : pathELength 𝓘(ℝ, E) γ 0 1 <
      ENNReal.ofReal (4 * ρ - (edist x y).toReal - (edist x y').toReal))
    (hy : (edist x y).toReal < ρ) (hy' : (edist x y').toReal < ρ) :
    MapsTo γ (Icc 0 1) (eball x (ENNReal.ofReal (2 * ρ))) := by
  intro t ht
  set a := (edist x y).toReal
  set b := (edist x y').toReal
  have ha : edist x y = ENNReal.ofReal a := (ENNReal.ofReal_toReal
    (edist_ne_top_of_connectedSpace x y)).symm
  have hb : edist x y' = ENNReal.ofReal b := (ENNReal.ofReal_toReal
    (edist_ne_top_of_connectedSpace x y')).symm
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hL1 : edist y (γ t) ≤ pathELength 𝓘(ℝ, E) γ 0 t := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) y (γ t)]
    exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1
  have hL2 : edist (γ t) y' ≤ pathELength 𝓘(ℝ, E) γ t 1 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (γ t) y']
    exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc ht.1 le_rfl)) rfl h1 ht.2
  have hadd := pathELength_add (I := 𝓘(ℝ, E)) (γ := γ) ht.1 ht.2
  have e1 : edist x (γ t) ≤ ENNReal.ofReal a + pathELength 𝓘(ℝ, E) γ 0 t :=
    (edist_triangle x y (γ t)).trans (by rw [ha]; gcongr)
  have e2 : edist x (γ t) ≤ ENNReal.ofReal b + pathELength 𝓘(ℝ, E) γ t 1 :=
    (edist_triangle x y' (γ t)).trans (by rw [hb, edist_comm y']; gcongr)
  rw [mem_eball, edist_comm]
  by_contra hcon
  push Not at hcon
  have hsum : ENNReal.ofReal (2 * ρ) + ENNReal.ofReal (2 * ρ) <
      ENNReal.ofReal (2 * ρ) + ENNReal.ofReal (2 * ρ) := by
    calc ENNReal.ofReal (2 * ρ) + ENNReal.ofReal (2 * ρ)
        ≤ (ENNReal.ofReal a + pathELength 𝓘(ℝ, E) γ 0 t) +
            (ENNReal.ofReal b + pathELength 𝓘(ℝ, E) γ t 1) :=
          add_le_add (hcon.trans e1) (hcon.trans e2)
      _ = (ENNReal.ofReal a + ENNReal.ofReal b) + pathELength 𝓘(ℝ, E) γ 0 1 := by
          rw [← hadd]; ring
      _ < (ENNReal.ofReal a + ENNReal.ofReal b) +
            ENNReal.ofReal (4 * ρ - a - b) :=
          ENNReal.add_lt_add_left (by finiteness) hlen
      _ = ENNReal.ofReal (2 * ρ) + ENNReal.ofReal (2 * ρ) := by
          rw [← ENNReal.ofReal_add ha0 hb0, ← ENNReal.ofReal_add (by positivity) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
  exact lt_irrefl _ hsum

/-- **Local Lipschitz bound** (C.10.3(a)): `‖∇f‖ ≤ K` on `B_{2ρ}(x)`, `f ∈ C¹` there, implies
`f` is `K`-Lipschitz on `B_ρ(x)`. -/
theorem lipschitzOnWith_of_norm_rgrad_le_on_eball {f : M → ℝ} {x : M} {ρ : ℝ} {K : ℝ≥0}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f (eball x (ENNReal.ofReal (2 * ρ))))
    (hK : ∀ y ∈ eball x (ENNReal.ofReal (2 * ρ)), ‖rgrad (E := E) f y‖ ≤ K) :
    LipschitzOnWith K f (eball x (ENNReal.ofReal ρ)) := by
  intro y hy y' hy'
  have hlt : ∀ z ∈ eball x (ENNReal.ofReal ρ), (edist x z).toReal < ρ := by
    intro z hz
    rw [mem_eball, edist_comm] at hz
    exact (ENNReal.toReal_lt_of_lt_ofReal hz)
  have hya := hlt y hy
  have hyb := hlt y' hy'
  set s := 4 * ρ - (edist x y).toReal - (edist x y').toReal
  have hyy : edist y y' < ENNReal.ofReal s := by
    have h1 : (edist y y').toReal ≤ (edist x y).toReal + (edist x y').toReal := by
      have := edist_triangle y x y'
      rw [edist_comm y x] at this
      exact (ENNReal.toReal_le_toReal (edist_ne_top_of_connectedSpace _ _)
        (ENNReal.add_ne_top.2 ⟨edist_ne_top_of_connectedSpace _ _,
          edist_ne_top_of_connectedSpace _ _⟩)).2 this |>.trans (ENNReal.toReal_add_le)
    have hs : s = 4 * ρ - (edist x y).toReal - (edist x y').toReal := rfl
    have ha0 : 0 ≤ (edist x y).toReal := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ (edist x y').toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace y y')]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) y y'] at hyy ⊢
  have hlim : Tendsto (fun r : ℝ≥0∞ ↦ (K : ℝ≥0∞) * r) (𝓝[>] (riemannianEDist 𝓘(ℝ, E) y y'))
      (𝓝 (K * riemannianEDist 𝓘(ℝ, E) y y')) :=
    (ENNReal.Tendsto.const_mul tendsto_id (Or.inr ENNReal.coe_ne_top)).mono_left
      nhdsWithin_le_nhds
  have : (𝓝[>] (riemannianEDist 𝓘(ℝ, E) y y')).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, hyy⟩
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hyy)]
    with r hr hrs
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  have hmaps := mapsTo_eball_of_pathELength_lt hγ h0 h1 (hlen.trans hrs) hya hyb
  have := edist_le_mul_pathELength_of_mapsTo isOpen_eball hf hK hγ hmaps
  rw [h0, h1] at this
  exact this.trans (by gcongr)

end Lipschitz

/-! ### Coverings of balls -/

section Cover

/-- The covering number of the BG nets (universe-free). -/
def coverNum (n : ℕ) (R θ : ℝ) : ℕ := ⌊bgDoublingConst n * ((2 * R + θ) / (θ / 2)) ^ n⌋₊

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  [CompleteSpace M] {μ : Measure M}

omit [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] in
/-- `y ∈ B_r(x)` in real terms. -/
theorem mem_eball_ofReal_iff_dist {x y : M} {r : ℝ} :
    y ∈ eball x (ENNReal.ofReal r) ↔ dist (toMetricOf y) (toMetricOf x) < r := by
  rw [mem_eball_iff_toMetricOf, mem_ball]

omit [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] in
/-- `y ∈ B̄_r(x)` in real terms. -/
theorem mem_closedEBall_ofReal_iff_dist {x y : M} {r : ℝ} (hr : 0 ≤ r) :
    y ∈ closedEBall x (ENNReal.ofReal r) ↔ dist (toMetricOf y) (toMetricOf x) ≤ r := by
  rw [mem_closedEBall_iff_toMetricOf hr, mem_closedBall]

/-- `θ`-separated subsets of `B̄_R(x)` have at most `coverNum n R θ` points. -/
theorem card_le_coverNum (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ R θ : ℝ}
    (hR : 0 ≤ R) (hθ : 0 < θ) (hκ : 0 ≤ κ) (hκR : κ * (2 * R + θ) ^ 2 ≤ 1)
    (hRic : RicciGE n M (-κ)) (x : M) (s : Finset M)
    (hs : ∀ w ∈ s, w ∈ closedEBall x (ENNReal.ofReal R))
    (hsep : ∀ w ∈ s, ∀ w' ∈ s, w ≠ w' → θ < dist (toMetricOf w) (toMetricOf w')) :
    s.card ≤ coverNum n R θ := by
  set c := bgDoublingConst n * ((2 * R + θ) / (θ / 2)) ^ n with hc
  set B := eball x (ENNReal.ofReal (R + θ / 2)) with hB
  have hB0 : μ B ≠ 0 := (measure_eball_pos hμ x (by positivity)).ne'
  have hBt : μ B ≠ ⊤ := (measure_eball_lt_top hμ x _).ne
  have hball : ∀ w ∈ s, μ B ≤ ENNReal.ofReal c * μ (eball w (ENNReal.ofReal (θ / 2))) := by
    intro w hw
    have hwx := (mem_closedEBall_ofReal_iff_dist hR).1 (hs w hw)
    have hsub : B ⊆ eball w (ENNReal.ofReal (2 * R + θ)) := by
      intro y hy
      rw [mem_eball_ofReal_iff_dist] at hy ⊢
      linarith [dist_triangle (toMetricOf y) (toMetricOf x) (toMetricOf w),
        dist_comm (toMetricOf x) (toMetricOf w)]
    exact (measure_mono hsub).trans (measure_eball_le_mul_pow hn hμ hκ hRic w (by positivity)
      (by linarith) hκR)
  have hdisj : (s : Set M).PairwiseDisjoint fun w => eball w (ENNReal.ofReal (θ / 2)) := by
    intro w hw w' hw' hne
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    rw [mem_eball_ofReal_iff_dist] at hy hy'
    have := hsep w hw w' hw' hne
    linarith [dist_triangle (toMetricOf w) (toMetricOf y) (toMetricOf w'),
      dist_comm (toMetricOf y) (toMetricOf w)]
  have hunion : (⋃ w ∈ s, eball w (ENNReal.ofReal (θ / 2))) ⊆ B := by
    refine iUnion₂_subset fun w hw y hy => ?_
    have hwx := (mem_closedEBall_ofReal_iff_dist hR).1 (hs w hw)
    rw [mem_eball_ofReal_iff_dist] at hy ⊢
    linarith [dist_triangle (toMetricOf y) (toMetricOf w) (toMetricOf x)]
  have key : (s.card : ℝ≥0∞) * μ B ≤ ENNReal.ofReal c * μ B := by
    calc (s.card : ℝ≥0∞) * μ B = ∑ _w ∈ s, μ B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ s, ENNReal.ofReal c * μ (eball w (ENNReal.ofReal (θ / 2))) :=
          Finset.sum_le_sum hball
      _ = ENNReal.ofReal c * μ (⋃ w ∈ s, eball w (ENNReal.ofReal (θ / 2))) := by
          rw [measure_biUnion_finset hdisj fun w _ => isOpen_eball.measurableSet,
            Finset.mul_sum]
      _ ≤ ENNReal.ofReal c * μ B := by gcongr
  have hcard : (s.card : ℝ≥0∞) ≤ ENNReal.ofReal c := (ENNReal.mul_le_mul_iff_left hB0 hBt).1 key
  have hc0 : 0 ≤ c := by
    have := bgDoublingConst_pos n
    positivity
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hc0] at hcard
  exact Nat.le_floor hcard

/-- **BG nets.** Under `Ric ≥ -κ`, `κ (2R + θ)² ≤ 1`, the closed ball `B̄_R(x)` is covered by at
most `coverNum n R θ` closed `θ`-balls centred in `B̄_R(x)`. -/
theorem exists_finset_cover_closedEBall (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {κ R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) (hκ : 0 ≤ κ) (hκR : κ * (2 * R + θ) ^ 2 ≤ 1)
    (hRic : RicciGE n M (-κ)) (x : M) :
    ∃ s : Finset M, s.card ≤ coverNum n R θ ∧
      (∀ w ∈ s, w ∈ closedEBall x (ENNReal.ofReal R)) ∧
      closedEBall x (ENNReal.ofReal R) ⊆ ⋃ w ∈ s, closedEBall w (ENNReal.ofReal θ) := by
  classical
  let P : Finset M → Prop := fun s => (∀ w ∈ s, w ∈ closedEBall x (ENNReal.ofReal R)) ∧
    ∀ w ∈ s, ∀ w' ∈ s, w ≠ w' → θ < dist (toMetricOf w) (toMetricOf w')
  have hbound : ∀ s, P s → s.card ≤ coverNum n R θ := fun s hs =>
    card_le_coverNum hn hμ hR hθ hκ hκR hRic x s hs.1 hs.2
  let Q : ℕ → Prop := fun k => ∃ s, P s ∧ s.card = k
  have hQ0 : Q 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨s, hsP, hscard⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le _) hQ0
  refine ⟨s, hbound s hsP, hsP.1, fun y hy => ?_⟩
  by_contra hcon
  have hfar : ∀ w ∈ s, θ < dist (toMetricOf y) (toMetricOf w) := by
    intro w hw
    by_contra hle
    push Not at hle
    exact hcon (mem_iUnion₂.2 ⟨w, hw, (mem_closedEBall_ofReal_iff_dist hθ.le).2 hle⟩)
  have hys : y ∉ s := fun hys => by
    have := hfar y hys
    rw [dist_self] at this
    linarith
  have hP' : P (insert y s) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hy
      · exact hsP.1 w hw
    · rcases Finset.mem_insert.1 hw with h | hw <;> rcases Finset.mem_insert.1 hw' with h' | hw'
      · exact absurd (h.trans h'.symm) hne
      · rw [h]; exact hfar w' hw'
      · rw [h', dist_comm]; exact hfar w hw
      · exact hsP.2 w hw w' hw' hne
  have hle := Nat.le_findGreatest (P := Q) (hbound _ hP') ⟨_, hP', rfl⟩
  rw [Finset.card_insert_of_notMem hys, ← hscard] at hle
  omega

/-- **BG-2**: for `z ∈ B̄_R(q)`, `0 < δ ≤ 2R`, `κ (2R)² ≤ 1`:
`μ(B_R(q)) ≤ bgDoublingConst n · (2R/δ)ⁿ · μ(B_δ(z))`. -/
theorem measure_eball_le_of_mem_closedEBall (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {κ R δ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) (hδ : 0 < δ) (hδR : δ ≤ 2 * R)
    (hκR : κ * (2 * R) ^ 2 ≤ 1) {q z : M} (hz : z ∈ closedEBall q (ENNReal.ofReal R)) :
    μ (eball q (ENNReal.ofReal R)) ≤
      ENNReal.ofReal (bgDoublingConst n * (2 * R / δ) ^ n) * μ (eball z (ENNReal.ofReal δ)) := by
  have hR : 0 ≤ R := by linarith
  have hzq := (mem_closedEBall_ofReal_iff_dist hR).1 hz
  have hsub : eball q (ENNReal.ofReal R) ⊆ eball z (ENNReal.ofReal (2 * R)) := by
    intro y hy
    rw [mem_eball_ofReal_iff_dist] at hy ⊢
    linarith [dist_triangle (toMetricOf y) (toMetricOf q) (toMetricOf z),
      dist_comm (toMetricOf q) (toMetricOf z)]
  exact (measure_mono hsub).trans (measure_eball_le_mul_pow hn hμ hκ hRic z hδ hδR hκR)

end Cover

end IntermediateCurvature
