module

public import RicciGeometry.Comparison.NCRicciLimit
public import RicciGeometry.Comparison.StratificationDefs
public import RicciGeometry.Comparison.BishopGromovDimOne
public import RicciGeometry.Comparison.RigidityDimOneCut
public import RicciGeometry.Comparison.Corollary1619Scale
public import RicciGeometry.Comparison.SingularSetLowDim
public import RicciGeometry.GromovHausdorff.BallFlatLimit
public import RicciGeometry.Splitting.AlmostSplittingConnected
public import RicciGeometry.Analysis.MeanValue
public import RicciGeometry.Comparison.QuantStratumBlowup

/-!
# Stratification: the low dimensions `n ≤ 1`

Low dimensions. Direct argument, no product trick.

* `n = 0`: the limit is a point;
* `n = 1`: in a complete connected Riemannian `1`-manifold the volume of `B_r(w)` is
  `2 · min(c, r)` (`c` the common cut time, `measure_eball_eq_dim_one`), so a volume lower bound
  `Vol(B_R(w)) ≥ v` gives `Vol(B_r(w)) = 2 r` for `2 r ≤ v` (`measure_eball_eq_of_le_dim_one`).
  Corollary 16.19 at scale `16 r` (`exists_pghEDist_lt_of_volume_scaled`) makes `B_r(w)`
  `ε r`-close to `B_r(0) ⊂ ℝ`; this passes to the noncollapsed limit by limit-closedness of ball
  flatness (`pghEDist_eball_lt_of_weak_flat`). Hence `S^0_η = ∅`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `ω_1 = 2`. -/
theorem unitBallVolume_one_eq : unitBallVolume ((1 : ℕ) : ℝ) = 2 := by
  have h : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  unfold unitBallVolume
  rw [Nat.cast_one, h, ← Real.sqrt_eq_rpow]
  field_simp

section One

variable {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 1) M] [IsManifold 𝓘(ℝ, 𝔼 1) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 1) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Dimension one: the volume of a ball with a volume lower bound.** If
`Vol(B_R(w)) ≥ v` then `Vol(B_r(w)) = 2 r` for `0 ≤ r`, `2 r ≤ v`. -/
theorem measure_eball_eq_of_le_dim_one {μ : Measure M} (hμ : IsRiemannianVolume 1 M μ) (w : M)
    {R v : ℝ} (hR : 0 ≤ R) (hv : v ≤ (μ (Metric.eball w (ENNReal.ofReal R))).toReal) {r : ℝ}
    (hr : 0 ≤ r) (hrv : 2 * r ≤ v) :
    μ (Metric.eball w (ENNReal.ofReal r)) = ENNReal.ofReal (2 * r) := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := 1) w
  obtain ⟨θ₀, hθ₀⟩ := (NormedSpace.sphere_nonempty (E := 𝔼 1) (x := 0) (r := 1)).2 zero_le_one
  have hdim : Module.finrank ℝ (𝔼 (0 + 1)) = 1 := by simp
  have hconst : ∀ (θ : sphere (0 : 𝔼 1) 1) (t : ℝ),
      truncCutTime w (L θ) t = truncCutTime w (L θ₀) t := fun θ t ↦ by
    unfold truncCutTime
    rw [cutTime_eq_of_norm_eq_one_dimOne (m := 0) hdim w L (θ := θ₀) (θ' := θ)
      (by simpa using hθ₀) (by simp)]
  have hnn : ∀ t : ℝ, 0 ≤ truncCutTime w (L θ₀) t := fun t ↦ ENNReal.toReal_nonneg
  have key : ∀ t : ℝ, μ (Metric.eball w (ENNReal.ofReal t)) =
      ENNReal.ofReal (2 * truncCutTime w (L θ₀) t) := fun t ↦ by
    rw [measure_eball_eq_dim_one hμ hL]
    simp only [hconst _ t]
    rw [lintegral_const, toSphere_univ_eq, sphereArea_one,
      ← ENNReal.ofReal_mul (hnn t), mul_comm]
  have hRk := key R
  rw [hRk, ENNReal.toReal_ofReal (by have := hnn R; linarith)] at hv
  have hTR : truncCutTime w (L θ₀) R ≤ R := truncCutTime_le_dim_one w _ hR
  have hrR : r ≤ R := by linarith
  rw [key r, truncCutTime_eq_min_dim_one w (L θ₀) hr hrR, min_eq_right (by linarith)]

/-- **Flatness of balls in dimension one with a volume lower bound.** -/
theorem pghEDist_eball_lt_dim_one {μ : Measure M} (hμ : IsRiemannianVolume 1 M μ) {ε : ℝ}
    (hε : 0 < ε) (w : M) {R v : ℝ} (hR : 0 ≤ R)
    (hv : v ≤ (μ (Metric.eball w (ENNReal.ofReal R))).toReal) {s : ℝ} (hs : 0 < s)
    (hs16 : s ≤ 1 / 16) (hsv : 32 * s ≤ v) :
    pghEDist (EBall w s) (EBall (0 : 𝔼 1) s) (EBall.center w hs) (EBall.center 0 hs) <
      ENNReal.ofReal (ε * s) := by
  obtain ⟨Λ, hΛ, η, hη, H⟩ := exists_pghEDist_lt_of_volume_scaled.{u} 1 hε
  refine H M μ hμ 0 le_rfl hΛ.le (by simpa using ricciGE_zero_of_dim_one) w s hs hs16 ?_
  have h1 := measure_eball_eq_of_le_dim_one hμ w hR hv (r := 16 * s) (by positivity)
    (by linarith)
  have h2 : ballVolume μ w (16 * s) = 2 * (16 * s) := by
    unfold ballVolume
    rw [h1, ENNReal.toReal_ofReal (by positivity)]
  rw [h2, unitBallVolume_one_eq]
  have : (16 * s)⁻¹ ^ 1 * (2 * (16 * s)) - 2 = 0 := by field_simp; ring
  rw [this, abs_zero]
  exact hη.le

end One

section Component

variable {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 1) M] [IsManifold 𝓘(ℝ, 𝔼 1) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 1) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Flatness of balls of the pointed component `PointedComponent 1 p` of a complete Riemannian
`1`-manifold with `Vol(B_1(p)) ≥ v`, for `32 s ≤ v`, `s ≤ 1/16`. -/
theorem pghEDist_eball_lt_pointedComponent_dim_one {μ : Measure M}
    (hμ : IsRiemannianVolume 1 M μ) (p : M) {v c₀ ε : ℝ} (hε : 0 < ε)
    (hv : v ≤ (μ (Metric.eball p (ENNReal.ofReal 1))).toReal) (hc₀ : 0 ≤ c₀)
    (z : PointedComponent 1 p) {s : ℝ} (hs : 0 < s) (hs16 : s ≤ 1 / 16) (hsv : 32 * s ≤ v)
    (hz : dist (PointedComponent.base 1 p) z < c₀) :
    pghEDist (EBall z s) (EBall (0 : 𝔼 1) s) (EBall.center z hs) (EBall.center 0 hs) <
      ENNReal.ofReal (ε * s) := by
  set C := componentOpens (𝔼 1) p with hC
  set w : C := ofMetricOf z with hw
  have hμC : IsRiemannianVolume 1 C (μ.comap Subtype.val) := isRiemannianVolume_comap C hμ
  set b : C := ⟨p, mem_componentOpens _ p⟩ with hb
  have hzw : toMetricOf w = z := rfl
  have hbz : dist (PointedComponent.base 1 p) z = (edist b w).toReal := by
    show dist (toMetricOf b) (toMetricOf w) = _
    rw [dist_toMetricOf]
  have hfin : edist b w ≠ ⊤ := edist_ne_top_of_connectedSpace b w
  have hsub : Metric.eball b (ENNReal.ofReal 1) ⊆ Metric.eball w (ENNReal.ofReal (1 + c₀)) := by
    intro u hu
    rw [Metric.mem_eball'] at hu ⊢
    calc edist w u ≤ edist w b + edist b u := edist_triangle _ _ _
      _ < ENNReal.ofReal c₀ + ENNReal.ofReal 1 := by
          refine ENNReal.add_lt_add ?_ hu
          rw [edist_comm, ← ENNReal.ofReal_toReal hfin]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hz)).2 (hbz ▸ hz)
      _ = ENNReal.ofReal (1 + c₀) := by
          rw [← ENNReal.ofReal_add hc₀ zero_le_one, add_comm]
  have hfinR : μ.comap Subtype.val (Metric.eball w (ENNReal.ofReal (1 + c₀))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (measure_eball_le_volModel_dim_one' 0 hμC w (by linarith))
  have hv' : v ≤ ((μ.comap Subtype.val) (Metric.eball w (ENNReal.ofReal (1 + c₀)))).toReal := by
    refine hv.trans ?_
    rw [← comap_eball_component (𝔼 1) (𝓘(ℝ, 𝔼 1)) μ p (ENNReal.ofReal 1)] 
    exact ENNReal.toReal_mono hfinR (measure_mono hsub)
  have key := pghEDist_eball_lt_dim_one hμC hε w (R := 1 + c₀) (by linarith) hv' hs hs16 hsv
  have e := pghEDist_congr (EBall.isometryEquiv (metricOfIsometryEquiv C) (a := z) (b := w) rfl s)
    (IsometryEquiv.refl (EBall (0 : 𝔼 1) s)) (EBall.center z hs) (EBall.center 0 hs)
  rw [← e, EBall.isometryEquiv_center (metricOfIsometryEquiv C) (a := z) (b := w) rfl hs]
  exact key

end Component

section Flat

variable {A : ℕ → Type u} [∀ i, MetricSpace (A i)] {B : Type v} [MetricSpace B] {Q : Type w}
  [MetricSpace Q]

/-- Limit-closedness of ball flatness restricted to scales `s ≤ s₀`
(`pghEDist_eball_lt_of_weak_flat` with the extra scale bound). -/
theorem pghEDist_eball_lt_of_weak_flat_le {a : ∀ i, A i} {b : B} (h : PointedGHCloseConverges a b)
    (hA : ∀ i, HasApproxSegments (A i)) (hB : HasApproxSegments B) {e : Q} {c₀ s₀ ε : ℝ}
    (hε : 0 < ε)
    (hflat : ∀ᶠ i in atTop, ∀ z : A i, ∀ (s : ℝ) (hs : 0 < s), dist (a i) z + s < c₀ → s ≤ s₀ →
      pghEDist (EBall z s) (EBall e s) (EBall.center z hs) (EBall.center e hs) <
        ENNReal.ofReal (ε * s))
    (x : B) {s : ℝ} (hs : 0 < s) (hxs : dist b x + s < c₀) (hss : s ≤ s₀) :
    pghEDist (EBall x s) (EBall e s) (EBall.center x hs) (EBall.center e hs) <
      ENNReal.ofReal (2 * ε * s) := by
  obtain ⟨T, ε', f, hT, hε', hf⟩ := h
  set θ : ℝ := c₀ - dist b x - s with hθ
  have hθ0 : 0 < θ := by linarith
  have hεs : 0 < ε * s := mul_pos hε hs
  set τ : ℝ := min 1 (min (ε * s / 100) (min (s / 20) (θ / 10))) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (lt_min (by positivity) (lt_min (by linarith) (by linarith)))
  have hτ0' : τ ≤ 1 := min_le_left _ _
  have hτ1 : τ ≤ ε * s / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ s / 20 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ3 : τ ≤ θ / 10 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ∀ᶠ i in atTop, ε' i < τ / 7 := hε'.eventually (gt_mem_nhds (by linarith))
  have hT1 : ∀ᶠ i in atTop, max c₀ (dist b x + 1) ≤ T i :=
    hT.eventually (eventually_ge_atTop _)
  obtain ⟨i, hfi, hεi, hTi, hflati⟩ := (hf.and (hε1.and (hT1.and hflat))).exists
  obtain ⟨hb0, hdist, hdense⟩ := hfi
  have hε0 : 0 ≤ ε' i := dist_nonneg.trans hb0
  have hc0 : c₀ ≤ T i := (le_max_left _ _).trans hTi
  have hb1 : dist b x + 1 ≤ T i := (le_max_right _ _).trans hTi
  have haT : a i ∈ closedBall (a i) (T i) := mem_closedBall_self (by linarith [dist_nonneg (x := b) (y := x)])
  -- a preimage `z` of `x`
  have hxb : x ∈ closedBall b (T i - ε' i) := by
    rw [mem_closedBall, dist_comm]
    linarith [show ε' i < 1 by linarith]
  obtain ⟨z, hzT, hzx⟩ := hdense x hxb
  have haz : dist (a i) z ≤ dist b x + 3 * ε' i := by
    have h1 := hdist.dist_map_le haT hzT
    have h2 := dist_triangle4 (f i (a i)) b x (f i z)
    rw [dist_comm x (f i z)] at h2
    have h3 := hdist.dist_le haT hzT
    linarith
  have hzc : dist (a i) z + s < c₀ := by linarith
  have hflz := hflati z s hs hzc hss
  have hgh := ghClose_of_weak_recentred (hA i) (z := z) (w := x) (η := τ) hε0 hτ0 hs.le hb0
    hdist hdense (by linarith) hzx
  have hs1 : 7 * ε' i + τ ≤ s := by linarith
  have hclose := pghEDist_eball_le_of_ghClose (hA i) hB hs (by linarith) hs1 hgh
  have hclose' : pghEDist (EBall x s) (EBall z s) (EBall.center x hs) (EBall.center z hs) ≤
      ENNReal.ofReal (10 * (7 * ε' i + τ)) := by
    rw [pghEDist_comm]; exact hclose
  refine lt_of_le_of_lt (pghEDist_triangle (EBall.center x hs) (EBall.center z hs)
    (EBall.center e hs)) ?_
  refine lt_of_lt_of_le (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hclose') hclose' hflz) ?_
  rw [← ENNReal.ofReal_add (by linarith) hεs.le]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

end Flat

section Main

/-- `ℓ²`-product with a point: `𝔼 1 × PUnit ≃ᵢ 𝔼 1`. -/
def euclideanProdPUnit : WithLp 2 ((𝔼 1) × PUnit.{w + 1}) ≃ᵢ 𝔼 1 where
  toFun p := p.fst
  invFun e := WithLp.toLp 2 (e, PUnit.unit)
  left_inv p := rfl
  right_inv e := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [withLp2_dist_eq, Subsingleton.elim p.snd q.snd, dist_self]
    simp [Real.sqrt_sq dist_nonneg]

variable {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}

/-- **Flat balls at a uniform scale** (noncollapsed limits, `n = 1`): there is `s₀ > 0` such that
for every `ε > 0`, `y ∈ X` and `0 < t ≤ s₀`, `d_pGH((B_t(y), y), (B_t(0), 0)) < 2 ε t`. -/
theorem IsNCRicciLimit.exists_flat_dim_one (h : IsNCRicciLimit.{u, w} 1 X x) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 / 16 ∧ ∀ ε : ℝ, 0 < ε → ∀ (y : X) (t : ℝ) (ht : 0 < t), t ≤ s₀ →
      pghEDist (EBall y t) (EBall (0 : 𝔼 1) t) (EBall.center y ht) (EBall.center 0 ht) <
        ENNReal.ofReal (2 * ε * t) := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, ⟨v, hv0, hv⟩, hconv⟩ := h
  refine ⟨min (1 / 16) (v / 32), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun ε hε y t ht hts ↦ ?_⟩
  have hconvc := hconv.pointedGHCloseConverges
  have hA : ∀ i, HasApproxSegments (PointedComponent 1 (p i)) := fun i ↦
    (isGeodesicSpace_pointedComponent (p i)).hasApproxSegments
  have hXg : IsGeodesicSpace X := isGeodesicSpace_of_pointedGHCloseConverges
    (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hconvc
  have h16 : t ≤ 1 / 16 := hts.trans (min_le_left _ _)
  have h32 : 32 * t ≤ v := by
    have := hts.trans (min_le_right _ _)
    linarith
  refine pghEDist_eball_lt_of_weak_flat_le hconvc hA hXg.hasApproxSegments (e := (0 : 𝔼 1))
    (c₀ := dist x y + 2) (s₀ := min (1 / 16) (v / 32)) hε ?_ y ht (by linarith) hts
  refine Eventually.of_forall fun i z s hs hzs hss ↦ ?_
  have hs16 : s ≤ 1 / 16 := hss.trans (min_le_left _ _)
  have hs32 : 32 * s ≤ v := by
    have := hss.trans (min_le_right _ _)
    linarith
  exact pghEDist_eball_lt_pointedComponent_dim_one isRiemannianVolume_notesVolume (p i) hε
    (hv i) (c₀ := dist x y + 2) (by positivity) z hs hs16 hs32 (by linarith [dist_nonneg (x := PointedComponent.base 1 (p i)) (y := z)])

end Main

section Final

variable {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}

/-- For `n = 1` the stratum `S^0` is empty. -/
theorem quantStratum_zero_eq_empty_of_dim_one (h : IsNCRicciLimit.{u, w} 1 X x) :
    quantStratum X 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
  obtain ⟨η, hη, hall⟩ := mem_quantStratum_iff.1 hy
  obtain ⟨s₀, hs₀, hs₀1, F⟩ := h.exists_flat_dim_one
  have h1 := hall s₀ hs₀ PUnit.{w + 1} PUnit.unit s₀ hs₀ le_rfl (hs₀1.trans (by norm_num))
  have h2 := F (η / 4) (by positivity) y s₀ hs₀ le_rfl
  have hφ : (euclideanProdPUnit.{w}).symm 0 = WithLp.toLp 2 ((0 : 𝔼 (0 + 1)), PUnit.unit) := rfl
  have e := pghEDist_congr (IsometryEquiv.refl (EBall y s₀))
    (EBall.isometryEquiv (euclideanProdPUnit.{w}).symm (a := (0 : 𝔼 1))
      (b := WithLp.toLp 2 ((0 : 𝔼 (0 + 1)), PUnit.unit)) rfl s₀)
    (EBall.center y hs₀) (EBall.center 0 hs₀)
  rw [EBall.isometryEquiv_center (euclideanProdPUnit.{w}).symm (a := (0 : 𝔼 1))
    (b := WithLp.toLp 2 ((0 : 𝔼 (0 + 1)), PUnit.unit)) rfl hs₀] at e
  have h3 : pghEDist (EBall y s₀) (EBall (WithLp.toLp 2 ((0 : 𝔼 (0 + 1)), PUnit.unit)) s₀)
      (EBall.center y hs₀) (EBall.center _ hs₀) < ENNReal.ofReal (η / 2 * s₀) := by
    refine lt_of_eq_of_lt e (lt_of_lt_of_eq h2 ?_)
    congr 1; ring
  have h4 : ENNReal.ofReal (η / 2 * s₀) < ENNReal.ofReal (η * s₀) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
  exact absurd h1 (not_le.2 (h3.trans h4))

/-- `dim_H S^k ≤ k` for noncollapsed Ricci limits of dimension `n ≤ 1`. -/
theorem dimH_quantStratum_le_of_le_one {n : ℕ} (hn : n ≤ 1) {X : Type w} [MetricSpace X]
    [ProperSpace X] {x : X} (h : IsNCRicciLimit.{u, w} n X x) (k : ℕ) :
    dimH (quantStratum X k) ≤ k := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hv, hconv⟩ := h
    have := subsingleton_of_pointedGHConverges_dim_zero rfl p hconv
    rw [(Set.subsingleton_of_subsingleton (s := quantStratum X k)).dimH_zero]
    exact bot_le
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [quantStratum_zero_eq_empty_of_dim_one h, dimH_empty]
      simp
    · refine (dimH_mono (subset_univ _)).trans ((h.dimH_le le_rfl).trans ?_)
      exact_mod_cast hk

end Final

end RicciGeometry
