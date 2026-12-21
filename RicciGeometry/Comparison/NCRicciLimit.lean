module

public import RicciGeometry.Cone.RescaleHookup
public import RicciGeometry.Cone.BlowupApprox
public import RicciGeometry.Cone.TangentConeExists
public import RicciGeometry.Comparison.StratificationDefs
public import RicciGeometry.Comparison.TangentConeDimension
public import RicciGeometry.Comparison.LimitVolumeBoundsFinite
public import RicciGeometry.Comparison.LimitMeasureBG

/-!
# Noncollapsed Ricci limits as a class

`IsNCRicciLimit n X x`: `(X, x)` is a pointed Gromov-Hausdorff limit (Definition 9.6) of the
pointed components of complete Riemannian `n`-manifolds with `Ric ≥ −1` and
`inf_i Vol(B_1(p_i)) > 0` (Corollary 16.21 hypotheses, bundled existentially).

* wrappers (geodesic, Bishop-Gromov measure, tangent cones exist, metric cones, packing
  bounds, `dimH ≤ n`);
* `IsNCRicciLimit.recenter`;
* `IsNCRicciLimit.tangentCone` (tangent cones of NC limits are NC limits).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u u' v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanNCRL (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

/-- **Pointed noncollapsed Ricci limits** in manifold universe `u` (bundled existential): the
hypotheses of Corollary 16.21 on a family of complete Riemannian `n`-manifolds in `Type u`. -/
def IsNCRicciLimit (n : ℕ) (X : Type w) [MetricSpace X] [ProperSpace X] (x : X) : Prop :=
  ∃ (M : ℕ → Type u) (_ : ∀ i, EMetricSpace (M i)) (_ : ∀ i, ChartedSpace (𝔼 n) (M i))
    (_ : ∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i))
    (_ : ∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (_ : ∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (_ : ∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)) (_ : ∀ i, CompleteSpace (M i))
    (_ : ∀ i, MeasurableSpace (M i)) (_ : ∀ i, BorelSpace (M i)),
    (∀ i, RicciGE n (M i) (-1)) ∧ ∃ p : ∀ i, M i,
    (∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal) ∧
    PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x

namespace IsNCRicciLimit

section N0

variable {n : ℕ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}

/-- **N0.** A noncollapsed Ricci limit is a geodesic space. -/
theorem isGeodesicSpace (h : IsNCRicciLimit.{u, w} n X x) : IsGeodesicSpace X := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hv, hconv⟩ := h
  exact isGeodesicSpace_of_pointedGHCloseConverges
    (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hconv.pointedGHCloseConverges

/-- **N0.** A noncollapsed Ricci limit carries a Bishop-Gromov measure (for the Borel
sigma-algebra) based at `x`. -/
theorem exists_isBGMeasure (hn : 1 ≤ n) (h : IsNCRicciLimit.{u, w} n X x) :
    ∃ (_ : MeasurableSpace X) (_ : BorelSpace X) (ν : Measure X), IsBGMeasure n ν x := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, ⟨v, hv0, hv⟩, hconv⟩ := h
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let _ : ∀ i, MeasurableSpace (PointedComponent n (p i)) := fun _ ↦ borel _
  have : ∀ i, BorelSpace (PointedComponent n (p i)) := fun _ ↦ ⟨rfl⟩
  obtain ⟨Z, _, hc, hs, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  obtain ⟨ms, hms, μ, hμ, hconc, hL⟩ := exists_limitMeasure hn hRic hΨi hΨ hclause
  obtain ⟨-, hBG, -⟩ := isBGMeasure_limit hn hRic hv0 hv hΨi hΨ hclause hms hconc hL
  exact ⟨inferInstance, inferInstance, _, hBG⟩

/-- **N0.** Tangent cones exist at every point of a noncollapsed Ricci limit (geodesic, proper,
in the universe of `X`). -/
theorem exists_isTangentCone (hn : 1 ≤ n) (h : IsNCRicciLimit.{u, w} n X x) (x' : X) :
    ∃ (C : Type w) (_ : MetricSpace C) (_ : ProperSpace C) (o : C),
      IsGeodesicSpace C ∧ IsTangentCone X x' C o := by
  obtain ⟨_, _, ν, hν⟩ := h.exists_isBGMeasure hn
  exact RicciGeometry.exists_isTangentCone h.isGeodesicSpace hn hν x'

/-- **N0.** Every tangent cone of a noncollapsed Ricci limit is a metric cone, the base point
being the tip (Theorem 18.6). -/
theorem isMetricCone (h : IsNCRicciLimit.{u, w} n X x) {x' : X} {Y : Type v} [MetricSpace Y]
    [ProperSpace Y] {y : Y} (hY : IsTangentCone X x' Y y) :
    ∃ (Z : Type v) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
      ∃ e : Y ≃ᵢ MetricCone Z, e y = MetricCone.tip := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hv, hconv⟩ := h
  exact IsTangentCone.isMetricCone (fun i ↦ notesVolume n (M i))
    (fun i ↦ isRiemannianVolume_notesVolume) hRic p hv hconv hY

/-- **N0 (packing, `ℓ²` splitting).** If a tangent cone of `X` at `x'` is isometric to
`ℝᵏ × W` with `W` geodesic with two distinct points, then `k + 1 ≤ n`. -/
theorem succ_le_of_isometryEquiv_withLp (hn : 1 ≤ n) (h : IsNCRicciLimit.{u, w} n X x)
    {x' : X} {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hC : IsTangentCone X x' C o)
    {k : ℕ} {W : Type u'} [MetricSpace W] (hW : IsGeodesicSpace W)
    (e : C ≃ᵢ WithLp 2 ((𝔼 k) × W)) {w w' : W} (hww : w ≠ w') : k + 1 ≤ n := by
  obtain ⟨_, _, ν, hν⟩ := h.exists_isBGMeasure hn
  exact hC.succ_le_of_isometryEquiv_withLp hn hν hW e hww

/-- **N0 (packing, Euclidean).** If a tangent cone of `X` at `x'` is isometric to `ℝᵏ`, then
`n ≤ k`. -/
theorem le_of_isometryEquiv_euclidean (hn : 1 ≤ n) (h : IsNCRicciLimit.{u, w} n X x)
    {x' : X} {C : Type v} [MetricSpace C] [ProperSpace C] {o : C} (hC : IsTangentCone X x' C o)
    {k : ℕ} (e : C ≃ᵢ 𝔼 k) : n ≤ k := by
  obtain ⟨_, _, ν, hν⟩ := h.exists_isBGMeasure hn
  exact hC.le_of_isometryEquiv_euclidean hn hν e

/-- **N0.** `dim_H X ≤ n` for a noncollapsed Ricci limit with `n ≥ 1`. -/
theorem dimH_le (hn : 1 ≤ n) (h : IsNCRicciLimit.{u, w} n X x) :
    dimH (univ : Set X) ≤ (n : ℝ≥0∞) := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, hv, hconv⟩ := h
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hlf := isLocallyFiniteMeasure_hausdorffMeasureNotes_of_noncollapsed hn hRic p hv hconv
  have hfin : ∀ m : ℕ, μH[((n : ℝ≥0) : ℝ)] (closedBall x m) ≠ ⊤ := fun m h0 ↦ by
    have h1 := (isCompact_closedBall x (m : ℝ)).measure_lt_top
      (μ := (hausdorffMeasureNotes (n : ℝ) : Measure X))
    rw [NNReal.coe_natCast] at h0
    rw [hausdorffMeasureNotes_apply_eq, h0,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (hausdorffNormalization_pos (Nat.cast_nonneg n))).ne']
      at h1
    exact lt_irrefl _ h1
  rw [← iUnion_closedBall_nat x, dimH_iUnion]
  refine iSup_le fun m ↦ ?_
  exact dimH_le_of_hausdorffMeasure_ne_top (hfin m)

end N0

/-! ### N1: recentring -/

section N1

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- The component of a point `pcVal q` of the component of `p` is isometric to the component of
`p`, the base point corresponding to `q`. -/
def recenterComponentEquiv {p : M} (q : PointedComponent n p) :
    PointedComponent n (pcVal q) ≃ᵢ PointedComponent n p where
  toFun a := toPC (n := n) (p := p) (x := pcVal a)
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨edist_pc_ne_top (PointedComponent.base n p) q,
        edist_pc_ne_top (PointedComponent.base n (pcVal q)) a⟩) (edist_triangle _ _ _))
  invFun b := toPC (n := n) (p := pcVal q) (x := pcVal b) (edist_pc_ne_top q b)
  left_inv a := rfl
  right_inv b := rfl
  isometry_toFun := Isometry.of_dist_eq fun a a' ↦ by
    rw [dist_pc, dist_pc]
    rfl

theorem recenterComponentEquiv_base {p : M} (q : PointedComponent n p) :
    recenterComponentEquiv q (PointedComponent.base n (pcVal q)) = q := rfl

end N1

section N1Seq

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] {p : ∀ i, M i}

/-- Rebasing weak pointed convergence of components at points of the same components. -/
theorem pointedGHCloseConverges_recenterComponent {Y : Type w} [MetricSpace Y] {y : Y}
    {b : ∀ i, PointedComponent n (p i)}
    (h : PointedGHCloseConverges (X := fun i ↦ PointedComponent n (p i)) b y) :
    PointedGHCloseConverges (X := fun i ↦ PointedComponent n (pcVal (b i)))
      (fun i ↦ PointedComponent.base n (pcVal (b i))) y := by
  have := h.of_scale one_pos (fun i ↦ recenterComponentEquiv (b i))
    (fun i ↦ (recenterComponentEquiv (b i)).surjective)
    (fun i x y ↦ by rw [one_mul]; exact ((recenterComponentEquiv (b i)).dist_eq x y).symm)
    id Function.surjective_id (fun x y ↦ by simp)
    (fun i ↦ PointedComponent.base n (pcVal (b i))) (fun i ↦ rfl)
  simpa using this

end N1Seq

section N1Main

variable {n : ℕ} {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}

/-- **N1 (recentring).** A noncollapsed Ricci limit is a noncollapsed Ricci limit at every
base point (`n ≥ 1`). -/
theorem recenter (hn : 1 ≤ n) (h : IsNCRicciLimit.{u, w} n X x) (x' : X) :
    IsNCRicciLimit.{u, w} n X x' := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, ⟨v, hv0, hv⟩, hconv⟩ := h
  obtain ⟨Z, _, hc, hsep, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  obtain ⟨b, hb⟩ := exists_seq_near_of_clause hΨi hclause x'
  have hbc := PointedGHCloseConverges.of_near_base hΨi hΨ hclause hb
  obtain ⟨i₀, hi₀⟩ := hclause 1 one_pos 1 one_pos
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((eventually_ge_atTop i₀).and
    (hb.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))))
  set D0 : ℝ := dist x x' + 2 with hD0
  have hbd : ∀ i ≥ J, dist (PointedComponent.base n (p i)) (b i) ≤ D0 := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := hJ i hi
    have h3 := (hi₀ i h1).1
    rw [← (hΨi i).dist_eq]
    have := dist_triangle4 (Ψi i (PointedComponent.base n (p i))) (Ψ x) (Ψ x') (Ψi i (b i))
    rw [hΨ.dist_eq, dist_comm (Ψ x') (Ψi i (b i))] at this
    linarith
  have hψ : StrictMono (fun i : ℕ ↦ i + J) := fun a b hab ↦ by simpa using hab
  have hbc' := (hbc.comp_strictMono hψ)
  refine ⟨fun i ↦ M (i + J), fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ hRic _,
    fun i ↦ pcVal (b (i + J)), ⟨volModel n 0 1 * v / volModel n (-1) (D0 + 1),
      noncollapse_const_pos hn hv0 (by positivity), fun i ↦ ?_⟩, ?_⟩
  · have hfin : edist (pcVal (b (i + J))) (p (i + J)) ≠ ⊤ :=
      edist_pc_ne_top (b (i + J)) (PointedComponent.base n (p (i + J)))
    have hD : (edist (pcVal (b (i + J))) (p (i + J))).toReal + 1 ≤ D0 + 1 := by
      have e : (edist (pcVal (b (i + J))) (p (i + J))).toReal =
          dist (b (i + J)) (PointedComponent.base n (p (i + J))) := (dist_pc (b (i + J)) (PointedComponent.base n (p (i + J)))).symm
      rw [e, dist_comm]
      linarith [hbd (i + J) (by omega)]
    have := noncollapsed_of_bg hn (ricciGE_normalize hn (hRic (i + J)))
      isRiemannianVolume_notesVolume (p := p (i + J)) (x := pcVal (b (i + J))) (v := v)
      (D := D0 + 1) (hv (i + J)) hfin hD one_pos (by linarith [dist_nonneg (x := x) (y := x')])
    simpa [ballVolume] using this
  · exact (pointedGHCloseConverges_recenterComponent hbc').pointedGHConverges

/-! ### N2: tangent cones stay in the class -/

/-- **N2 (tangent cones of noncollapsed Ricci limits).** If `(X, x)` is a noncollapsed Ricci
limit (`n ≥ 1`) and `(C, o)` is a tangent cone of `X` at some point `x'`, then `(C, o)` is a
noncollapsed Ricci limit, through the manifolds `Rescale (s_j)⁻¹ (M_{k_j})`. -/
theorem tangentCone (hn : 1 ≤ n) (h : IsNCRicciLimit.{u, w} n X x) {x' : X} {C : Type w}
    [MetricSpace C] [ProperSpace C] {o : C} (hC : IsTangentCone X x' C o) :
    IsNCRicciLimit.{u, w} n C o := by
  have hX : IsGeodesicSpace X := h.isGeodesicSpace
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hRic, p, ⟨v, hv0, hv⟩, hconv⟩ := h
  obtain ⟨r, hr, hr0, φ, hφ, hconvC⟩ := hC
  have hCg : IsGeodesicSpace C := isGeodesicSpace_of_pointedGHCloseConverges
    (fun j ↦ isGeodesicSpace_rescaled hX) hconvC.pointedGHCloseConverges
  obtain ⟨Z, _, hc, hsep, Ψi, Ψ, hΨi, hΨ, hclause⟩ := id hconv
  obtain ⟨k, z', q, hk, hz', hq, hconvq⟩ := exists_blowup_approx (n := n) (M := M) (p := p) hΨi hΨ
    hclause (ms := fun i ↦ i) (fun a b hab ↦ hab) hCg hr (φ := φ) hconvC o (R := 1) one_pos
    (ε := fun j ↦ 1 / ((j : ℝ) + 1)) (fun j ↦ by positivity) (fun _ _ _ _ ↦ True)
    (fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ trivial)
  set s : ℕ → ℝ := fun j ↦ 1 * r (φ j) with hs_def
  have hs : ∀ j, 0 < s j := fun j ↦ by simp only [hs_def, one_mul]; exact hr _
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have := hr0.comp hφ.tendsto_atTop
    simp only [hs_def, one_mul]
    exact this
  -- weak convergence to `o`
  have hconvq' : PointedGHCloseConverges
      (X := fun j ↦ Rescaled (s j) (PointedComponent n (p (k j))))
      (fun j ↦ toRescaled (s j) (q j)) o := by
    have := hconvq.of_scale (c := 1) one_pos (fun j ↦ id) (fun j ↦ Function.surjective_id)
      (fun j x y ↦ by simp) (ofRescaled : Rescaled 1 C → C) (fun a ↦ ⟨toRescaled 1 a, rfl⟩)
      (fun a b ↦ by rw [one_mul, dist_rescaled one_pos]; simp)
      (fun j ↦ toRescaled (s j) (q j)) (fun j ↦ rfl)
    simpa using this
  -- eventual bounds
  obtain ⟨i₀, hi₀⟩ := hclause 1 one_pos 1 one_pos
  set D0 : ℝ := dist x x' + 3 with hD0
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((hk.eventually_ge_atTop i₀).and
    ((hs0.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).and hz'))
  have hbd : ∀ j ≥ J, dist (PointedComponent.base n (p (k j))) (q j) ≤ D0 ∧ s j ≤ 1 :=
    fun j hj ↦ by
    obtain ⟨h1, h2, h3⟩ := hJ j hj
    have h4 := (hi₀ (k j) h1).1
    have h5 := (hq j).1
    have hε1 : 1 / ((j : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have h6 : dist x' (z' j) ≤ 1 := by
      refine h3.trans ?_
      rw [dist_self, zero_add, one_mul]
      simpa [hs_def] using h2
    refine ⟨?_, h2⟩
    rw [← (hΨi (k j)).dist_eq]
    have := dist_triangle4 (Ψi (k j) (PointedComponent.base n (p (k j)))) (Ψ x) (Ψ (z' j))
      (Ψi (k j) (q j))
    rw [hΨ.dist_eq, dist_comm (Ψ (z' j)) (Ψi (k j) (q j))] at this
    have h7 := dist_triangle x x' (z' j)
    linarith
  have hψ : StrictMono (fun i : ℕ ↦ i + J) := fun a b hab ↦ by simpa using hab
  have hconvt := hconvq'.comp_strictMono hψ
  have hF : ∀ i, Fact (0 < (s (i + J))⁻¹) := fun i ↦ ⟨inv_pos.2 (hs _)⟩
  refine ⟨fun i ↦ Rescale (s (i + J))⁻¹ (M (k (i + J))), fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance, fun i ↦ inferInstance,
    fun i ↦ ricciGE_rescale_inv_neg_one (hbd _ (by omega)).2 (hRic _),
    fun i ↦ toRescale (s (i + J))⁻¹ (pcVal (q (i + J))),
    ⟨volModel n 0 1 * v / volModel n (-1) (D0 + 1),
      noncollapse_const_pos hn hv0 (by positivity), fun i ↦ ?_⟩, ?_⟩
  · have hfin : edist (pcVal (q (i + J))) (p (k (i + J))) ≠ ⊤ :=
      edist_pc_ne_top (q (i + J)) (PointedComponent.base n (p (k (i + J))))
    have hD : (edist (pcVal (q (i + J))) (p (k (i + J)))).toReal + 1 ≤ D0 + 1 := by
      have e : (edist (pcVal (q (i + J))) (p (k (i + J)))).toReal =
          dist (q (i + J)) (PointedComponent.base n (p (k (i + J)))) :=
        (dist_pc (q (i + J)) (PointedComponent.base n (p (k (i + J))))).symm
      rw [e, dist_comm]
      linarith [(hbd (i + J) (by omega)).1]
    exact notesVolume_rescale_ball_ge hn (hRic _) (hv _) hfin hD (hs _) (hbd (i + J) (by omega)).2
  · exact pointedGHConverges_of_rescaleComponent (M := fun i ↦ M (k (i + J)))
      (p := fun i ↦ p (k (i + J))) (q := fun i ↦ q (i + J)) (s := fun i ↦ s (i + J))
      (fun i ↦ hs _) hconvt

end N1Main

end IsNCRicciLimit

end RicciGeometry
