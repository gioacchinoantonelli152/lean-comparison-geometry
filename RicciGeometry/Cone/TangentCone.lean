module

public import RicciGeometry.Cone.RescaleManifold
public import RicciGeometry.Cone.ConeGlobal
public import RicciGeometry.Cone.TangentConeSelect
public import RicciGeometry.GromovHausdorff.LimitGeodesic
public import RicciGeometry.GromovHausdorff.LimitUnique

/-!
# Tangent cones of noncollapsed Ricci limits are metric cones (Theorem 18.6)

Lecture notes, Theorem 18.6 (Cheeger–Colding 1997, p. 121): "Let `(X, d)` be a noncollapsed
Ricci-limit space, that is, `(M_iⁿ, d_{g_i}, p_i) →pGH (X, d, x)`, `Ric_{M_iⁿ} ≥ −1`,
`inf_i Vol(B_1(p_i)) > 0`. Then, for every `x ∈ X`, every tangent cone at `x`, that is, any limit
point of `(X, r_i⁻¹ d, x)` with `r_i ↓ 0`, is a metric cone over a metric space of diameter at
most `π`."

Readings: `M_i` complete (standing assumption p. 95), smooth, `n`-dimensional, not
necessarily connected, read on the component of `p_i`; convergence in the sense of Definition 9.6
(`PointedGHConverges`, proper spaces); `Ric ≥ −1` unnormalized (`RicciGE n (M i) (-1)`); `Vol` the
Riemannian volume; "`inf_i Vol(B_1(p_i)) > 0`" as `∃ v > 0, ∀ i, v ≤ Vol(B_1(p_i))`; the arbitrary
point is written `x'` (the notes use `x` twice); `r_i > 0`, `r_i → 0` (monotonicity
immaterial); "limit point" = limit of a subsequence `r_{φ j}` in the sense of Definition 9.6;
`diam Z ≤ π` as `ediam univ ≤ ofReal π`; every metric cone has a tip (`C(∅)` a point).

Route: uniform Theorem 18.7 machinery (Lemma 18.10 and (37), uniform
in the curvature `δ′ ∈ [0, δ]`) applied to the rescaled manifolds `(M_i, (R r_j)⁻² g)`; diagonal
selection on the Bishop–Gromov ratios (`exists_subseq_pinching`) and on the approximations
(`PointedGHCloseConverges.of_approx`); every rescaled unit ball of the tangent cone satisfies
`IsConeLimitData`, hence the global cone construction (`ConeGlobal.lean`).

* `IsTangentCone X x' Y y` — the inline definition of p. 121.
* `tangentCone_isMetricCone_pointed` — the pointed form (supplement): `Y ≃ᵢ C(Z)`, `y ↦` tip.
* `theorem_18_6` — Theorem 18.6 as printed (unpointed conclusion).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature MetricCone

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Tangent cone** (lecture notes, p. 121, inline in Theorem 18.6): `(Y, y)` is a tangent cone of
`X` at `x'` if it is a limit point of `(X, r_i⁻¹ d, x')` for some `r_i > 0`, `r_i → 0`: for some
strictly increasing `φ`, `(X, r_{φ j}⁻¹ d, x') → (Y, y)` in the sense of Definition 9.6. -/
def IsTangentCone (X : Type w) [MetricSpace X] [ProperSpace X] (x' : X) (Y : Type v)
    [MetricSpace Y] [ProperSpace Y] (y : Y) : Prop :=
  ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
    PointedGHConverges (fun j ↦ toRescaled (r (φ j)) x') y

/-! ### Metric lemmas -/

section Metric

/-- A weakly convergent sequence yields approximations at any fixed radius and error. -/
theorem PointedGHCloseConverges.eventually_isCloseApprox {A : ℕ → Type u}
    [∀ i, PseudoMetricSpace (A i)] {B : Type v} [PseudoMetricSpace B] {a : ∀ i, A i} {b : B}
    (h : PointedGHCloseConverges a b) (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∃ f : A i → B, IsCloseApprox f (a i) b T η := by
  obtain ⟨T', ε, f, hT, hε, hev⟩ := h
  filter_upwards [hev, hT.eventually_ge_atTop (max T 0), hε.eventually (ge_mem_nhds
    (show (0 : ℝ) < η / 3 by positivity))] with i hi hTi hεi
  obtain ⟨h1, h2, h3⟩ := hi
  have hε0 : 0 ≤ ε i := dist_nonneg.trans h1
  have hTT : T ≤ T' i := (le_max_left _ _).trans hTi
  have haT : a i ∈ closedBall (a i) (T' i) := mem_closedBall_self ((le_max_right _ _).trans hTi)
  refine ⟨f i, h1.trans (by linarith), fun z hz z' hz' ↦ (h2 z
    (closedBall_subset_closedBall hTT hz) z' (closedBall_subset_closedBall hTT hz')).trans
    (by linarith), fun w hw ↦ ?_⟩
  rw [mem_closedBall] at hw
  obtain ⟨a', ha', hfa'⟩ := h3 w (mem_closedBall.2 (by linarith))
  have k := h2 a' ha' (a i) haT
  rw [abs_le] at k
  refine ⟨a', mem_closedBall.2 ?_, hfa'.trans (by linarith)⟩
  linarith [dist_triangle4 (f i a') w b (f i (a i)), dist_comm b (f i (a i))]

/-- Weak convergence passes to subsequences. -/
theorem PointedGHCloseConverges.comp_strictMono {A : ℕ → Type u} [∀ i, PseudoMetricSpace (A i)]
    {B : Type v} [PseudoMetricSpace B] {a : ∀ i, A i} {b : B} (h : PointedGHCloseConverges a b)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    PointedGHCloseConverges (X := fun i ↦ A (ψ i)) (fun i ↦ a (ψ i)) b := by
  obtain ⟨T, ε, f, hT, hε, hev⟩ := h
  exact ⟨fun i ↦ T (ψ i), fun i ↦ ε (ψ i), fun i ↦ f (ψ i), hT.comp hψ.tendsto_atTop,
    hε.comp hψ.tendsto_atTop, hψ.tendsto_atTop.eventually hev⟩

/-- Limits of one-point spaces are one-point spaces. -/
theorem PointedGHCloseConverges.eq_of_subsingleton {A : ℕ → Type u}
    [∀ i, PseudoMetricSpace (A i)] {B : Type v} [MetricSpace B] {a : ∀ i, A i} {b : B}
    (h : PointedGHCloseConverges a b) (hA : ∀ i (z : A i), z = a i) (w : B) : w = b := by
  obtain ⟨T, ε, f, hT, hε, hev⟩ := h
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun τ hτ ↦ ?_)
  obtain ⟨i, hi, hTi, hεi⟩ := (hev.and ((hT.eventually_ge_atTop (dist w b + 1)).and
    (hε.eventually (ge_mem_nhds (show (0 : ℝ) < min (τ / 2) 1 by positivity))))).exists
  obtain ⟨h1, -, h3⟩ := hi
  obtain ⟨z, -, hz⟩ := h3 w (mem_closedBall.2 (by linarith [min_le_right (τ / 2) 1]))
  rw [hA i z] at hz
  linarith [dist_triangle w (f i (a i)) b, dist_comm w (f i (a i)), min_le_left (τ / 2) 1]

end Metric

/-! ### The cone property of the rescaled unit balls -/

section Cone

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **The unit ball of a blow-up limit satisfies the hypotheses of the cone construction.** Let
`q i` converge to `x'` (weakly), with noncollapsing `ν ≤ |B_t(q_i)|/tⁿ` for `t ≤ 1`, and let
`(X, s_j⁻¹ d, x') → (Y', y')` weakly with `s_j → 0`, `Y'` proper and geodesic. Then
`IsConeLimitData y'`. -/
theorem isConeLimitData_of_blowup (hn : 1 ≤ n) {μ : ∀ i, Measure (M i)}
    (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1))) {p : ∀ i, M i}
    {X : Type w} [MetricSpace X] {x' : X} {q : ∀ i, PointedComponent n (p i)}
    (hqc : PointedGHCloseConverges q x') {ν : ℝ} (hν : 0 < ν)
    (hnc : ∀ᶠ i in atTop, ∀ t, 0 < t → t ≤ 1 → ν ≤ ballVolume (μ i) (pcVal (q i)) t / t ^ n)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0))
    {Y' : Type v} [MetricSpace Y'] [ProperSpace Y'] {y' : Y'} (hY' : IsGeodesicSpace Y')
    (hconv : PointedGHCloseConverges (X := fun j ↦ Rescaled (s j) X)
      (fun j ↦ toRescaled (s j) x') y') :
    IsConeLimitData y' := by
  classical
  obtain ⟨ψ, hψ, A, B, hA, hB, hAB⟩ := exists_subseq_pinching
    (θ := fun i ↦ bgRatio n (μ i) (pcVal (q i)))
    (fun i t ht ↦ bgRatio_nonneg hn _ _ ht) (fun i t ht ↦ bgRatio_le_one hn (hRic i) (hμ i) _ ht)
    (fun i t t' ht htt ↦ bgRatio_anti hn (hRic i) (hμ i) _ ht htt) hs hs0
  have hqψ := hqc.comp_strictMono hψ
  have hnψ := hψ.tendsto_atTop.eventually hnc
  let G : ℕ → ℕ → Prop := fun j i ↦
    (∃ f : Rescaled (s j) (PointedComponent n (p (ψ i))) → Rescaled (s j) X,
      IsCloseApprox f (toRescaled (s j) (q (ψ i))) (toRescaled (s j) x') ((j : ℝ) + 1)
        (1 / ((j : ℝ) + 1))) ∧
    |bgRatio n (μ (ψ i)) (pcVal (q (ψ i))) (8 * s j) - A j| < 1 / ((j : ℝ) + 1) ∧
    |bgRatio n (μ (ψ i)) (pcVal (q (ψ i))) (16 * s j) - B j| < 1 / ((j : ℝ) + 1) ∧
    ∀ t, 0 < t → t ≤ 1 → ν ≤ ballVolume (μ (ψ i)) (pcVal (q (ψ i))) t / t ^ n
  have hG : ∀ j, ∃ i, G j i := fun j ↦ by
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    refine (((hqψ.rescale (hs j)).eventually_isCloseApprox ((j : ℝ) + 1) hj).and
      (((hA j).eventually (Metric.ball_mem_nhds _ hj)).and
      (((hB j).eventually (Metric.ball_mem_nhds _ hj)).and hnψ))).exists.imp fun i hi ↦ ?_
    exact ⟨hi.1, by simpa [Real.dist_eq] using hi.2.1, by simpa [Real.dist_eq] using hi.2.2.1,
      hi.2.2.2⟩
  choose N hN using hG
  choose f hf using fun j ↦ (hN j).1
  have hj0 : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcomp : PointedGHCloseConverges
      (X := fun j ↦ Rescaled (s j) (PointedComponent n (p (ψ (N j)))))
      (fun j ↦ toRescaled (s j) (q (ψ (N j)))) y' :=
    hconv.of_approx f (fun j ↦ (j : ℝ) + 1) (fun j ↦ 1 / ((j : ℝ) + 1))
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) hj0
      (Eventually.of_forall hf)
  have hnc' : ∀ᶠ j in atTop, ν ≤ ballVolume (μ (ψ (N j))) (pcVal (q (ψ (N j)))) (s j) /
      s j ^ n := by
    filter_upwards [hs0.eventually (ge_mem_nhds one_pos)] with j hj
    exact (hN j).2.2.2 (s j) (hs j) hj
  have hpinch : Tendsto (fun j ↦ bgRatio n (μ (ψ (N j))) (pcVal (q (ψ (N j)))) (8 * s j) -
      bgRatio n (μ (ψ (N j))) (pcVal (q (ψ (N j)))) (16 * s j)) atTop (𝓝 0) := by
    have he : Tendsto (fun j : ℕ ↦ |A j - B j| + 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hAB.abs.add (hj0.const_mul 2)
    refine tendsto_of_abs_sub_le he (Eventually.of_forall fun j ↦ ?_)
    have h1 := (hN j).2.1
    have h2 := (hN j).2.2.1
    rw [sub_zero]
    calc _ = |(A j - B j) + ((bgRatio n (μ (ψ (N j))) (pcVal (q (ψ (N j)))) (8 * s j) - A j) -
          (bgRatio n (μ (ψ (N j))) (pcVal (q (ψ (N j)))) (16 * s j) - B j))| := by
            congr 1; ring
      _ ≤ |A j - B j| + (|bgRatio n (μ (ψ (N j))) (pcVal (q (ψ (N j)))) (8 * s j) - A j| +
          |bgRatio n (μ (ψ (N j))) (pcVal (q (ψ (N j)))) (16 * s j) - B j|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      _ ≤ _ := by linarith
  exact isConeLimitData_of_pointedGHCloseConverges hY' hcomp
    (h1810_rescaled (M := fun j ↦ M (ψ (N j))) (μ := fun j ↦ μ (ψ (N j)))
      (q := fun j ↦ q (ψ (N j))) hn hν (fun j ↦ hμ _) (fun j ↦ hRic _) hs hs0 hnc' hpinch)
    (h37_rescaled (M := fun j ↦ M (ψ (N j))) (μ := fun j ↦ μ (ψ (N j)))
      (q := fun j ↦ q (ψ (N j))) hn hν (fun j ↦ hμ _) (fun j ↦ hRic _) hs hs0 hnc' hpinch)

end Cone

/-! ### Theorem 18.6 -/

/-- A pointed space with one point is isometric to `C(∅)`, the base point going to the tip. -/
theorem exists_cone_of_subsingleton {Y : Type v} [MetricSpace Y] (y : Y) (hY : ∀ z : Y, z = y) :
    ∃ (Z : Type v) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
      ∃ e : Y ≃ᵢ MetricCone Z, e y = tip := by
  refine ⟨ULift.{v} Empty, inferInstance, by
    rw [Metric.ediam_subsingleton Set.subsingleton_of_subsingleton]; exact bot_le, ?_⟩
  have hC : ∀ c : MetricCone (ULift.{v} Empty), c = tip := fun c ↦ eq_tip_of_isEmpty c
  exact ⟨{ toFun := fun _ ↦ tip
           invFun := fun _ ↦ y
           left_inv := fun z ↦ (hY z).symm
           right_inv := fun c ↦ (hC c).symm
           isometry_toFun := fun a b ↦ by rw [hY a, hY b, edist_self, edist_self] }, rfl⟩

section Main

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **Theorem 18.6, pointed form** (supplement): under the hypotheses of Theorem 18.6, every
tangent cone `(Y, y)` at a point `x'` is isometric to a metric cone `C(Z)` with `diam Z ≤ π`, by an
isometry sending `y` to the tip. -/
theorem tangentCone_isMetricCone_pointed (μ : ∀ i, Measure (M i))
    (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i)) (hRic : ∀ i, RicciGE n (M i) (-1))
    (p : ∀ i, M i) (hv : ∃ v > 0, ∀ i, v ≤ (μ i (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x)
    (x' : X) (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) {Y : Type v} [MetricSpace Y] [ProperSpace Y] (y : Y)
    (hY : PointedGHConverges (fun j ↦ toRescaled (r (φ j)) x') y) :
    ∃ (Z : Type v) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
      ∃ e : Y ≃ᵢ MetricCone Z, e y = tip := by
  have hXc := hconv.pointedGHCloseConverges
  have hYc := hY.pointedGHCloseConverges
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the components are points, hence so are `X` and `Y`
    have hpt : ∀ i (z : PointedComponent 0 (p i)), z = PointedComponent.base 0 (p i) := by
      intro i z
      refine dist_le_zero.1 (le_of_eq ?_)
      rw [dist_pc, pcVal_base, eq_of_edist_ne_top_of_dim_zero
        (edist_pc_ne_top z (PointedComponent.base 0 (p i))), pcVal_base, edist_self, ENNReal.toReal_zero]
    have hX := hXc.eq_of_subsingleton hpt
    exact exists_cone_of_subsingleton y (hYc.eq_of_subsingleton fun j z ↦
      (show ofRescaled z = x' from (hX (ofRescaled z)).trans (hX x').symm))
  have hRic' : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1)) := fun i ↦ ricciGE_normalize hn (hRic i)
  have hXg : IsGeodesicSpace X :=
    isGeodesicSpace_of_pointedGHCloseConverges (fun i ↦ isGeodesicSpace_pointedComponent (p i)) hXc
  obtain ⟨q, hq, hqd⟩ := PointedConverges.exists_recenter hXg (hXc.pointedConverges hXg) x'
  have hqc := pointedGHCloseConverges_of_pointedConverges hq
  obtain ⟨v, hv0, hvi⟩ := hv
  set D : ℝ := dist x x' + 2 with hD
  have hD1 : 1 ≤ D := by linarith [dist_nonneg (x := x) (y := x')]
  have hν : 0 < volModel n 0 1 * v / volModel n (-1) D := by
    have := volModel_pos hn (le_refl (0 : ℝ)) one_pos
    have := volModel_pos hn (by norm_num : (-1 : ℝ) ≤ 0) (by linarith : (0 : ℝ) < D)
    positivity
  have hnc : ∀ᶠ i in atTop, ∀ t, 0 < t → t ≤ 1 →
      volModel n 0 1 * v / volModel n (-1) D ≤ ballVolume (μ i) (pcVal (q i)) t / t ^ n := by
    filter_upwards [hqd] with i hi t ht ht1
    have hfin : edist (pcVal (q i)) (p i) ≠ ⊤ := edist_pc_ne_top (q i) (PointedComponent.base n (p i))
    rw [dist_pc, pcVal_base] at hi
    exact noncollapsed_of_bg hn (hRic' i) (hμ i) (hvi i) hfin (by linarith) ht (by linarith)
  have hYg : IsGeodesicSpace Y :=
    isGeodesicSpace_of_pointedGHCloseConverges (fun j ↦ isGeodesicSpace_rescaled hXg) hYc
  have H : ∀ R : ℝ, 0 < R → IsConeLimitData (toRescaled R y) := by
    intro R hR
    have hs : ∀ j, 0 < R * r (φ j) := fun j ↦ mul_pos hR (hr _)
    have hs0 : Tendsto (fun j ↦ R * r (φ j)) atTop (𝓝 0) := by
      simpa using (hr0.comp hφ.tendsto_atTop).const_mul R
    exact isConeLimitData_of_blowup hn hμ hRic' hqc hν hnc hs hs0 (isGeodesicSpace_rescaled hYg)
      (hYc.rescale_rescaled (fun j ↦ hr (φ j)) hR)
  exact (isConeData_of_rescaled hYg H).exists_isometryEquiv_cone

/-- **Theorem 18.6** (Cheeger–Colding 1997; lecture notes, p. 121), as printed:
let `(M_i, p_i)` be complete Riemannian `n`-manifolds with Riemannian volumes `μ_i`,
`Ric ≥ −1` and `inf_i Vol(B_1(p_i)) > 0`, whose pointed components converge (Definition 9.6) to
`(X, x)`. Then for every `x' ∈ X`, every tangent cone at `x'` — any limit `(Y, y)` of
`(X, r_{φ j}⁻¹ d, x')` with `r_j > 0`, `r_j → 0`, `φ` strictly increasing — is a metric cone over
a metric space of diameter at most `π`. -/
theorem theorem_18_6 (μ : ∀ i, Measure (M i)) (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (hv : ∃ v > 0, ∀ i, v ≤ (μ i (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) :
    ∀ x' : X, ∀ r : ℕ → ℝ, (∀ j, 0 < r j) → Tendsto r atTop (𝓝 0) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (Y : Type v) [MetricSpace Y] [ProperSpace Y] (y : Y),
        PointedGHConverges (fun j ↦ toRescaled (r (φ j)) x') y →
        ∃ (Z : Type v) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
          Nonempty (Y ≃ᵢ MetricCone Z) := by
  intro x' r hr hr0 φ hφ Y _ _ y hY
  obtain ⟨Z, _, hZ, e, -⟩ := tangentCone_isMetricCone_pointed μ hμ hRic p hv hconv x' r hr hr0 φ hφ
    y hY
  exact ⟨Z, inferInstance, hZ, ⟨e⟩⟩

/-- Theorem 18.6 in terms of `IsTangentCone` (pointed form). -/
theorem IsTangentCone.isMetricCone (μ : ∀ i, Measure (M i))
    (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i)) (hRic : ∀ i, RicciGE n (M i) (-1))
    (p : ∀ i, M i) (hv : ∃ v > 0, ∀ i, v ≤ (μ i (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (hconv : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) {x' : X}
    {Y : Type v} [MetricSpace Y] [ProperSpace Y] {y : Y} (h : IsTangentCone X x' Y y) :
    ∃ (Z : Type v) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
      ∃ e : Y ≃ᵢ MetricCone Z, e y = tip := by
  obtain ⟨r, hr, hr0, φ, hφ, hY⟩ := h
  exact tangentCone_isMetricCone_pointed μ hμ hRic p hv hconv x' r hr hr0 φ hφ y hY

end Main

end RicciGeometry
