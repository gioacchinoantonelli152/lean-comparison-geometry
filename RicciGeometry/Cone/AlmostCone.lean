module

public import RicciGeometry.Cone.ConeLimitManifold
public import RicciGeometry.Cone.PointedBalls

/-!
# Almost volume cone implies almost metric cone (Theorems 18.1 and 18.7)

Lecture notes, Theorem 18.7 (p. 121; proof pp. 122–132): "For every `ε, ν > 0` and every
`n ∈ ℕ`, there is `δ > 0` such that the following holds. Suppose that `(Mⁿ, g)` satisfies
`Ric ≥ −(n − 1)δ` (#0), `Vol(B_1(p)) ≥ ν` (#1) and
`Vol(B_8(p))/V(n, −δ, 8) − Vol(B_16(p))/V(n, −δ, 16) < δ` (#2). Then
`d_GH((B_1(p), p), (B_1(z*), z*)) ≤ ε`, where `z*` is the tip of a metric cone `C(Z)`, with
`diam Z ≤ π`."

Theorem 18.1 (p. 119) is the same statement with
`Vol(B_δ(p))/V(n, −δ, δ) − Vol(B_16(p))/V(n, −δ, 16) < δ` and without `diam Z ≤ π`.

Readings: `M` complete
(standing assumption p. 95), smooth, not necessarily connected; `Vol` the Riemannian volume `μ`
(`IsRiemannianVolume`); (#0) `RicciGE n M (−(n − 1)δ)`; `V(n, k, r) = volModel n k r`; volumes as
`toReal` (finite, `M` proper on components); `d_GH` of the pointed open unit balls is `pghEDist`
of `EBall p 1` and `EBall z* 1` with their centers; `Z : Type u` any metric space;
`diam Z ≤ π` as `Metric.ediam univ ≤ ofReal π`; every metric cone has a tip (so `n = 0`
is covered with `Z = ∅`).

Route (pp. 127–128, with some repairs): by contradiction, a sequence with `δ_i → 0`
(uniform hypotheses) has a subsequence whose pointed components converge to a
proper geodesic space `(Y, y)` (Corollary 9.8); Lemma 18.10 and (37) pass to the limit
(`ConeLimit.lean`, `ConeLimitManifold.lean`), so `B_1(y)` is isometric to a cone ball
(`ConeConstruction.lean`); the open balls converge (`tendsto_pghEDist_eball_of_pointedGHConverges`),
contradicting the assumption.

* `almost_metric_cone_uniform` — the **uniform supplement**: curvature
  `δ′ ∈ [0, δ]`, model `V(n, −δ′, ·)`, threshold `δ`;
* **`almost_metric_cone_diam`** — Theorem 18.7 as printed;
* **`almost_metric_cone`** — Theorem 18.1 as printed (from the uniform 18.7 for `δ ≤ 8`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset MetricCone

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanAC (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **The sequential form of the uniform Theorem 18.7** (§18.6): for a sequence satisfying the
uniform hypotheses with thresholds `δ i → 0` (`0 ≤ δ' i ≤ δ i ≤ 1`), some member is `ε`-close to
the unit ball of a cone over a space of diameter `≤ π`. -/
theorem exists_cone_of_seq (hn : 1 ≤ n) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν)
    (μ : ∀ i, Measure (M i)) (δ δ' : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hδ1 : ∀ i, δ i ≤ 1)
    (hδ'0 : ∀ i, 0 ≤ δ' i) (hδ' : ∀ i, δ' i ≤ δ i) (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (-(((n : ℝ) - 1) * δ' i))) (p : ∀ i, M i)
    (hν1 : ∀ i, ν ≤ (μ i (eball (p i) (ENNReal.ofReal 1))).toReal)
    (h2 : ∀ i, (μ i (eball (p i) (ENNReal.ofReal 8))).toReal / volModel n (-δ' i) 8 -
      (μ i (eball (p i) (ENNReal.ofReal 16))).toReal / volModel n (-δ' i) 16 < δ i) :
    ∃ i, ∃ (Z : Type u) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
      pghEDist (EBall (p i) 1) (EBall (tip : MetricCone Z) 1) (EBall.center (p i) one_pos)
        (EBall.center _ one_pos) < ENNReal.ofReal ε := by
  have hRic1 : ∀ i, RicciGE n (M i) (((n : ℝ) - 1) * (-1)) := fun i ↦ by
    have := ricciGE_uniform_mono (hRic i) ((hδ' i).trans (hδ1 i))
    rwa [mul_one, ← mul_neg_one] at this
  obtain ⟨φ, hφ, Y, _, _, y, hYg, hconv⟩ :=
    exists_subseq_pointedGHConverges_of_ricciGE_geodesic hn (-1) hRic1 p
  have hδφ : Tendsto (δ ∘ φ) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
  have hclose := hconv.pointedGHCloseConverges
  have H : IsConeLimitData y := isConeLimitData_of_pointedGHCloseConverges hYg hclose
    (h1810_of_seq (M := fun j ↦ M (φ j)) (μ := fun j ↦ μ (φ j)) hν hδφ (fun j ↦ hδ'0 (φ j))
      (fun j ↦ hδ' (φ j)) (fun j ↦ hμ (φ j)) (fun j ↦ hRic (φ j)) (fun j ↦ hν1 (φ j))
      (fun j ↦ h2 (φ j)))
    (h37_of_seq (M := fun j ↦ M (φ j)) (μ := fun j ↦ μ (φ j)) hν hδφ (fun j ↦ hδ'0 (φ j))
      (fun j ↦ hδ' (φ j)) (fun j ↦ hμ (φ j)) (fun j ↦ hRic (φ j)) (fun j ↦ hν1 (φ j))
      (fun j ↦ h2 (φ j)))
  obtain ⟨Z, _, hdiam, hZ⟩ := exists_cone_pghEDist_eq_zero H
  have hlim := tendsto_pghEDist_eball_of_pointedGHConverges hconv
    (fun j ↦ (isGeodesicSpace_pointedComponent (p (φ j))).hasApproxSegments)
    hYg.hasApproxSegments one_pos
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨φ j, Z, inferInstance, hdiam, ?_⟩
  calc pghEDist (EBall (p (φ j)) 1) (EBall (tip : MetricCone Z) 1) (EBall.center _ one_pos)
        (EBall.center _ one_pos)
      ≤ pghEDist (EBall (p (φ j)) 1) (EBall (PointedComponent.base n (p (φ j))) 1)
          (EBall.center _ one_pos) (EBall.center _ one_pos) +
        pghEDist (EBall (PointedComponent.base n (p (φ j))) 1) (EBall (tip : MetricCone Z) 1)
          (EBall.center _ one_pos) (EBall.center _ one_pos) := pghEDist_triangle _ _ _
    _ ≤ 0 + (pghEDist (EBall (PointedComponent.base n (p (φ j))) 1) (EBall y 1)
          (EBall.center _ one_pos) (EBall.center _ one_pos) +
        pghEDist (EBall y 1) (EBall (tip : MetricCone Z) 1) (EBall.center _ one_pos)
          (EBall.center _ one_pos)) := by
        rw [pghEDist_eball_pointedComponent (n := n) (p (φ j))]
        exact add_le_add le_rfl (pghEDist_triangle
          (EBall.center (PointedComponent.base n (p (φ j))) one_pos)
          (EBall.center y one_pos) (EBall.center (tip : MetricCone Z) one_pos))
    _ < ENNReal.ofReal ε := by rw [hZ, zero_add, add_zero]; exact hj

end Sequence

/-- **Theorem 18.7, uniform version** (supplement): for every `n`, `ε > 0`,
`ν > 0` there is `δ > 0` such that for every `δ′ ∈ [0, δ]`, every complete Riemannian `n`-manifold
`M` with Riemannian volume `μ` and `Ric ≥ −(n − 1)δ′`, and every `p` with `Vol(B_1(p)) ≥ ν` and
`Vol(B_8(p))/V(n, −δ′, 8) − Vol(B_16(p))/V(n, −δ′, 16) < δ`, there is a metric space `Z` with
`diam Z ≤ π` and `d_GH((B_1(p), p), (B_1(z*), z*)) ≤ ε`, `z*` the tip of `C(Z)`. At `δ′ = δ` this
is Theorem 18.7. -/
theorem almost_metric_cone_uniform (n : ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ δ' : ℝ, 0 ≤ δ' → δ' ≤ δ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ')) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal 8))).toReal / volModel n (-δ') 8 -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ') 16 < δ →
        ∃ (Z : Type u) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
          pghEDist (EBall p 1) (EBall (tip : MetricCone Z) 1) (EBall.center p one_pos)
            (EBall.center _ one_pos) ≤ ENNReal.ofReal ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: `B_1(p) = {p}` and `C(∅)` is a point (every metric cone has a tip)
    refine ⟨1, one_pos, fun δ' _ _ M _ _ _ _ _ _ _ _ _ μ _ _ p _ _ ↦ ?_⟩
    refine ⟨ULift.{u} Empty, inferInstance, by
      rw [Metric.ediam_subsingleton Set.subsingleton_of_subsingleton]; exact bot_le,
      le_of_eq_of_le ?_ bot_le⟩
    have hsub : ∀ a b : EBall p 1, a = b := fun a b ↦ by
      have ha : edist p a.1 ≠ ⊤ := ne_top_of_lt (mem_eball'.1 a.2)
      have hb : edist p b.1 ≠ ⊤ := ne_top_of_lt (mem_eball'.1 b.2)
      have := eq_of_edist_ne_top_of_dim_zero ha
      have := eq_of_edist_ne_top_of_dim_zero hb
      exact Subtype.ext (by simp_all)
    have hsub' : ∀ a b : EBall (tip : MetricCone (ULift.{u} Empty)) 1, a = b := fun a b ↦
      Subtype.ext ((eq_tip_of_isEmpty a.1).trans (eq_tip_of_isEmpty b.1).symm)
    let e : EBall p 1 ≃ᵢ EBall (tip : MetricCone (ULift.{u} Empty)) 1 :=
      { toFun := fun _ ↦ EBall.center _ one_pos
        invFun := fun _ ↦ EBall.center p one_pos
        left_inv := fun a ↦ hsub _ _
        right_inv := fun b ↦ hsub' _ _
        isometry_toFun := fun a b ↦ by rw [hsub a b, edist_self, edist_self] }
    have := pghEDist_congr e (IsometryEquiv.refl (EBall (tip : MetricCone (ULift.{u} Empty)) 1))
      (EBall.center p one_pos)
      (EBall.center _ one_pos)
    exact this.symm.trans
      (pghEDist_self (EBall.center (tip : MetricCone (ULift.{u} Empty)) one_pos))
  by_contra hcon
  push Not at hcon
  choose δ' hδ'0 hδ' M i1 i2 i3 i4 i5 i6 i7 i8 i9 μ hμ hRic p hν1 h2 hfar using
    fun k : ℕ ↦ hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have hδ : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i, Z, _, hdiam, hlt⟩ := exists_cone_of_seq hn hε hν μ _ δ' hδ
    (fun k ↦ by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    hδ'0 hδ' hμ hRic p hν1 h2
  exact absurd (hfar i Z inferInstance hdiam) (not_lt.2 hlt.le)

/-- **Theorem 18.7** (lecture notes, p. 121), as printed: for every `n`, `ε > 0`, `ν > 0` there is
`δ > 0` such that for every complete Riemannian `n`-manifold `M` with Riemannian volume `μ`,
`Ric ≥ −(n − 1)δ` (#0), and every `p` with `Vol(B_1(p)) ≥ ν` (#1) and
`Vol(B_8(p))/V(n, −δ, 8) − Vol(B_16(p))/V(n, −δ, 16) < δ` (#2), there is a metric space `Z` with
`diam Z ≤ π` such that `d_GH((B_1(p), p), (B_1(z*), z*)) ≤ ε`, `z*` the tip of `C(Z)`. -/
theorem almost_metric_cone_diam (n : ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal 8))).toReal / volModel n (-δ) 8 -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ∃ (Z : Type u) (_ : MetricSpace Z), Metric.ediam (univ : Set Z) ≤ ENNReal.ofReal π ∧
          pghEDist (EBall p 1) (EBall (tip : MetricCone Z) 1) (EBall.center p one_pos)
            (EBall.center _ one_pos) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := almost_metric_cone_uniform.{u} n hε hν
  exact ⟨δ, hδ, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 h2 ↦
    h δ hδ.le le_rfl M μ hμ hRic p hν1 h2⟩

/-- **Theorem 18.1** (Cheeger–Colding 1996; lecture notes, p. 119), as printed: for every `n`,
`ε > 0`, `ν > 0` there is `δ > 0` such that for every complete Riemannian `n`-manifold `M` with
Riemannian volume `μ`, `Ric ≥ −(n − 1)δ` (#0), and every `p` with `Vol(B_1(p)) ≥ ν` (#1) and
`Vol(B_δ(p))/V(n, −δ, δ) − Vol(B_16(p))/V(n, −δ, 16) < δ` (#2 of p. 119), there is a metric
space `Z` with `d_GH((B_1(p), p), (B_1(z*), z*)) ≤ ε`, `z*` the tip of `C(Z)`. (Proved from the
uniform Theorem 18.7 with `δ′ = δ ≤ 8` and Bishop–Gromov; the printed 18.7 alone does not
suffice because its hypotheses are not monotone in `δ`.) -/
theorem almost_metric_cone (n : ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M, ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ∃ (Z : Type u) (_ : MetricSpace Z),
          pghEDist (EBall p 1) (EBall (tip : MetricCone Z) 1) (EBall.center p one_pos)
            (EBall.center _ one_pos) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := almost_metric_cone_uniform.{u} n hε hν
  have hδ8 : 0 < min δ 8 := lt_min hδ (by norm_num)
  refine ⟨min δ 8, hδ8, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic p hν1 h2 ↦ ?_⟩
  have h8 := pinching_eight_of_pinching hδ8 (min_le_right _ _) hRic hμ p h2
  obtain ⟨Z, _, -, hZ⟩ := h (min δ 8) hδ8.le (min_le_left _ _) M μ hμ hRic p hν1
    (h8.trans_le (min_le_left _ _))
  exact ⟨Z, inferInstance, hZ⟩

end RicciGeometry
