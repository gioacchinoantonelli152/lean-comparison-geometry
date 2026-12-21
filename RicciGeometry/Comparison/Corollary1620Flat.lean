module

public import RicciGeometry.Comparison.Corollary1619
public import RicciGeometry.Cone.RescaleManifold
public import RicciGeometry.Cone.VolumeConeBalls
public import RicciGeometry.Manifold.ComponentRiemannian
public import RicciGeometry.Manifold.OpenCurvature
public import RicciGeometry.Volume

/-!
# Corollary 16.19 on rescaled pointed components, without a volume measure

Supporting results for the proof of Corollary 16.20 (lecture notes, p. 100). Corollary 16.19 as
formalized (`corollary_16_19_core`) needs a Riemannian volume `μ`, which exists only on connected
manifolds (`exists_isRiemannianVolume`). Here it is restated for complete Riemannian manifolds that
need not be connected and carry no measure (the component of the centre is used), and then for the
rescaled pointed components `Rescaled ρ (PointedComponent n p)` of a manifold with `Ric ≥ −1`.

* `eballComponentEquiv` — the open ball `B_r(y)` of `M` is isometric to the open ball of the
  component of `p` (any `y` at finite distance from `p`);
* `corollary_16_19_core_all` — `corollary_16_19_core` for complete Riemannian manifolds, no `μ`,
  not necessarily connected;
* `eballRsEquiv` — the ball of `(PointedComponent n p, ρ⁻¹ d)` is isometric to the ball of the
  rescaled manifold `(M, ρ⁻² g)`;
* **`flat_rescaled_pc`** — if `(B_1(q), q)` of `(PointedComponent n p, ρ⁻¹ d)` is `δ`-close to the
  Euclidean unit ball (`n ρ² ≤ δ`, `Ric ≥ −1`), then every `B_s(z)`, `d(q, z) + s ≤ 1/2`, is
  `ε s`-close to the Euclidean `s`-ball.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanC20 (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

section Component

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- The open ball `B_r(y)` of `M` is isometric to the open ball of the component of `p`
(`y` at finite distance from `p`), by the identity on points. -/
def eballComponentEquiv (p y : M) (hy : edist p y ≠ ⊤) (r : ℝ) :
    EBall y r ≃ᵢ EBall (⟨y, mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 n)) hy⟩ :
      componentOpens (𝔼 n) p) r where
  toFun a := ⟨⟨a.1, mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 n))
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hy, ne_top_of_lt (Metric.mem_eball'.1 a.2)⟩)
      (edist_triangle p y a.1))⟩, a.2⟩
  invFun b := ⟨b.1.1, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

end Component

/-- **`corollary_16_19_core` without a volume measure and without connectedness.** -/
theorem corollary_16_19_core_all (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 16 ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M],
        RicciGE n M (-δ) →
        ∀ p : M, pghEDist (EBall p 1) (EBall (0 : 𝔼 n) 1) (EBall.center p one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        ∀ (x : M), edist p x ≠ ⊤ → (edist p x).toReal < 1 / 2 →
        ∀ (r : ℝ) (hr : 0 < r), (edist p x).toReal + r ≤ 1 / 2 + 10 * δ →
        pghEDist (EBall x r) (EBall (0 : 𝔼 n) r) (EBall.center x hr) (EBall.center 0 hr) <
          ENNReal.ofReal (ε * r) := by
  obtain ⟨δ, hδ, hδ16, H⟩ := corollary_16_19_core.{u} n hε
  refine ⟨δ, hδ, hδ16, ?_⟩
  intro M _ _ _ _ _ _ _ hRic p hp x hx hxlt r hr hreach
  letI : MeasurableSpace (componentOpens (𝔼 n) p) := borel _
  haveI : BorelSpace (componentOpens (𝔼 n) p) := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := componentOpens (𝔼 n) p)
  have hpp : edist p p ≠ ⊤ := by rw [edist_self]; exact ENNReal.zero_ne_top
  have e1 := pghEDist_congr (eballComponentEquiv (n := n) p p hpp 1)
    (IsometryEquiv.refl (EBall (0 : 𝔼 n) 1)) (EBall.center p one_pos) (EBall.center 0 one_pos)
  have e2 := pghEDist_congr (eballComponentEquiv (n := n) p x hx r)
    (IsometryEquiv.refl (EBall (0 : 𝔼 n) r)) (EBall.center x hr) (EBall.center 0 hr)
  have hp' := H (componentOpens (𝔼 n) p) μ hμ (ricciGE_restrict (componentOpens (𝔼 n) p) hRic)
    ⟨p, mem_componentOpens _ p⟩ (lt_of_eq_of_lt e1 hp)
  exact lt_of_eq_of_lt e2.symm (hp' ⟨x, mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 n)) hx⟩
    hx hxlt r hr hreach)

section Rescaled

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

theorem edist_ne_top_of_rescale {c : ℝ} [Fact (0 < c)] {x y : M}
    (h : edist (toRescale c x) (toRescale c y) ≠ ⊤) : edist x y ≠ ⊤ := by
  intro h'
  apply h
  rw [edist_toRescale, h', ENNReal.mul_top (Rescale.ofReal_ne_zero (c := c))]

/-- The point of `(PointedComponent n p, ρ⁻¹ d)` underlying a point `u` of `(M, ρ⁻² g)` at finite
distance from `p`. -/
def ofRs {p : M} {ρ : ℝ} (u : Rescale ρ⁻¹ M) (hu : edist p (ofRescale u) ≠ ⊤) :
    Rescaled ρ (PointedComponent n p) :=
  toRescaled ρ (toPC (n := n) hu)

theorem rsVal_ofRs {p : M} {ρ : ℝ} (u : Rescale ρ⁻¹ M) (hu : edist p (ofRescale u) ≠ ⊤) :
    rsVal (ofRs (n := n) u hu) = u := rfl

theorem ofRs_rsVal {p : M} {ρ : ℝ} (a : Rescaled ρ (PointedComponent n p))
    (hu : edist p (ofRescale (rsVal a)) ≠ ⊤) : ofRs (n := n) (rsVal a) hu = a := rfl

theorem edist_eq_rsVal {p : M} {ρ : ℝ} [Fact (0 < ρ⁻¹)] (hρ : 0 < ρ)
    (a b : Rescaled ρ (PointedComponent n p)) : edist a b = edist (rsVal a) (rsVal b) := by
  rw [edist_dist, dist_rsVal hρ, ENNReal.ofReal_toReal (edist_rsVal_ne_top a b)]

theorem edist_ofRescale_ne_top_of_mem {p : M} {ρ : ℝ} [Fact (0 < ρ⁻¹)]
    (z : Rescaled ρ (PointedComponent n p)) {s : ℝ} (u : EBall (rsVal z) s) :
    edist p (ofRescale u.1) ≠ ⊤ := by
  have h1 : edist (ofRescale (rsVal z)) (ofRescale u.1) ≠ ⊤ :=
    edist_ne_top_of_rescale (c := ρ⁻¹) (ne_top_of_lt (Metric.mem_eball'.1 u.2))
  have h2 : edist p (ofRescale (rsVal z)) ≠ ⊤ :=
    edist_pc_ne_top (PointedComponent.base n p) (ofRescaled z)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h2, h1⟩) (edist_triangle _ _ _)

/-- The point of the ball `B_s(z)` of `(PointedComponent n p, ρ⁻¹ d)` underlying a point of the ball
`B_s(rsVal z)` of `(M, ρ⁻² g)`. -/
def ofRsBall {p : M} {ρ : ℝ} [Fact (0 < ρ⁻¹)] (hρ : 0 < ρ)
    (z : Rescaled ρ (PointedComponent n p)) (s : ℝ) (u : EBall (rsVal z) s) : EBall z s :=
  ⟨ofRs u.1 (edist_ofRescale_ne_top_of_mem z u), by
    rw [Metric.mem_eball', edist_eq_rsVal hρ, rsVal_ofRs]
    exact Metric.mem_eball'.1 u.2⟩

theorem edist_ofRsBall {p : M} {ρ : ℝ} [Fact (0 < ρ⁻¹)] (hρ : 0 < ρ)
    (z : Rescaled ρ (PointedComponent n p)) (s : ℝ) (u v : EBall (rsVal z) s) :
    edist (ofRsBall (n := n) hρ z s u).1 (ofRsBall (n := n) hρ z s v).1 = edist u.1 v.1 :=
  edist_eq_rsVal hρ _ _

/-- The open ball `B_s(z)` of `(PointedComponent n p, ρ⁻¹ d)` is isometric to the open ball
`B_s(rsVal z)` of the rescaled manifold `(M, ρ⁻² g)` (identity on points). -/
def eballRsEquiv {p : M} {ρ : ℝ} [Fact (0 < ρ⁻¹)] (hρ : 0 < ρ)
    (z : Rescaled ρ (PointedComponent n p)) (s : ℝ) : EBall (rsVal z) s ≃ᵢ EBall z s where
  toFun u := ofRsBall hρ z s u
  invFun a := ⟨rsVal a.1, by
    rw [Metric.mem_eball', ← edist_eq_rsVal hρ]
    exact Metric.mem_eball'.1 a.2⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext rfl
  isometry_toFun u v := edist_ofRsBall hρ z s u v

end Rescaled

/-- **Corollary 16.19 on a rescaled pointed component.** For every `n ≥ 1` and `ε > 0` there is
`δ > 0` such that: if `M` is a complete Riemannian `n`-manifold (not necessarily connected) with
`Ric ≥ −1`, `ρ > 0` with `n ρ² ≤ δ`, `q` a point of the component of `p`, and the unit ball of
`(PointedComponent n p, ρ⁻¹ d)` about `q` is `δ`-close to the Euclidean unit ball, then every ball
`B_s(z)` of `(PointedComponent n p, ρ⁻¹ d)` with `d(q, z) + s ≤ 1/2` is `ε s`-close to the
Euclidean `s`-ball. -/
theorem flat_rescaled_pc (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M],
        RicciGE n M (-1) → ∀ p : M, ∀ ρ : ℝ, 0 < ρ → (n : ℝ) * ρ ^ 2 ≤ δ →
        ∀ q : PointedComponent n p,
          pghEDist (EBall (toRescaled ρ q) 1) (EBall (0 : 𝔼 n) 1) (EBall.center _ one_pos)
            (EBall.center 0 one_pos) < ENNReal.ofReal δ →
        ∀ (z : Rescaled ρ (PointedComponent n p)) (s : ℝ) (hs : 0 < s),
          dist (toRescaled ρ q) z + s ≤ 1 / 2 →
          pghEDist (EBall z s) (EBall (0 : 𝔼 n) s) (EBall.center z hs) (EBall.center 0 hs) <
            ENNReal.ofReal (ε * s) := by
  obtain ⟨δ, hδ, hδ16, H⟩ := corollary_16_19_core_all.{u} n hε
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ _ hRic p ρ hρ hρδ q hq z s hs hzs
  haveI : Fact (0 < ρ⁻¹) := ⟨inv_pos.2 hρ⟩
  have hR1 := ricciGE_rescale_sq (s := ρ) (ricciGE_normalize hn hRic)
  have hle : -δ ≤ -(((n : ℝ) - 1) * ρ ^ 2) := by
    have : (n : ℝ) ≥ 1 := by exact_mod_cast hn
    nlinarith [sq_nonneg ρ]
  have hR2 : RicciGE n (Rescale ρ⁻¹ M) (-δ) := fun x e v ↦
    le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hR1 x e v)
  have e1 := pghEDist_congr (eballRsEquiv (n := n) hρ (toRescaled ρ q) 1)
    (IsometryEquiv.refl (EBall (0 : 𝔼 n) 1)) (EBall.center (rsVal (toRescaled ρ q)) one_pos)
    (EBall.center 0 one_pos)
  have hunit := lt_of_eq_of_lt e1.symm hq
  have hfin := edist_rsVal_ne_top (n := n) (p := p) (s := ρ) (toRescaled ρ q) z
  have hd := dist_rsVal (n := n) (p := p) hρ (toRescaled ρ q) z
  have hlt : (edist (rsVal (toRescaled ρ q)) (rsVal z)).toReal < 1 / 2 := by
    rw [← hd]; linarith
  have key := H (Rescale ρ⁻¹ M) hR2 (rsVal (toRescaled ρ q)) hunit (rsVal z) hfin hlt s hs
    (by rw [← hd]; linarith)
  have e2 := pghEDist_congr (eballRsEquiv (n := n) hρ z s)
    (IsometryEquiv.refl (EBall (0 : 𝔼 n) s)) (EBall.center (rsVal z) hs) (EBall.center 0 hs)
  exact lt_of_eq_of_lt e2 key

end RicciGeometry
