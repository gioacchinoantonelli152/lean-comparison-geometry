module

public import RicciGeometry.Cone.AlmostConeUniform
public import RicciGeometry.Cone.AlmostConeColding
public import RicciGeometry.Cone.ConeLimit
public import RicciGeometry.GromovHausdorff.Precompactness

/-!
# Lemma 18.10 and (37) on pointed components of manifolds (lecture notes, §18.6)

Bridges between the manifold statements of Lemma 18.10 and (37) (uniform versions;
`RicciGeometry/Cone/AlmostConeUniform.lean`, `AlmostConeColding.lean`) and the metric hypotheses
of the limit argument (`RicciGeometry/Cone/ConeLimit.lean`), for the pointed components
`PointedComponent n p` of a sequence of manifolds with `δ_i → 0`:

* `eballIsometryEquiv` / `pghEDist_eball_pointedComponent` — the open ball `B_r(p)` of `M` and
  the open ball of its component are isometric (pointed GH distance `0`);
* `h1810_of_seq`, `h37_of_seq` — the hypotheses of `isConeLimitData_of_pointedGHCloseConverges`
  for a sequence satisfying the uniform hypotheses with thresholds `δ_i → 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclideanCLM (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

section Component

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]

/-- The point of `M` underlying a point of the pointed component. -/
def pcVal {p : M} (q : PointedComponent n p) : M :=
  ((ofMetricOf q : componentOpens (𝔼 n) p) : M)

theorem edist_pc {p : M} (q q' : PointedComponent n p) :
    edist q q' = edist (pcVal q) (pcVal q') := rfl

theorem dist_pc {p : M} (q q' : PointedComponent n p) :
    dist q q' = (edist (pcVal q) (pcVal q')).toReal := rfl

theorem edist_pc_ne_top {p : M} (q q' : PointedComponent n p) :
    edist (pcVal q) (pcVal q') ≠ ⊤ := edist_ne_top q q'

@[simp] theorem pcVal_base (p : M) : pcVal (PointedComponent.base n p) = p := rfl

theorem pcVal_mem_annulus {p : M} {q : PointedComponent n p} {ε : ℝ}
    (h1 : ε < dist (PointedComponent.base n p) q) (h2 : dist (PointedComponent.base n p) q < 1) :
    pcVal q ∈ annulus p ε 1 := by
  rw [dist_pc, pcVal_base] at h1 h2
  have hne : edist p (pcVal q) ≠ ⊤ := edist_pc_ne_top (PointedComponent.base n p) q
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [mem_eball']
    exact (ENNReal.lt_ofReal_iff_toReal_lt hne).2 h2
  · rw [mem_eball'] at h
    have := (ENNReal.lt_ofReal_iff_toReal_lt hne).1 h
    linarith

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- A point of `M` at finite distance from `p`, as a point of the component of `p`. -/
def toPC {p x : M} (hx : edist p x ≠ ⊤) : PointedComponent n p :=
  toMetricOf ⟨x, mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 n)) hx⟩

@[simp] theorem pcVal_toPC {p x : M} (hx : edist p x ≠ ⊤) : pcVal (toPC (n := n) hx) = x := rfl

/-- The open ball `B_r(p)` of `M` is isometric to the open ball of the component of `p`. -/
def eballIsometryEquiv (p : M) (r : ℝ) : EBall p r ≃ᵢ EBall (PointedComponent.base n p) r where
  toFun a := ⟨toPC (ne_top_of_lt (mem_eball'.1 a.2)), a.2⟩
  invFun b := ⟨pcVal b.1, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := fun _ _ ↦ rfl

/-- The pointed GH distance of `B_1(p) ⊂ M` and the unit ball of the component of `p` is `0`. -/
theorem pghEDist_eball_pointedComponent (p : M) :
    pghEDist (EBall p 1) (EBall (PointedComponent.base n p) 1) (EBall.center p one_pos)
      (EBall.center _ one_pos) = 0 := by
  have := pghEDist_congr (eballIsometryEquiv (n := n) p 1)
    (IsometryEquiv.refl (EBall (PointedComponent.base n p) 1)) (EBall.center p one_pos)
    (EBall.center _ one_pos)
  exact this.symm.trans (pghEDist_self _)

end Component

/-- `cosAngle` in terms of the expression of Lemma 18.10. -/
theorem cosAngle_eq_neg {s t d : ℝ} :
    (s ^ 2 + t ^ 2 - d ^ 2) / (2 * s * t) = -((d ^ 2 - s ^ 2 - t ^ 2) / (2 * t * s)) := by
  ring

section Sequence

variable {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
  [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
  [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {μ : ∀ i, Measure (M i)} {δ δ' : ℕ → ℝ} {ν : ℝ} {p : ∀ i, M i}

/-- **Lemma 18.10 along the sequence**, in the form used by the limit argument. -/
theorem h1810_of_seq (hν : 0 < ν) (hδ : Tendsto δ atTop (𝓝 0)) (hδ'0 : ∀ i, 0 ≤ δ' i)
    (hδ' : ∀ i, δ' i ≤ δ i) (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (-(((n : ℝ) - 1) * δ' i)))
    (hν1 : ∀ i, ν ≤ (μ i (eball (p i) (ENNReal.ofReal 1))).toReal)
    (h2 : ∀ i, (μ i (eball (p i) (ENNReal.ofReal 8))).toReal / volModel n (-δ' i) 8 -
      (μ i (eball (p i) (ENNReal.ofReal 16))).toReal / volModel n (-δ' i) 16 < δ i) :
    ∀ τ > 0, ∀ ε > 0, ∃ η > 0, ∀ᶠ i in atTop, ∀ a b c : PointedComponent n (p i),
      ε < dist (PointedComponent.base n (p i)) a → dist (PointedComponent.base n (p i)) a < 1 →
      ε < dist (PointedComponent.base n (p i)) b → dist (PointedComponent.base n (p i)) b < 1 →
      ε < dist (PointedComponent.base n (p i)) c → dist (PointedComponent.base n (p i)) c < 1 →
      |dist (PointedComponent.base n (p i)) c -
        (dist (PointedComponent.base n (p i)) a + dist a c)| < η →
      |cosAngle (PointedComponent.base n (p i)) b a -
        cosAngle (PointedComponent.base n (p i)) b c| ≤ τ := by
  intro τ hτ ε hε
  obtain ⟨δ₀, hδ₀, H⟩ := lemma_18_10_uniform.{u} n hν hε hτ
  refine ⟨δ₀, hδ₀, ?_⟩
  filter_upwards [hδ.eventually (ge_mem_nhds hδ₀)] with i hi a b c ha1 ha2 hb1 hb2 hc1 hc2 hal
  have key := H δ₀ hδ₀ le_rfl (δ' i) (hδ'0 i) ((hδ' i).trans hi) (M i) (μ i) (hμ i) (hRic i)
    (p i) ((h2 i).trans_le hi) (hν1 i) (pcVal b) (pcVal_mem_annulus hb1 hb2) (pcVal a)
    (pcVal_mem_annulus ha1 ha2) (pcVal c) (pcVal_mem_annulus hc1 hc2)
    (by simpa only [dist_pc, pcVal_base] using hal)
  unfold cosAngle
  simp only [dist_pc, pcVal_base]
  rw [cosAngle_eq_neg, cosAngle_eq_neg, neg_sub_neg, abs_sub_comm]
  rw [edist_comm (pcVal b) (p i), edist_comm (pcVal a) (p i), edist_comm (pcVal c) (p i)] at key
  exact key

/-- **(37) along the sequence**, in the form used by the limit argument. -/
theorem h37_of_seq (hν : 0 < ν) (hδ : Tendsto δ atTop (𝓝 0)) (hδ'0 : ∀ i, 0 ≤ δ' i)
    (hδ' : ∀ i, δ' i ≤ δ i) (hμ : ∀ i, IsRiemannianVolume n (M i) (μ i))
    (hRic : ∀ i, RicciGE n (M i) (-(((n : ℝ) - 1) * δ' i)))
    (hν1 : ∀ i, ν ≤ (μ i (eball (p i) (ENNReal.ofReal 1))).toReal)
    (h2 : ∀ i, (μ i (eball (p i) (ENNReal.ofReal 8))).toReal / volModel n (-δ' i) 8 -
      (μ i (eball (p i) (ENNReal.ofReal 16))).toReal / volModel n (-δ' i) 16 < δ i) :
    ∀ τ > 0, ∀ ε > 0, ∀ᶠ i in atTop, ∀ a : PointedComponent n (p i),
      ε < dist (PointedComponent.base n (p i)) a → dist (PointedComponent.base n (p i)) a < 1 →
      ∃ w : PointedComponent n (p i),
        |dist (PointedComponent.base n (p i)) a + dist a w -
            dist (PointedComponent.base n (p i)) w| +
          |dist a w - (1 - dist (PointedComponent.base n (p i)) a)| < τ := by
  intro τ hτ ε hε
  obtain ⟨δ₀, hδ₀, H⟩ := colding_37_uniform.{u} n hν hε (lt_min hτ one_pos)
  filter_upwards [hδ.eventually (ge_mem_nhds hδ₀)] with i hi a ha1 ha2
  obtain ⟨y, hy⟩ := H δ₀ hδ₀ le_rfl (δ' i) (hδ'0 i) ((hδ' i).trans hi) (M i) (μ i) (hμ i)
    (hRic i) (p i) ((h2 i).trans_le hi) (hν1 i) (pcVal a) (pcVal_mem_annulus ha1 ha2)
  have hpa : edist (p i) (pcVal a) ≠ ⊤ := edist_pc_ne_top (PointedComponent.base n (p i)) a
  by_cases hpy : edist (p i) y = ⊤
  · exfalso
    have hay : edist (pcVal a) y = ⊤ := by
      by_contra hne
      exact (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hpa, hne⟩)
        (edist_triangle (p i) (pcVal a) y)) hpy
    rw [hpy, hay, ENNReal.toReal_top] at hy
    have h0 : 0 ≤ (edist (p i) (pcVal a)).toReal := ENNReal.toReal_nonneg
    have h1 : (edist (p i) (pcVal a)).toReal < 1 := by
      simpa only [dist_pc, pcVal_base] using ha2
    rw [add_zero, sub_zero, abs_of_nonneg h0, zero_sub, abs_neg, abs_of_pos (by linarith)] at hy
    linarith [min_le_right τ 1]
  refine ⟨toPC (n := n) hpy, ?_⟩
  simp only [dist_pc, pcVal_base, pcVal_toPC]
  exact hy.trans_le (min_le_left _ _)

end Sequence

end RicciGeometry
