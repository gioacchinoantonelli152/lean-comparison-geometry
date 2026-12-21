module

public import RicciGeometry.Splitting.Lemma173
public import RicciGeometry.Cone.ConeLimitManifold
public import IntermediateCurvature.Geometry.Nets

/-!
# Lemmas 17.2 and 17.3 on the pointed component (proof of Theorem 17.1)

The metric forms, on the pointed component `PointedComponent n p`, of the facts
used along the contradiction sequence of Theorem 17.1, for a splitting map `u` with
`U(q) = (u_1(q), …, u_k(q)) ∈ ℝᵏ`:

* `IsSplittingMap.coord` — each coordinate of a `(k, ε)`-splitting map is a `(1, ε)`-splitting
  map;
* `norm_splitU_sub_le` — `U` is `k(1 + δ)`-Lipschitz on `B_8(p)` (gradient bound on `B_16(p)`,
  on the component of `p`);
* `pyth_pc`, `pythi_pc`, `surj_pc` — Lemma 17.2 (for `u` and for each coordinate) and Lemma 17.3
  on the pointed component.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclidean171 (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

universe u

section Coord

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] {μ : Measure M} {k : ℕ} {ε r : ℝ} {p : M} {u : Fin k → M → ℝ}

/-- Each coordinate of a `(k, ε)`-splitting map is a `(1, ε)`-splitting map. -/
theorem IsSplittingMap.coord (h : IsSplittingMap n μ k ε r p u) (i : Fin k) :
    IsSplittingMap n μ 1 ε r p (fun _ ↦ u i) := by
  refine ⟨fun _ ↦ h.smooth i, fun _ y hy ↦ h.harmonic i hy, fun _ y hy ↦ h.norm_rgrad_le i hy,
    fun a b ↦ ?_, fun _ ↦ h.lintegral_hess_le i⟩
  have hab : a = b := Subsingleton.elim a b
  subst hab
  simpa using h.lintegral_gram_le i i

end Coord

theorem norm_toLp_one_sub (s t : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ s) : 𝔼 1) - WithLp.toLp 2 (fun _ : Fin 1 ↦ t)‖ = |s - t| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

section Component

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- `U(q) = (u_1(q), …, u_k(q))` on the pointed component. -/
def splitU {k : ℕ} (p : M) (u : Fin k → M → ℝ) (q : PointedComponent n p) : 𝔼 k :=
  WithLp.toLp 2 (fun i ↦ u i (pcVal q))

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
theorem pcVal_mem_eball {p : M} {q : PointedComponent n p} {r : ℝ}
    (h : dist (PointedComponent.base n p) q < r) : pcVal q ∈ eball p (ENNReal.ofReal r) := by
  rw [dist_pc, pcVal_base] at h
  rw [mem_eball']
  exact (ENNReal.lt_ofReal_iff_toReal_lt (edist_pc_ne_top (PointedComponent.base n p) q)).2 h

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem dist_base_toPC_lt {p y : M} {r : ℝ} (hy : y ∈ eball p (ENNReal.ofReal r)) :
    dist (PointedComponent.base n p) (toPC (n := n) (ne_top_of_lt (mem_eball'.1 hy))) < r := by
  rw [dist_pc, pcVal_base, pcVal_toPC]
  have h := mem_eball'.1 hy
  exact (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt h)).1 h

variable [MeasurableSpace M] [BorelSpace M]

/-- **`U` is Lipschitz on `B_8(p)`** (gradient bound `|∇u_i| ≤ 1 + δ` on `B_16(p)`, on the
component of `p`). -/
theorem norm_splitU_sub_le {μ : Measure M} {k : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) {p : M}
    {u : Fin k → M → ℝ} (hu : IsSplittingMap n μ k δ 16 p u) (a b : PointedComponent n p)
    (ha : dist (PointedComponent.base n p) a < 8) (hb : dist (PointedComponent.base n p) b < 8) :
    ‖splitU p u a - splitU p u b‖ ≤ k * (1 + δ) * dist a b := by
  have hC := hu.component
  set C := componentOpens (𝔼 n) p
  set p' : C := ⟨p, mem_componentOpens _ p⟩
  set K : ℝ≥0 := ⟨1 + δ, by linarith⟩
  have hcoord : ∀ i, |u i (pcVal a) - u i (pcVal b)| ≤ (1 + δ) * dist a b := by
    intro i
    have hlip : LipschitzOnWith K (fun y : C ↦ u i y) (eball p' (ENNReal.ofReal 8)) := by
      refine lipschitzOnWith_of_norm_rgrad_le_on_eball (E := 𝔼 n) (M := C) ?_ ?_
      · rw [show (2 : ℝ) * 8 = 16 by norm_num]
        exact (hC.smooth i).of_le (by norm_num)
      · intro y hy
        rw [show (2 : ℝ) * 8 = 16 by norm_num] at hy
        exact hC.norm_rgrad_le i hy
    have ha' : (ofMetricOf a : C) ∈ eball p' (ENNReal.ofReal 8) := pcVal_mem_eball ha
    have hb' : (ofMetricOf b : C) ∈ eball p' (ENNReal.ofReal 8) := pcVal_mem_eball hb
    have h := hlip ha' hb'
    have hfin : edist (ofMetricOf a : C) (ofMetricOf b) ≠ ⊤ := edist_pc_ne_top a b
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) h
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      Real.dist_eq] at h2
    exact h2
  have hsum := norm_euclidean_le_sum_abs (splitU p u a - splitU p u b)
  refine hsum.trans ?_
  calc ∑ i, |(splitU p u a - splitU p u b) i| = ∑ i, |u i (pcVal a) - u i (pcVal b)| := by
        simp [splitU]
    _ ≤ ∑ _i : Fin k, (1 + δ) * dist a b := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = k * (1 + δ) * dist a b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Component

/-- **Lemma 17.2 on the pointed component.** -/
theorem pyth_pc (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-((n : ℝ) - 1)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k θ 16 p u →
        ∀ a c e : PointedComponent n p, dist (PointedComponent.base n p) a < 2 →
          dist (PointedComponent.base n p) c < 2 → dist (PointedComponent.base n p) e < 2 →
          ‖splitU p u a - splitU p u c‖ ≤ θ →
          |‖splitU p u c - splitU p u e‖ - dist c e| ≤ θ →
          |dist a c ^ 2 + dist c e ^ 2 - dist a e ^ 2| ≤ η := by
  obtain ⟨θ, hθ, H⟩ := lemma_17_2.{u} n hη
  exact ⟨θ, hθ, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic k p u hu a c e ha hc he h1 h2 ↦
    H M μ hμ hRic k p u hu _ (pcVal_mem_eball ha) _ (pcVal_mem_eball hc) _ (pcVal_mem_eball he)
      h1 h2⟩

/-- **Lemma 17.2 for one coordinate, on the pointed component.** -/
theorem pythi_pc (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-((n : ℝ) - 1)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k θ 16 p u →
        ∀ i : Fin k, ∀ a c e : PointedComponent n p, dist (PointedComponent.base n p) a < 2 →
          dist (PointedComponent.base n p) c < 2 → dist (PointedComponent.base n p) e < 2 →
          |splitU p u a i - splitU p u c i| ≤ θ →
          |(|splitU p u c i - splitU p u e i| - dist c e)| ≤ θ →
          |dist a c ^ 2 + dist c e ^ 2 - dist a e ^ 2| ≤ η := by
  obtain ⟨θ, hθ, H⟩ := lemma_17_2.{u} n hη
  refine ⟨θ, hθ, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic k p u hu i a c e ha hc he h1 h2 ↦ ?_⟩
  refine H M μ hμ hRic 1 p (fun _ ↦ u i) (hu.coord i) _ (pcVal_mem_eball ha) _
    (pcVal_mem_eball hc) _ (pcVal_mem_eball he) ?_ ?_
  · rw [norm_toLp_one_sub]; exact h1
  · rw [norm_toLp_one_sub]; exact h2

/-- **Lemma 17.3 on the pointed component.** -/
theorem surj_pc (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-((n : ℝ) - 1)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k θ 16 p u →
        ∀ a : PointedComponent n p, dist (PointedComponent.base n p) a < 2 →
        ∀ v : 𝔼 k, ‖v - splitU p u a‖ ≤ 4 →
          ∃ b : PointedComponent n p, dist (PointedComponent.base n p) b < 8 ∧
            |‖splitU p u a - splitU p u b‖ - dist a b| ≤ η ∧ ‖splitU p u b - v‖ ≤ η := by
  obtain ⟨θ, hθ, H⟩ := lemma_17_3.{u} n hη
  refine ⟨θ, hθ, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic k p u hu a ha v hv ↦ ?_⟩
  obtain ⟨y, hy, h1, h2⟩ := H M μ hμ hRic k p u hu _ (pcVal_mem_eball ha) v hv
  exact ⟨toPC (n := n) (ne_top_of_lt (mem_eball'.1 hy)), dist_base_toPC_lt hy, h1, h2⟩

end RicciGeometry
