module

public import RicciGeometry.Topology.CoveringInput
public import RicciGeometry.Analysis.AreaFormula
public import RicciGeometry.Analysis.Poincare
public import RicciGeometry.Measure.SmallBalls

/-!
# Volume lower bound at a good point, CONDITIONAL on the covering lemma

Proof route, steps 3–4 (degree argument after
Wang–Zhu, Lemma 4.11, and the area inequality). Let `M` be a complete Riemannian `n`-manifold with
Riemannian volume `μ`, and `u : M → ℝⁿ` smooth on `B_T(x)`, `0 < t < T`. Suppose that `x` is a
**good point** of `u` at scale `t`:

* `Du(x)` is surjective (so `u(x)` is a regular value once its fibre is `{x}`);
* `|u(y) − u(x)| ≥ c · d(x, y)` for every `y ∈ B̄_t(x)` (so the fibre of `u(x)` in `B_t(x)` is
  `{x}` and `u(∂B_t(x))` misses `B_{ct}(u(x))`);
* `|∇u_i| ≤ L` on `B_t(x)` for every `i`.

Then, **assuming `CoveringLemmaInput`** (the mod-2 covering lemma, a theorem-shaped hypothesis),
`B_{ct}(u(x)) ⊆ u(B_t(x))`, hence by the area inequality
`Lⁿ(B_{ct}) ≤ Lⁿ · Vol(B_t(x))`:

* `ball_subset_image_of_goodPoint` (CONDITIONAL);
* **`volume_ball_le_of_goodPoint`** (CONDITIONAL) and its explicit form
  `unitBallVolume_mul_le_of_goodPoint`: `ω_n (ct)ⁿ ≤ Lⁿ Vol(B_t(x))` (`n ≥ 1`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- **Covering at a good point** (CONDITIONAL on `CoveringLemmaInput`): if `u` is smooth on
`B_T(x)`, `0 < t < T`, `Du(x)` is surjective and `|u(y) − u(x)| ≥ c d(x, y)` on `B̄_t(x)`, then
`B_{ct}(u(x)) ⊆ u(B_t(x))`. -/
theorem ball_subset_image_of_goodPoint (hcov : CoveringLemmaInput.{u}) {u : M → 𝔼 n} {x : M}
    {t T c : ℝ} (ht : 0 < t) (htT : t < T) (hc : 0 < c)
    (hs : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u (eball x (ENNReal.ofReal T)))
    (hreg : Function.Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x))
    (hsep : ∀ y ∈ closedEBall x (ENNReal.ofReal t), c * (edist x y).toReal ≤ ‖u y - u x‖) :
    ball (u x) (c * t) ⊆ u '' eball x (ENNReal.ofReal t) := by
  classical
  set U := eball x (ENNReal.ofReal t) with hU
  have hUo : IsOpen U := isOpen_eball
  have hcl : closure U ⊆ closedEBall x (ENNReal.ofReal t) :=
    closure_minimal eball_subset_closedEBall isClosed_closedEBall
  have hclT : closedEBall x (ENNReal.ofReal t) ⊆ eball x (ENNReal.ofReal T) := fun y hy ↦
    lt_of_le_of_lt hy (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le |>.2 htT)
  have hK : IsCompact (closedEBall x (ENNReal.ofReal t)) :=
    isCompact_closedEBall_of_complete n x ENNReal.ofReal_ne_top
  have hUc : IsCompact (closure U) := hK.of_isClosed_subset isClosed_closure hcl
  have hcont : ContinuousOn u (closure U) := (hs.continuousOn).mono (hcl.trans hclT)
  have hsU : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u U :=
    hs.mono (eball_subset_closedEBall.trans hclT)
  -- separation: points of `B̄_t(x)` other than `x` are not mapped to `u(x)`
  have hne : ∀ y ∈ closedEBall x (ENNReal.ofReal t), y ≠ x → u y ≠ u x := by
    intro y hy hyx hux
    have h1 := hsep y hy
    rw [hux, sub_self, norm_zero] at h1
    have hfin : edist x y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mem_closedEBall'.1 hy)
    have hpos : 0 < (edist x y).toReal :=
      ENNReal.toReal_pos (edist_pos.2 (Ne.symm hyx)).ne' hfin
    nlinarith
  have hfront : Disjoint (u '' frontier U) (ball (u x) (c * t)) := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hball
    have hyU : y ∉ U := by
      rw [hUo.frontier_eq] at hy
      exact hy.2
    have hycl : y ∈ closedEBall x (ENNReal.ofReal t) := hcl (frontier_subset_closure hy)
    have hge : ENNReal.ofReal t ≤ edist x y := by
      simpa [hU, mem_eball, edist_comm] using hyU
    have hfin : edist x y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mem_closedEBall'.1 hycl)
    have hdt : t ≤ (edist x y).toReal := by
      rw [← ENNReal.toReal_ofReal ht.le]
      exact ENNReal.toReal_mono hfin hge
    have h1 := hsep y hycl
    rw [mem_ball, dist_eq_norm] at hball
    nlinarith
  have hxU : x ∈ U := mem_eball_self (ENNReal.ofReal_pos.2 ht)
  have hfib : ∀ y ∈ U, u y = u x → y = x := by
    intro y hy hux
    by_contra hyx
    exact hne y (eball_subset_closedEBall hy) hyx hux
  have hregv : IsRegularValueOn U u (u x) := by
    intro y hy hux
    rw [hfib y hy hux]
    exact hreg
  have hcard : Nat.card (fiberOn U u (u x)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b ↦ ?_⟩, ⟨⟨x, hxU, rfl⟩⟩⟩
    obtain ⟨a, ha, hua⟩ := a
    obtain ⟨b, hb, hub⟩ := b
    have : a = b := (hfib a ha hua).trans (hfib b hb hub).symm
    subst this
    rfl
  exact hcov n M U u (u x) (u x) (c * t) hUo hUc hcont hsU hfront
    (mem_ball_self (mul_pos hc ht)) hregv (by rw [hcard]; exact odd_one)

variable [MeasurableSpace M] [BorelSpace M]

/-- **Volume lower bound at a good point** (CONDITIONAL on `CoveringLemmaInput`):
`Lⁿ(B_{ct}(u(x))) ≤ Lⁿ · Vol(B_t(x))` under the hypotheses of `ball_subset_image_of_goodPoint` and
`|∇u_i| ≤ L` on `B_t(x)`. -/
theorem volume_ball_le_of_goodPoint (hcov : CoveringLemmaInput.{u}) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {u : M → 𝔼 n} {x : M} {t T c L : ℝ} (ht : 0 < t)
    (htT : t < T) (hc : 0 < c) (hL0 : 0 ≤ L)
    (hs : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u (eball x (ENNReal.ofReal T)))
    (hreg : Function.Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x))
    (hsep : ∀ y ∈ closedEBall x (ENNReal.ofReal t), c * (edist x y).toReal ≤ ‖u y - u x‖)
    (hL : ∀ y ∈ eball x (ENNReal.ofReal t), ∀ i, ‖rgrad (E := 𝔼 n) (fun z ↦ u z i) y‖ ≤ L) :
    volume (ball (u x) (c * t)) ≤ ENNReal.ofReal (L ^ n) * μ (eball x (ENNReal.ofReal t)) := by
  have hsub := ball_subset_image_of_goodPoint hcov ht htT hc hs hreg hsep
  have htT' : ENNReal.ofReal t < ENNReal.ofReal T :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).2 htT
  have hdiff : ∀ y ∈ eball x (ENNReal.ofReal t),
      MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u y := by
    intro y hy
    have hyT : y ∈ eball x (ENNReal.ofReal T) := lt_trans hy htT'
    exact ((hs y hyT).contMDiffAt (isOpen_eball.mem_nhds hyT)).mdifferentiableAt
      (by simp)
  calc volume (ball (u x) (c * t)) ≤ volume (u '' eball x (ENNReal.ofReal t)) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (L ^ n) * μ (eball x (ENNReal.ofReal t)) :=
        volume_image_le_of_isCompact hμ isOpen_eball.measurableSet
          (isCompact_closedEBall_of_complete n x ENNReal.ofReal_ne_top) eball_subset_closedEBall
          hdiff hL0 hL

/-- **Explicit form** (CONDITIONAL on `CoveringLemmaInput`, `n ≥ 1`):
`ω_n (ct)ⁿ ≤ Lⁿ Vol(B_t(x))` at a good point. -/
theorem unitBallVolume_mul_le_of_goodPoint (hcov : CoveringLemmaInput.{u}) (hn : 0 < n)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) {u : M → 𝔼 n} {x : M} {t T c L : ℝ}
    (ht : 0 < t) (htT : t < T) (hc : 0 < c) (hL0 : 0 ≤ L)
    (hs : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ u (eball x (ENNReal.ofReal T)))
    (hreg : Function.Surjective (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) u x))
    (hsep : ∀ y ∈ closedEBall x (ENNReal.ofReal t), c * (edist x y).toReal ≤ ‖u y - u x‖)
    (hL : ∀ y ∈ eball x (ENNReal.ofReal t), ∀ i, ‖rgrad (E := 𝔼 n) (fun z ↦ u z i) y‖ ≤ L) :
    ENNReal.ofReal (unitBallVolume n * (c * t) ^ n) ≤
      ENNReal.ofReal (L ^ n) * μ (eball x (ENNReal.ofReal t)) := by
  rw [← volume_ball_eq_unitBallVolume hn (u x) (mul_pos hc ht).le]
  exact volume_ball_le_of_goodPoint hcov hμ ht htT hc hL0 hs hreg hsep hL

end RicciGeometry
