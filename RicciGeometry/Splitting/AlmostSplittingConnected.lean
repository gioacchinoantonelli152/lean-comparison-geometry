module

public import RicciGeometry.Splitting.AlmostSplittingGHClose
public import RicciGeometry.GromovHausdorff.PointedBridge
public import IntermediateCurvature.Paper.Split

/-!
# Theorem 16.1 for `n ≥ 2` and connected `M` (intermediate version)

Converts the closed-ball map conclusion of `RicciGeometry.exists_ghClose_of_almostLine` into the
pointed Gromov–Hausdorff distance of the open unit balls (`pghEDist`), with the
factor `X × ℝ` in the order of the notes (ℓ² product).

**Intermediate:** this version assumes `2 ≤ n` and `ConnectedSpace M`, which the lecture notes do not.
The full statement is `RicciGeometry.almost_splitting`.
-/

@[expose] public section

open Metric Bundle Set
open scoped Manifold ContDiff ENNReal

universe u v

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature

/-- An isometry equivalence `e` with `e a = b` restricts to an isometry `B_r(a) ≃ B_r(b)`. -/
def EBall.isometryEquiv {A : Type u} {B : Type v} [EMetricSpace A] [EMetricSpace B] (e : A ≃ᵢ B)
    {a : A} {b : B} (hab : e a = b) (r : ℝ) : EBall a r ≃ᵢ EBall b r where
  toFun x := ⟨e x.1, by
    have hx : edist x.1 a < ENNReal.ofReal r := x.2
    show edist (e x.1) b < ENNReal.ofReal r
    rw [← hab, e.edist_eq]; exact hx⟩
  invFun y := ⟨e.symm y.1, by
    have hy : edist y.1 b < ENNReal.ofReal r := y.2
    show edist (e.symm y.1) a < ENNReal.ofReal r
    rw [← e.symm_apply_apply a, e.symm.edist_eq, hab]; exact hy⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  isometry_toFun := fun x y => e.edist_eq x.1 y.1

theorem EBall.isometryEquiv_center {A : Type u} {B : Type v} [EMetricSpace A] [EMetricSpace B]
    (e : A ≃ᵢ B) {a : A} {b : B} (hab : e a = b) {r : ℝ} (hr : 0 < r) :
    EBall.isometryEquiv e hab r (EBall.center a hr) = EBall.center b hr :=
  Subtype.ext hab

/-- `MetricOf M` and `M` carry the same extended distance. -/
def metricOfIsometryEquiv (M : Type u) [EMetricSpace M] [ConnectedSpace M] : MetricOf M ≃ᵢ M where
  toFun := ofMetricOf
  invFun := toMetricOf
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := fun _ _ => rfl

/-- The ℓ² products `ℝ¹ × Y` and `Y × ℝ` are isometric by `(v, y) ↦ (y, v₀)`. -/
noncomputable def prodSwapReal (Y : Type u) [MetricSpace Y] :
    WithLp 2 ((𝔼 1) × Y) ≃ᵢ WithLp 2 (Y × ℝ) where
  toFun z := WithLp.toLp 2 (z.snd, z.fst 0)
  invFun w := WithLp.toLp 2 (EuclideanSpace.single 0 w.snd, w.fst)
  left_inv z := by
    obtain ⟨⟨v, y⟩⟩ := z
    have h : EuclideanSpace.single (0 : Fin 1) (v 0) = v := by
      ext i; fin_cases i; simp
    simp [WithLp.fst, WithLp.snd, h]
  right_inv w := by
    obtain ⟨⟨y, t⟩⟩ := w
    simp [WithLp.fst, WithLp.snd]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun z z' => ?_
    rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num),
      WithLp.prod_dist_eq_add (p := 2) (by norm_num)]
    have h1 : dist z.fst z'.fst = dist (z.fst 0) (z'.fst 0) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]
    simp only [WithLp.fst, WithLp.snd] at h1 ⊢
    rw [h1, add_comm]

/-- **Theorem 16.1, intermediate version (`n ≥ 2`, `M` connected).** -/
theorem almost_splitting_of_two_le_of_connected (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M],
        IntermediateCurvature.RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p qp qm : M,
          δ⁻¹ ≤ min (edist p qp).toReal (edist p qm).toReal →
          (edist p qp).toReal + (edist p qm).toReal - (edist qp qm).toReal ≤ δ →
          ∃ (X : Type u) (_ : MetricSpace X), ProperSpace X ∧ ∃ x : X,
            pghEDist (EBall p 1) (EBall (WithLp.toLp 2 (x, (0 : ℝ))) 1)
              (EBall.center p one_pos) (EBall.center _ one_pos) ≤ ENNReal.ofReal ε := by
  set θ : ℝ := min ε 1 / 10 with hθdef
  have hθ : 0 < θ := by have := lt_min hε one_pos; positivity
  have hθ1 : θ ≤ 1 := by have := min_le_right ε 1; rw [hθdef]; linarith
  have hθε : 10 * θ ≤ ε := by have := min_le_left ε 1; rw [hθdef]; linarith
  refine ⟨asDelta n θ, asDelta_pos hn hθ, ?_⟩
  intro M _ _ _ _ _ _ _ _ hRic p qp qm hpq hE
  have hp : (asDelta n θ)⁻¹ ≤ distFn p qp := hpq.trans (min_le_left _ _)
  have hm : (asDelta n θ)⁻¹ ≤ distFn p qm := hpq.trans (min_le_right _ _)
  have hE' : excessFn qp qm p ≤ asDelta n θ := by
    rw [excessFn_eq_distFn]
    simp only [distFn, edist_comm qp p, edist_comm qm p]
    exact hE
  obtain ⟨Y, instY, hprop, hgeo, y, f, hGH⟩ :=
    exists_ghClose_of_almostLine hn hθ (asDelta_pos hn hθ) le_rfl hRic hp hm hE'
  have hX : HasApproxSegments (MetricOf M) :=
    (isLengthSpace_metricOf 𝓘(ℝ, 𝔼 n) M).hasApproxSegments
  have hb := pghEDist_eball_le_of_ghClose hX (hasApproxSegments_withLp_of_isGeodesicSpace hgeo)
    one_pos hθ hθ1 hGH
  refine ⟨Y, instY, hprop, y, ?_⟩
  have e1 := EBall.isometryEquiv (metricOfIsometryEquiv M) (a := toMetricOf p) (b := p) rfl 1
  have e2 := EBall.isometryEquiv (prodSwapReal Y) (a := WithLp.toLp 2 ((0 : 𝔼 1), y))
    (b := WithLp.toLp 2 (y, (0 : ℝ))) (by simp [prodSwapReal]) 1
  rw [← EBall.isometryEquiv_center (metricOfIsometryEquiv M) (a := toMetricOf p) (b := p) rfl,
    ← EBall.isometryEquiv_center (prodSwapReal Y) (a := WithLp.toLp 2 ((0 : 𝔼 1), y))
      (b := WithLp.toLp 2 (y, (0 : ℝ))) (by simp [prodSwapReal]), pghEDist_congr]
  exact hb.trans (ENNReal.ofReal_le_ofReal hθε)

end RicciGeometry
