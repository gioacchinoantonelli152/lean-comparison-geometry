module

public import RicciGeometry.HodgeAnalysis.WeitzSmoothCurv
public import RicciGeometry.HodgeAnalysis.WeitzSmoothAlg

/-!
# Smoothness of the Weitzenböck coefficient in the chart weak system

A `q`-form `β` has *smooth frame components* (`WsmSm`) if for every tuple `t : Fin q → Fin n` the
function `y ↦ β(Ψ y)(e_{t_1}(Ψ y), …, e_{t_q}(Ψ y))` is `C^∞` on the chart target (`e` the orthonormal
chart frame).  The operations `ι_{e_j}`, `e^i ∧ ·` and `R(e_j, e_i)·` preserve this property
(`wsmSm_interior`, `wsmSm_wedge`, `wsmSm_curvAct`), hence so does `weitz` (`wsmSm_weitz`), and the
coefficients `r_{JK}` are `C^∞` (`contDiffOn_chartCoefr`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory IntermediateCurvature
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

section Sm

variable (x₀ : M)

/-- The component of a form on a frame tuple. -/
def wsmEv {q : ℕ} (β : Form (𝔼 n) M q) (t : Fin q → Fin n) (z : M) : ℝ :=
  β z (fun l ↦ orthoFrame x₀ (t l) z)

/-- Smooth frame components on the chart target. -/
def WsmSm {q : ℕ} (β : Form (𝔼 n) M q) : Prop :=
  ∀ t : Fin q → Fin n, ContDiffOn ℝ ∞
    (fun y ↦ wsmEv x₀ β t ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target

variable {x₀}

theorem wsmSm_congr {q : ℕ} {β β' : Form (𝔼 n) M q} (hβ : WsmSm x₀ β')
    (h : ∀ t : Fin q → Fin n, ∀ z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source,
      wsmEv x₀ β t z = wsmEv x₀ β' t z) : WsmSm x₀ β := fun t ↦
  (hβ t).congr fun y hy ↦ h t _ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy)

theorem wsmSm_interior {q : ℕ} (j : Fin n) {β : Form (𝔼 n) M (q + 1)} (hβ : WsmSm x₀ β) :
    WsmSm x₀ (fun z ↦ interior (V := TangentSpace 𝓘(ℝ, 𝔼 n) z) (orthoFrame x₀ j z) (β z)) := by
  intro t
  refine (hβ (Fin.cons j t)).congr fun _ _ ↦ ?_
  exact wsm_interior_tuple (fun k ↦ orthoFrame x₀ k _) j t _

theorem wsmSm_wedge {q : ℕ} (i : Fin n) {β : Form (𝔼 n) M q} (hβ : WsmSm x₀ β) :
    WsmSm x₀ (fun z ↦ wedge1 (V := TangentSpace 𝓘(ℝ, 𝔼 n) z)
      (innerSL ℝ (orthoFrame x₀ i z)) (β z)) := by
  intro t
  have hs : ContDiffOn ℝ ∞ (fun y ↦ ∑ k : Fin (q + 1), (-1 : ℝ) ^ (k : ℕ) *
      ((if i = t k then (1 : ℝ) else 0) *
        wsmEv x₀ β (Fin.removeNth k t) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)))
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (contDiffOn_const.mul (hβ _))
  refine hs.congr fun y hy ↦ ?_
  have hz := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  exact wsm_wedge1_tuple (fun k ↦ orthoFrame x₀ k _) (inner_orthoFrame x₀ hz) i t _

theorem wsmSm_curvAct {q : ℕ} (i j : Fin n) {β : Form (𝔼 n) M q} (hβ : WsmSm x₀ β) :
    WsmSm x₀ (fun z ↦ curvAct (orthoFrame x₀ j z) (orthoFrame x₀ i z) (β z)) := by
  intro t
  have hs : ContDiffOn ℝ ∞ (fun y ↦ -∑ r : Fin q, ∑ m : Fin n,
      ⟪orthoFrame x₀ m ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y),
        curvVec ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
          (orthoFrame x₀ j ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
          (orthoFrame x₀ i ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
          (orthoFrame x₀ (t r) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))⟫ *
        wsmEv x₀ β (Function.update t r m) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (ContDiffOn.sum fun r _ ↦ ContDiffOn.sum fun m _ ↦
      (contDiffOn_wsmCurv x₀ i j (t r) m).mul (hβ _)).neg
  refine hs.congr fun y hy ↦ ?_
  have hz := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  have h := wsm_derivAct_tuple (chartOrthoBasis x₀ hz) (q := q)
    (LinearMap.toContinuousLinearMap ((curvTensor _).op (orthoFrame x₀ j _) (orthoFrame x₀ i _)))
    t (β _)
  simp only [chartOrthoBasis_apply] at h
  show -(derivAct _ (β _)) (fun l ↦ orthoFrame x₀ (t l) _) = _
  rw [h]
  rfl

theorem wsmSm_weitz {q : ℕ} {α : Form (𝔼 n) M q} (hα : WsmSm x₀ α) :
    WsmSm x₀ (fun z ↦ weitz q (α z)) := by
  cases q with
  | zero =>
    intro t
    exact (contDiffOn_const (c := (0 : ℝ))).congr fun y _ ↦ rfl
  | succ q =>
    have hterm : ∀ i j, WsmSm x₀ (fun z ↦ wedge1 (V := TangentSpace 𝓘(ℝ, 𝔼 n) z)
        (innerSL ℝ (orthoFrame x₀ i z)) (interior (V := TangentSpace 𝓘(ℝ, 𝔼 n) z)
          (orthoFrame x₀ j z) (curvAct (orthoFrame x₀ j z) (orthoFrame x₀ i z) (α z)))) :=
      fun i j ↦ wsmSm_wedge i (wsmSm_interior j (wsmSm_curvAct i j hα))
    intro t
    have hs := ContDiffOn.sum (s := Finset.univ) fun i _ ↦
      ContDiffOn.sum (s := Finset.univ) fun j _ ↦ hterm i j t
    refine hs.congr fun y hy ↦ ?_
    have hz := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
    show weitzSucc (α _) _ = _
    rw [weitzSucc_eq_sum (chartOrthoBasis x₀ hz)]
    simp only [chartOrthoBasis_apply, ContinuousAlternatingMap.sum_apply]
    rfl

theorem wsmSm_epsForm {p : ℕ} (K : Set.powersetCard (Fin n) p) : WsmSm x₀ (epsForm x₀ K) := by
  intro t
  refine (contDiffOn_const (c := tupleCoeff p n t K)).congr fun y hy ↦ ?_
  have hz := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  show epsForm x₀ K _ (fun l ↦ orthoFrame x₀ (t l) _) = _
  rw [tupleCoeff_spec (V := TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
    (epsForm x₀ K _) (fun k ↦ orthoFrame x₀ k _) t]
  simp only [epsForm_frame x₀ K _ hz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **Smoothness of the Weitzenböck coefficient** `r_{JK}(y) = (R_p ε_K)(e_J)(Ψ y)`. -/
theorem contDiffOn_chartCoefr {p : ℕ} (J K : Set.powersetCard (Fin n) p) :
    ContDiffOn ℝ ∞ (chartCoefr x₀ J K) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
  wsmSm_weitz (wsmSm_epsForm K) (fun l ↦ emb J l)

end Sm

end RicciGeometry
