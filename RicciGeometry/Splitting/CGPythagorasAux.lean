module

public import RicciGeometry.Splitting.CGFlow
public import RicciGeometry.Splitting.Lemma172Flow
public import RicciGeometry.Manifold.LocalGeodesic
public import IntermediateCurvature.Analysis.LipNullSet
public import IntermediateCurvature.Analysis.LipCalculus
public import IntermediateCurvature.Analysis.ChengYauCalculus
public import IntermediateCurvature.Analysis.LaplacianComparisonDist2
public import IntermediateCurvature.Splitting.Polarization
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Lemma 5.2 (Cheeger-Gromoll): exact local Pythagoras (auxiliary)

Let `u` be smooth with
`Delta u = 0`, `|grad u|^2 = 1` and `Ric >= 0` on a complete connected Riemannian manifold.

* `cgNeg_*`: the hypotheses pass to `-u`;
* `cgPythagorasUp_succ`: for `x, z, w` in a ball `B_2(p)` with `u x = u z`, `u w - u z = s >= 0`
  and `d(z, w) = s`: `d(x, z)^2 + s^2 = d(x, w)^2`.  This is `pythagoras_of_flow` for the cutoff
  `f = chi u` (`A = 0`, `delta = 0`, `L = 1`) and `r -> 0`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Neg

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {u : M → ℝ}

theorem cgNeg_smooth (hu : CMDiff ∞ u) : CMDiff ∞ (fun z ↦ -u z) := hu.neg

theorem cgNeg_rlap (hu : CMDiff ∞ u) (hΔ : ∀ x, rlap (𝔼 n) u x = 0) (x : M) :
    rlap (𝔼 n) (fun z ↦ -u z) x = 0 := by
  have e : (fun z ↦ -u z) = fun z ↦ (-1 : ℝ) * u z := funext fun z ↦ by ring
  rw [e, rlap_const_mul_apply (-1) ((hu x).of_le (by simp)), hΔ x, mul_zero]

theorem cgNeg_norm_rgrad (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1) (x : M) :
    ‖rgrad (E := 𝔼 n) (fun z ↦ -u z) x‖ ^ 2 = 1 := by
  rw [rgrad_neg, norm_neg, hg x]

end Neg

section Pyth

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Exact local Pythagoras, upward form** (dimension `m + 1`).  Needs `M` connected. -/
theorem cgPythagorasUp_succ (hRic : RicciGE (m + 1) M 0) {u : M → ℝ} (hu : CMDiff ∞ u)
    (hΔ : ∀ x, rlap (𝔼 (m + 1)) u x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 (m + 1)) u x‖ ^ 2 = 1)
    {p x z w : M} (hx : x ∈ eball p (ENNReal.ofReal 2)) (hz : z ∈ eball p (ENNReal.ofReal 2))
    (hw : w ∈ eball p (ENNReal.ofReal 2)) (hxz : u x = u z) {s : ℝ} (hs : 0 ≤ s)
    (hws : u w - u z = s) (hzw : (edist z w).toReal = s) :
    (edist x z).toReal ^ 2 + s ^ 2 = (edist x w).toReal ^ 2 := by
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  have := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := m + 1) (M := M)
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hRic' : RicciGE (m + 1) M (m * (-1)) :=
    fun y e v ↦ (mul_le_mul_of_nonneg_right (by simp : ((m : ℝ) * (-1)) ≤ 0)
      (by positivity)).trans (hRic y e v)
  -- the cutoff
  have hsub : closedEBall p (ENNReal.ofReal 16) ⊆ interior (closedEBall p (ENNReal.ofReal 17)) :=
    fun y hy ↦ interior_maximal (eball_subset_closedEBall) isOpen_eball
      (closedEBall_subset_eball_of_lt (by rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num) hy)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, 𝔼 (m + 1)) (n := (⊤ : ℕ∞)) (M := M) isClosed_closedEBall hsub
  set f : M → ℝ := fun y ↦ χ y * u y with hfdef
  have hfsm : CMDiff ∞ f := χ.contMDiff.mul hu
  have hfc : HasCompactSupport f := HasCompactSupport.intro
    (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) p
      (r := ENNReal.ofReal 17) ENNReal.ofReal_ne_top)
    (fun y (hy : y ∉ closedEBall p (ENNReal.ofReal 17)) ↦ by simp [hfdef, hχ0 y hy])
  have hU : eball p (ENNReal.ofReal (31 / 2)) ⊆ closedEBall p (ENNReal.ofReal 16) := fun y hy ↦
    show edist y p ≤ _ from (mem_eball.1 hy).le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have hev : ∀ y ∈ eball p (ENNReal.ofReal (31 / 2)), f =ᶠ[𝓝 y] u := fun y hy ↦
    (eventually_nhdsSet_iff_forall.1 hχ1 y (hU hy)).mono fun y' h ↦ by simp [hfdef, h]
  have hfeq : ∀ y ∈ eball p (ENNReal.ofReal (31 / 2)), f y = u y := fun y hy ↦ (hev y hy).self_of_nhds
  have h2U : eball p (ENNReal.ofReal 2) ⊆ eball p (ENNReal.ofReal (31 / 2)) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num))
  have harm : ∀ y ∈ eball p (ENNReal.ofReal (31 / 2)), rlap (𝔼 (m + 1)) f y = 0 := fun y hy ↦ by
    rw [rlap_congr ((hu y).of_le (by simp)) (hev y hy), hΔ y]
  have hn1 : ∀ y, ‖rgrad (E := 𝔼 (m + 1)) u y‖ = 1 := fun y ↦ by
    have := hg y
    nlinarith [norm_nonneg (rgrad (E := 𝔼 (m + 1)) u y)]
  have hgrad : ∀ y ∈ eball p (ENNReal.ofReal (31 / 2)),
      ‖rgrad (E := 𝔼 (m + 1)) f y‖ ≤ 1 := fun y hy ↦ by
    rw [rgrad_congr_of_eventuallyEq (hev y hy), hn1 y]
  have hA : ∫⁻ y in eball p (ENNReal.ofReal (31 / 2)), (hessNormE (𝔼 (m + 1)) f y +
      ENNReal.ofReal |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1|) ∂μ ≤ ENNReal.ofReal 0 := by
    refine le_of_eq ((setLIntegral_congr_fun isOpen_eball.measurableSet (g := fun _ ↦ 0)
      fun y hy ↦ ?_).trans (by simp))
    have h1 : hessNormE (𝔼 (m + 1)) f y = 0 := by
      simp only [hessNormE, rhess_congr ((hu y).of_le (by simp)) (hev y hy),
        cgHsNormSq_rhess_eq_zero hRic hu hΔ hg y, Real.sqrt_zero, ENNReal.ofReal_zero]
    have h2 : |‖rgrad (E := 𝔼 (m + 1)) f y‖ ^ 2 - 1| = 0 := by
      rw [rgrad_congr_of_eventuallyEq (hev y hy), hg y]; simp
    simp [h1, h2]
  have hfin : ∀ y : M, ∀ r : ℝ, μ (eball y (ENNReal.ofReal r)) ≠ ⊤ := fun y r ↦
    ((measure_mono eball_subset_closedEBall).trans_lt
      (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) y
        ENNReal.ofReal_ne_top).measure_lt_top).ne
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      |(edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 - (edist x w).toReal ^ 2| ≤
        200 * √(2 * r) := by
    intro r hr hr4
    have hpos : ∀ y : M, 0 < (μ (eball y (ENNReal.ofReal r))).toReal := fun y ↦
      ENNReal.toReal_pos (measure_eball_pos hμ y hr).ne' (hfin y r)
    set V := min (μ (eball x (ENNReal.ofReal r))).toReal (min (μ (eball z (ENNReal.ofReal r))).toReal
      (μ (eball w (ENNReal.ofReal r))).toReal) with hVdef
    have hV : 0 < V := lt_min (hpos x) (lt_min (hpos z) (hpos w))
    have hVle : ∀ y : M, V ≤ (μ (eball y (ENNReal.ofReal r))).toReal → ENNReal.ofReal V ≤
        μ (eball y (ENNReal.ofReal r)) := fun y h ↦
      (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_toReal (hfin y r)).le
    have hmain := pythagoras_of_flow (m := m) hμ hRic' hfsm hfc harm (L := 1) zero_le_one hgrad
      (A := 0) le_rfl hA hx hz hw hr hr4 hV
      (hVle x (min_le_left _ _)) (hVle z ((min_le_right _ _).trans (min_le_left _ _)))
      (hVle w ((min_le_right _ _).trans (min_le_right _ _))) (by simpa using hV) (S := s) hs
      (by rw [hfeq w (h2U hw), hfeq z (h2U hz)]; exact hws)
      (δ := 0) (by rw [hfeq z (h2U hz), hfeq x (h2U hx), hxz]; simp)
      (by rw [hzw]; simp) le_rfl (by norm_num)
      (by have : 30 * pythConst m * 0 / V = 0 := by simp
          linarith)
    refine hmain.trans (le_of_eq ?_)
    congr 2
    ring
  have h0 : (edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 - (edist x w).toReal ^ 2 = 0 := by
    by_contra hne
    have hc : 0 < |(edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 - (edist x w).toReal ^ 2| :=
      abs_pos.2 hne
    set c := |(edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 - (edist x w).toReal ^ 2| with hcdef
    have hr : 0 < min (1 / 4 : ℝ) (c ^ 2 / 160000) := lt_min (by norm_num) (by positivity)
    have hk := key _ hr (min_le_left _ _)
    have hr2 : 2 * min (1 / 4 : ℝ) (c ^ 2 / 160000) ≤ c ^ 2 / 80000 := by
      have := min_le_right (1 / 4 : ℝ) (c ^ 2 / 160000); linarith
    have hsq : √(2 * min (1 / 4 : ℝ) (c ^ 2 / 160000)) < c / 200 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith [sq_pos_of_pos hc]
    linarith
  rw [hzw] at h0
  linarith

end Pyth

end RicciGeometry
