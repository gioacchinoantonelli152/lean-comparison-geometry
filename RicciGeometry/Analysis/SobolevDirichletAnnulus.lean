module

public import RicciGeometry.Analysis.SobolevDirichletAbstract
public import RicciGeometry.Analysis.SobolevPoincareBallLoc
public import RicciGeometry.Comparison.BallMassBound
public import RicciGeometry.BV.RelativeIsoperimetricAux

/-!
# Constants and annulus geometry for Theorem 15.8 / Exercise 15.9

* `annulusRatioConst n a = cosh(√(-a (7/2)²))^{n-1} 14^n` and
  `dirichletSobConst n a = 2 (1 + annulusRatioConst n a ^ ((n-1)/n)) sobPoincConst n (4a)`;
* if `d(p,y) = 3R/2` then `B_{R/4}(y) ⊆ B_{2R}(p)`, every point of `B_{R/4}(y)` has distance
  `> 5R/4` from `p`, and `|B_{2R}(p)| ≤ annulusRatioConst n (kR²) |B_{R/4}(y)|`;
* `dirichlet_core`: (*) at radius `2R` for a function vanishing on `B_{R/4}(y)`, given the local
  Sobolev–Poincaré inequality on `B_{2R}(p)` for it;
* `dirichlet_star_of_locallyLipschitzOn`: (*) at radius `2R` for `w` locally Lipschitz on
  `B_{2R}(p)` (no support hypothesis), through `sobolev_poincare_of_locallyLipschitzOn`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

/-- The Bishop–Gromov ratio constant of Exercise 15.9: `cosh(√(-a (7/2)²))^{n-1} · 14^n`,
`a = kR²` (A1 with `s = 2R`, `d = 3R/2`, `r = R/4`, so `(s + d)/r = 14`). -/
def annulusRatioConst (n : ℕ) (a : ℝ) : ℝ :=
  Real.cosh √(-a * (7 / 2) ^ 2) ^ (n - 1) * 14 ^ n

theorem annulusRatioConst_pos (n : ℕ) (a : ℝ) : 0 < annulusRatioConst n a := by
  unfold annulusRatioConst
  have := Real.cosh_pos √(-a * (7 / 2) ^ 2)
  positivity

/-- The constant of Theorem 15.8 / Exercise 15.9:
`2 (1 + annulusRatioConst n a ^ ((n-1)/n)) · sobPoincConst n (4a)`, `a = kR²`. -/
def dirichletSobConst (n : ℕ) (a : ℝ) : ℝ :=
  2 * (1 + annulusRatioConst n a ^ (((n : ℝ) - 1) / n)) * sobPoincConst n (4 * a)

theorem dirichletSobConst_pos (n : ℕ) (a : ℝ) : 0 < dirichletSobConst n a := by
  unfold dirichletSobConst
  have h1 := annulusRatioConst_pos n a
  have h2 := Real.rpow_pos_of_pos h1 (((n : ℝ) - 1) / n)
  have h3 := sobPoincConst_pos n (4 * a)
  positivity

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

/-- D2 (geometry): `B_{R/4}(y) ⊆ B_{2R}(p)` when `d(p,y) = 3R/2`. -/
theorem eball_quarter_subset {p y : M} {R : ℝ} (hy : edist p y = ENNReal.ofReal (3 * R / 2))
    (hR : 0 < R) : eball y (ENNReal.ofReal (R / 4)) ⊆ eball p (ENNReal.ofReal (2 * R)) := by
  intro z hz
  rw [mem_eball] at hz ⊢
  calc edist z p ≤ edist z y + edist y p := edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (R / 4) + ENNReal.ofReal (3 * R / 2) := by
        rw [edist_comm y p, hy]; exact add_le_add hz.le le_rfl
    _ = ENNReal.ofReal (R / 4 + 3 * R / 2) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ < ENNReal.ofReal (2 * R) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-- D2 (geometry): points of `B_{R/4}(y)` are at distance `> 5R/4` from `p`. -/
theorem lt_edist_of_mem_eball_quarter {p y z : M} {R : ℝ}
    (hy : edist p y = ENNReal.ofReal (3 * R / 2)) (hR : 0 < R)
    (hz : z ∈ eball y (ENNReal.ofReal (R / 4))) : ENNReal.ofReal (5 * R / 4) < edist p z := by
  rw [mem_eball] at hz
  by_contra hcon
  push Not at hcon
  have h1 : edist p y < ENNReal.ofReal (5 * R / 4) + ENNReal.ofReal (R / 4) := by
    calc edist p y ≤ edist p z + edist z y := edist_triangle _ _ _
      _ < ENNReal.ofReal (5 * R / 4) + ENNReal.ofReal (R / 4) :=
          ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcon) hcon hz
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), hy] at h1
  have := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h1
  linarith

/-- D2 (measure): `|B_{2R}(p)| ≤ annulusRatioConst n (kR²) · |B_{R/4}(y)|` (A1). -/
theorem measure_eball_two_le_annulusRatioConst [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {p y : M} {R : ℝ} (hR : 0 < R)
    (hy : edist p y = ENNReal.ofReal (3 * R / 2)) :
    μ (eball p (ENNReal.ofReal (2 * R))) ≤
      ENNReal.ofReal (annulusRatioConst n (k * R ^ 2)) * μ (eball y (ENNReal.ofReal (R / 4))) := by
  have h := measure_eball_le_mul_measure_eball_of_edist_le hn hk hRic hμ (x := p) (y := y)
    (s := 2 * R) (d := 3 * R / 2) (r := R / 4) (by positivity) (by positivity) hy.le
    (by positivity) (by linarith)
  refine h.trans (le_of_eq ?_)
  congr 2
  unfold annulusRatioConst
  have e1 : -k * (2 * R + 3 * R / 2) ^ 2 = -(k * R ^ 2) * (7 / 2) ^ 2 := by ring
  have e2 : (2 * R + 3 * R / 2) / (R / 4) = 14 := by field_simp; ring
  rw [e1, e2]

/-- **(*) at radius `2R`.** `p, y` with `d(p,y) = 3R/2`; `w` vanishes on `B_{R/4}(y)`, and satisfies
the local Sobolev–Poincaré inequality on `B_{2R}(p)` (constant `sobPoincConst n (k (2R)²) · 2R`);
then `(⨍_{B_{2R}} |w|^q)^{(n-1)/n} ≤ dirichletSobConst n (kR²) R ⨍_{B_{2R}} |∇w|`. -/
theorem dirichlet_core [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p y : M} {R : ℝ} (hR : 0 < R) (hy : edist p y = ENNReal.ofReal (3 * R / 2))
    {w : M → ℝ} (hwm : AEStronglyMeasurable w (μ.restrict (eball p (ENNReal.ofReal (2 * R)))))
    (hw0 : ∀ z ∈ eball y (ENNReal.ofReal (R / 4)), w z = 0)
    (hint : IntegrableOn (fun x ↦ |w x - ⨍ z in eball p (ENNReal.ofReal (2 * R)), w z ∂μ| ^
        ((n : ℝ) / ((n : ℝ) - 1))) (eball p (ENNReal.ofReal (2 * R))) μ)
    (hP : (⨍ x in eball p (ENNReal.ofReal (2 * R)),
        |w x - ⨍ z in eball p (ENNReal.ofReal (2 * R)), w z ∂μ| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ)
        ^ (((n : ℝ) - 1) / n) ≤
      sobPoincConst n (k * (2 * R) ^ 2) * (2 * R) *
        ⨍ x in eball p (ENNReal.ofReal (2 * R)), ‖rgrad (E := 𝔼 n) w x‖ ∂μ) :
    (⨍ x in eball p (ENNReal.ofReal (2 * R)), |w x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^
        (((n : ℝ) - 1) / n) ≤
      dirichletSobConst n (k * R ^ 2) * R *
        ⨍ x in eball p (ENNReal.ofReal (2 * R)), ‖rgrad (E := 𝔼 n) w x‖ ∂μ := by
  have hq : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := one_le_hedbergExp hn
  set B := eball p (ENNReal.ofReal (2 * R)) with hB
  have hBm : MeasurableSet B := isOpen_eball.measurableSet
  have hBfin : μ B ≠ ⊤ := measure_eball_lt_top_of_connected hμ p (2 * R)
  have hB0 : μ B ≠ 0 := (measure_eball_pos hμ p (by positivity)).ne'
  set S := eball y (ENNReal.ofReal (R / 4)) with hS
  have hSm : MeasurableSet S := isOpen_eball.measurableSet
  have hSB : S ⊆ B := eball_quarter_subset hy hR
  have hSfin : μ S ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono hSB)
  set K := annulusRatioConst n (k * R ^ 2) with hK
  have hK0 : 0 < K := annulusRatioConst_pos _ _
  have hKS : μ.real B ≤ K * μ.real S := by
    have h := measure_eball_two_le_annulusRatioConst (by omega) hk hRic hμ hR hy
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0.le] at this
  have hD1 := avg_rpow_le_of_vanishing hBm hB0 hBfin hSm hSB hK0.le hKS hq hw0
    (⨍ z in B, w z ∂μ) hwm hint
  rw [one_div_div] at hD1
  have e : k * (2 * R) ^ 2 = 4 * (k * R ^ 2) := by ring
  rw [e] at hP
  have hC := sobPoincConst_pos n (4 * (k * R ^ 2))
  have hs : 0 ≤ 1 + K ^ (((n : ℝ) - 1) / n) := by
    have := Real.rpow_nonneg hK0.le (((n : ℝ) - 1) / n); linarith
  calc (⨍ x in B, |w x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n)
      ≤ (1 + K ^ (((n : ℝ) - 1) / n)) * (⨍ x in B, |w x - ⨍ z in B, w z ∂μ| ^
          ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) := hD1
    _ ≤ (1 + K ^ (((n : ℝ) - 1) / n)) * (sobPoincConst n (4 * (k * R ^ 2)) * (2 * R) *
          ⨍ x in B, ‖rgrad (E := 𝔼 n) w x‖ ∂μ) := mul_le_mul_of_nonneg_left hP hs
    _ = dirichletSobConst n (k * R ^ 2) * R * ⨍ x in B, ‖rgrad (E := 𝔼 n) w x‖ ∂μ := by
        unfold dirichletSobConst; rw [← hK]; ring

/-- **D3′.** (*) at radius `2R` for `w` locally Lipschitz on `B_{2R}(p)`, with `w`, `|∇w|`
integrable there and `w = 0` on `B_{R/4}(y)`, `d(p,y) = 3R/2` (no support hypothesis). -/
theorem dirichlet_star_of_locallyLipschitzOn [CompleteSpace M] [ConnectedSpace M] (hn : 2 ≤ n)
    {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {p y : M} {R : ℝ} (hR : 0 < R)
    (hy : edist p y = ENNReal.ofReal (3 * R / 2)) {w : M → ℝ}
    (hw : LocallyLipschitzOn (eball p (ENNReal.ofReal (2 * R))) w)
    (hui : IntegrableOn w (eball p (ENNReal.ofReal (2 * R))) μ)
    (hgi : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) w x‖) (eball p (ENNReal.ofReal (2 * R))) μ)
    (hw0 : ∀ z ∈ eball y (ENNReal.ofReal (R / 4)), w z = 0) :
    (⨍ x in eball p (ENNReal.ofReal (2 * R)), |w x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^
        (((n : ℝ) - 1) / n) ≤
      dirichletSobConst n (k * R ^ 2) * R *
        ⨍ x in eball p (ENNReal.ofReal (2 * R)), ‖rgrad (E := 𝔼 n) w x‖ ∂μ := by
  obtain ⟨hint, hP⟩ := sobolev_poincare_of_locallyLipschitzOn hn hk hRic hμ p (R := 2 * R)
    (by positivity) hw hui hgi
  exact dirichlet_core hn hk hRic hμ hR hy
    (hw.continuousOn.aestronglyMeasurable isOpen_eball.measurableSet) hw0 hint hP

end RicciGeometry
