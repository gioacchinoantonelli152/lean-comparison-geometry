module

public import ReifenbergCheegerColding.Frozen.OldLevelAtlas
public import ReifenbergCheegerColding.Frozen.LocalLevelData
public import ReifenbergCheegerColding.Frozen.GlueChartGauge
public import ReifenbergCheegerColding.Frozen.GluedLevel
public import ReifenbergCheegerColding.Frozen.GHChartPair
public import ReifenbergCheegerColding.Frozen.ChartFamilyGluing
public import ReifenbergCheegerColding.Frozen.EuclideanRigidity
public import ReifenbergCheegerColding.Calculus.DerivativePerturbation
public import ReifenbergCheegerColding.Calculus.NearIsometryComposition
public import ReifenbergCheegerColding.Calculus.IsometryDefect
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Localized interscale construction. -/

@[expose] public section

open Set Metric
open scoped ENNReal ContDiff

universe u

namespace ReifenbergCheegerColding

namespace A4

theorem composite_domain {n : ℕ} {Z : Type*} [MetricSpace Z]
    {j k : Z} {εn H Ra Dc : ℝ} {hRn : 0 < 100 * H}
    {βn : Metric.ball j (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H)}
    {αn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j (100 * H)}
    (hH : 0 < H) (hoffset : dist j k ≤ Dc) (hRa : Dc + 21 * H ≤ Ra)
    (hsmall : 2800 * εn ≤ 1) (hnew : IsGHChartPair n j εn (100 * H) hRn βn αn)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H)) :
    dist (αn ⟨x, Metric.ball_subset_ball (by linarith only [hH]) x.property⟩ : Z) k < Ra := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 20 * H := by
    simpa only [Metric.mem_ball, dist_zero_right] using x.property
  have hrad := hnew.2.2.2.2.2.2.2.2.1
    ⟨x, Metric.ball_subset_ball (by linarith only [hH]) x.property⟩
  have htri := dist_triangle
    (αn ⟨x, Metric.ball_subset_ball (by linarith only [hH]) x.property⟩ : Z) j k
  have hs := mul_le_mul_of_nonneg_right hsmall hH.le
  dsimp only at hrad
  linarith only [hx, hrad, htri, hoffset, hRa, hs]

noncomputable def compositeMap {n : ℕ} {Z : Type*} [MetricSpace Z]
    {j k : Z} {εn H Ra Dc : ℝ} {hRn : 0 < 100 * H}
    (βo : Metric.ball k Ra → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra)
    {βn : Metric.ball j (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H)}
    (αn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j (100 * H))
    (hH : 0 < H) (hoffset : dist j k ≤ Dc) (hRa : Dc + 21 * H ≤ Ra)
    (hsmall : 2800 * εn ≤ 1) (hnew : IsGHChartPair n j εn (100 * H) hRn βn αn)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H)) :
    EuclideanSpace ℝ (Fin n) :=
  βo ⟨αn ⟨x, Metric.ball_subset_ball (by linarith only [hH]) x.property⟩,
    composite_domain hH hoffset hRa hsmall hnew x⟩

theorem composite_distortion {n : ℕ} {Z : Type*} [MetricSpace Z]
    {j k : Z} {εo εn εp H Ra Dc : ℝ} {hRo : 0 < Ra} {hRn : 0 < 100 * H}
    {βo : Metric.ball k Ra → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra}
    {αo : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra → Metric.ball k Ra}
    {βn : Metric.ball j (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H)}
    {αn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j (100 * H)}
    (hH : 0 < H) (hoffset : dist j k ≤ Dc) (hRa : Dc + 21 * H ≤ Ra)
    (hsmall : 2800 * εn ≤ 1)
    (hold : IsGHChartPair n k εp Ra hRo βo αo)
    (hnew : IsGHChartPair n j εn (100 * H) hRn βn αn)
    (haccuracy : εp * Ra ≤ 200 * εo * H)
    (x y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H)) :
    |dist (compositeMap βo αn hH hoffset hRa hsmall hnew x)
        (compositeMap βo αn hH hoffset hRa hsmall hnew y) - dist x y| ≤
      (800 * εo + 1200 * εn) * H := by
  let xn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) :=
    ⟨x, Metric.ball_subset_ball (by linarith only [hH]) x.property⟩
  let yn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) :=
    ⟨y, Metric.ball_subset_ball (by linarith only [hH]) y.property⟩
  let xo : Metric.ball k Ra := ⟨αn xn, composite_domain hH hoffset hRa hsmall hnew x⟩
  let yo : Metric.ball k Ra := ⟨αn yn, composite_domain hH hoffset hRa hsmall hnew y⟩
  have ho := hold.1 xo yo
  have hn := hnew.2.2.1 xn yn
  have hsum := abs_add_le
    (dist (βo xo) (βo yo) - dist (αn xn) (αn yn))
    (dist (αn xn) (αn yn) - dist xn yn)
  rw [sub_add_sub_cancel] at hsum
  change |dist (βo xo) (βo yo) - dist xn yn| ≤ _
  change |dist (βo xo) (βo yo) - dist (αn xn) (αn yn)| ≤ _ at ho
  linarith only [hsum, ho, hn, haccuracy]

theorem exists_interscale_isometry (n : ℕ) :
    ∃ Cr : ℝ, 0 < Cr ∧
    ∀ {Z : Type u} [MetricSpace Z] {j k : Z} {εo εn εp H Ra Dc : ℝ}
      {hRo : 0 < Ra} {hRn : 0 < 100 * H}
      {βo : Metric.ball k Ra → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra}
      {αo : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra → Metric.ball k Ra}
      {βn : Metric.ball j (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H)}
      {αn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j (100 * H)}
      (hH : 0 < H) (hoffset : dist j k ≤ Dc) (hRa : Dc + 21 * H ≤ Ra)
      (hsmall : 2800 * εn ≤ 1),
      0 ≤ εo → 0 < εn → 100 * (εo + εn) < 1 →
      IsGHChartPair n k εp Ra hRo βo αo →
      ∀ hnew : IsGHChartPair n j εn (100 * H) hRn βn αn,
      εp * Ra ≤ 200 * εo * H →
      ∃ K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        (∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H),
          dist (K x) (compositeMap βo αn hH hoffset hRa hsmall hnew x) ≤
            Cr * (εo + εn) * H) ∧
        ‖K 0‖ ≤ Dc + (2800 * εn + 2400 * εo) * H := by
  obtain ⟨Cr, hCr, hrigid⟩ := exists_isometry_close_of_ball_distortion n
  refine ⟨2000 * Cr, by positivity, ?_⟩
  intro Z inst j k εo εn εp H Ra Dc hRo hRn βo αo βn αn
    hH hoffset hRa hsmall heo hen hδ hold hnew haccuracy
  have hE : 0 < εo + εn := add_pos_of_nonneg_of_pos heo hen
  have hδpos : 0 < 100 * (εo + εn) := mul_pos (by norm_num) hE
  have hdist : ∀ x y, |dist (compositeMap βo αn hH hoffset hRa hsmall hnew x)
      (compositeMap βo αn hH hoffset hRa hsmall hnew y) - dist x y| <
      (100 * (εo + εn)) * (20 * H) := by
    intro x y
    have hbound := composite_distortion hH hoffset hRa hsmall hold hnew haccuracy x y
    have hprod := mul_pos hen hH
    have hoprod := mul_nonneg heo hH.le
    linarith only [hbound, hprod, hoprod]
  obtain ⟨K, hKzero, hK⟩ := hrigid (20 * H) (100 * (εo + εn))
    (by positivity) hδpos hδ (compositeMap βo αn hH hoffset hRa hsmall hnew) hdist
  refine ⟨K, ?_, ?_⟩
  · intro x
    have hb := hK x
    convert hb using 1; ring
  · rw [hKzero]
    let zn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) :=
      ⟨0, Metric.mem_ball_self hRn⟩
    let zo : Metric.ball k Ra :=
      ⟨αn zn, composite_domain hH hoffset hRa hsmall hnew
        ⟨0, Metric.mem_ball_self (by positivity)⟩⟩
    have hn := hnew.2.2.2.2.2.2.2.2.1 zn
    have ho := hold.2.2.2.2.2.2.2.2.2 zo
    have ht := dist_triangle (αn zn : Z) j k
    change ‖(βo zo : EuclideanSpace ℝ (Fin n))‖ ≤ _
    dsimp only [zn, zo] at hn ho ht
    simp only [norm_zero] at hn
    linarith only [hn, ho, ht, hoffset, haccuracy]

theorem inverse_coordinate_estimate {n : ℕ} {Z : Type*} [MetricSpace Z]
    {j k : Z} {εo εn εp H Ra Dc Cr : ℝ} {hRo : 0 < Ra} {hRn : 0 < 100 * H}
    {βo : Metric.ball k Ra → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra}
    {αo : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra → Metric.ball k Ra}
    {βn : Metric.ball j (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H)}
    {αn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j (100 * H)}
    (hH : 0 < H) (hoffset : dist j k ≤ Dc) (hRa : Dc + 21 * H ≤ Ra)
    (hsmall : 2800 * εn ≤ 1)
    (hold : IsGHChartPair n k εp Ra hRo βo αo)
    (hnew : IsGHChartPair n j εn (100 * H) hRn βn αn)
    (haccuracy : εp * Ra ≤ 200 * εo * H)
    (K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hK : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H),
      dist (K x) (compositeMap βo αn hH hoffset hRa hsmall hnew x) ≤ Cr * (εo + εn) * H)
    (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra)
    (p : Metric.ball j (100 * H)) (hp : (p : Z) = (αo u : Z))
    (y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H))
    (hy : (y : EuclideanSpace ℝ (Fin n)) = (βn p : EuclideanSpace ℝ (Fin n))) :
    dist (K.symm u) (y : EuclideanSpace ℝ (Fin n)) ≤
      (Cr * (εo + εn) + 1600 * εo + 800 * εn) * H := by
  let yn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) :=
    ⟨y, Metric.ball_subset_ball (by linarith only [hH]) y.property⟩
  have hyn : yn = βn p := Subtype.ext hy
  let qo : Metric.ball k Ra := ⟨αn yn, composite_domain hH hoffset hRa hsmall hnew y⟩
  have hn := hnew.2.2.2.2.2.1 p
  have ho := (abs_le.mp (hold.1 qo (αo u))).2
  have hi := hold.2.2.2.2.1 u
  have hk := hK y
  have ht₁ := dist_triangle (K (y : EuclideanSpace ℝ (Fin n)))
    (βo qo : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n))
  have ht₂ := dist_triangle (βo qo : EuclideanSpace ℝ (Fin n))
    (βo (αo u) : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n))
  have hdist : dist (K.symm u) (y : EuclideanSpace ℝ (Fin n)) =
      dist (K (y : EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) := by
    rw [← K.dist_eq, K.apply_symm_apply, dist_comm]
  rw [hdist]
  change dist (K (y : EuclideanSpace ℝ (Fin n)))
    (βo qo : EuclideanSpace ℝ (Fin n)) ≤ _ at hk
  change dist (βo qo : EuclideanSpace ℝ (Fin n)) (βo (αo u) : EuclideanSpace ℝ (Fin n)) -
    dist (αn yn : Z) (αo u : Z) ≤ _ at ho
  change dist (αn (βn p) : Z) (p : Z) ≤ _ at hn
  rw [← hyn, hp] at hn
  change dist (βo (αo u) : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) ≤ _ at hi
  linarith only [ht₁, ht₂, hk, hn, ho, hi, haccuracy]

theorem isometry_norm_bound {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ‖K x‖ ≤ ‖x‖ + ‖K 0‖ := by
  have ht := dist_triangle (K x) (K 0) 0
  simpa only [K.dist_eq, dist_zero_right] using ht

theorem isometry_chart_domain {n : ℕ} {H hd Dc εo εn : ℝ}
    (K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hH : 0 < H) (hKzero : ‖K 0‖ ≤ Dc + (2800 * εn + 2400 * εo) * H)
    (hsmall : 2800 * εn + 2400 * εo ≤ 1) (hdom : Dc + 5 * H ≤ 8 * hd)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H)) :
    K x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 4 * H := by
    simpa only [Metric.mem_ball, dist_zero_right] using x.property
  have hb := isometry_norm_bound K x
  have hs := mul_le_mul_of_nonneg_right hsmall hH.le
  rw [Metric.mem_ball, dist_zero_right]
  linarith only [hx, hb, hKzero, hs, hdom]

theorem chart_inverse_small {n : ℕ} {Z : Type*} [MetricSpace Z]
    {j k : Z} {εo εn εp H Ra Dc Cr C₂ : ℝ} {hRo : 0 < Ra} {hRn : 0 < 100 * H}
    {βo : Metric.ball k Ra → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra}
    {αo : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra → Metric.ball k Ra}
    {βn : Metric.ball j (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H)}
    {αn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j (100 * H)}
    (hH : 0 < H) (hoffset : dist j k ≤ Dc) (hRa : Dc + 21 * H ≤ Ra)
    (hsmall : 2800 * εn ≤ 1) (hen : 0 ≤ εn)
    (hold : IsGHChartPair n k εp Ra hRo βo αo)
    (hnew : IsGHChartPair n j εn (100 * H) hRn βn αn)
    (haccuracy : εp * Ra ≤ 200 * εo * H)
    (hsmall₁ : C₂ * εo + 1200 * εn ≤ 1 / 4)
    (hsmall₂ : Cr * (εo + εn) + 1600 * εo + 800 * εn ≤ 1 / 4)
    (K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hK : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H),
      dist (K x) (compositeMap βo αn hH hoffset hRa hsmall hnew x) ≤ Cr * (εo + εn) * H)
    (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra)
    (hposition : dist (αo u : Z) j < H / 2 + C₂ * εo * H) :
    ‖K.symm u‖ < H := by
  have hs₁ := mul_le_mul_of_nonneg_right hsmall₁ hH.le
  have hs₂ := mul_le_mul_of_nonneg_right hsmall₂ hH.le
  have henH := mul_nonneg hen hH.le
  have hposdom : dist (αo u : Z) j < 100 * H := by
    linarith only [hposition, hs₁, henH, hH]
  let p : Metric.ball j (100 * H) := ⟨αo u, hposdom⟩
  have hrad := hnew.2.2.2.2.2.2.2.2.2 p
  have hynorm : ‖(βn p : EuclideanSpace ℝ (Fin n))‖ < 3 * H / 4 := by
    change ‖(βn p : EuclideanSpace ℝ (Fin n))‖ ≤ dist (αo u : Z) j + _ at hrad
    linarith only [hrad, hposition, hs₁]
  let y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H) :=
    ⟨βn p, by rw [Metric.mem_ball, dist_zero_right]; linarith only [hynorm, hH]⟩
  have hinv := inverse_coordinate_estimate hH hoffset hRa hsmall hold hnew haccuracy
    K hK u p rfl y rfl
  have htri := dist_triangle (K.symm (u : EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) 0
  simp only [dist_zero_right] at htri
  have hynorm' : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 3 * H / 4 := hynorm
  linarith only [hinv, htri, hynorm', hs₂]

theorem localized_old_lift {n : ℕ} {Z W : Type*} [MetricSpace Z]
    {j k : Z} {H hd Dc Rl C₂ εo : ℝ}
    {po : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W} {fo : W → Z}
    (hH : 0 < H) (hoffset : dist j k ≤ Dc) (hmargin : Dc + 2 * H ≤ Rl * H)
    (hloc : ∀ (w : W) (r : ℝ), r < Rl → dist (fo w) k < r * H →
      ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd),
        po u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (r + C₂ * εo) * H)
    (w : W) (hw : dist (fo w) j < H / 2) :
    ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd), po u = w := by
  have hrl : (Dc + H) / H < Rl := (div_lt_iff₀ hH).mpr (by linarith only [hmargin, hH])
  have ht := dist_triangle (fo w) j k
  have hd : dist (fo w) k < (Dc + H) / H * H := by
    rw [div_mul_cancel₀ _ hH.ne']
    linarith only [ht, hoffset, hw, hH]
  obtain ⟨u, hu, _⟩ := hloc w ((Dc + H) / H) hrl hd
  exact ⟨u, hu⟩

noncomputable def transportedChart {n : ℕ} {W : Type*} {H hd Dc εo εn : ℝ}
    (po : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W)
    (K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hH : 0 < H) (hKzero : ‖K 0‖ ≤ Dc + (2800 * εn + 2400 * εo) * H)
    (hsmall : 2800 * εn + 2400 * εo ≤ 1) (hdom : Dc + 5 * H ≤ 8 * hd)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H)) : W :=
  po ⟨K x, isometry_chart_domain K hH hKzero hsmall hdom x⟩

theorem transportedChart_injective {n : ℕ} {W : Type*} {H hd Dc εo εn : ℝ}
    (po : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W)
    (K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hH : 0 < H) (hKzero : ‖K 0‖ ≤ Dc + (2800 * εn + 2400 * εo) * H)
    (hsmall : 2800 * εn + 2400 * εo ≤ 1) (hdom : Dc + 5 * H ≤ 8 * hd)
    (hinj : Function.Injective po) :
    Function.Injective (transportedChart po K hH hKzero hsmall hdom) := by
  intro x y hxy
  have heq := congrArg Subtype.val (hinj hxy)
  exact Subtype.ext (K.injective heq)

theorem transportedChart_covers_near_center {n : ℕ} {Z W : Type*} [MetricSpace Z]
    {j k : Z} {εo εn εp H hd Ra Rl Dc Cr C₂ : ℝ} {hRo : 0 < Ra} {hRn : 0 < 100 * H}
    {βo : Metric.ball k Ra → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra}
    {αo : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra → Metric.ball k Ra}
    {βn : Metric.ball j (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H)}
    {αn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j (100 * H)}
    (po : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W) (fo : W → Z)
    (hH : 0 < H) (hoffset : dist j k ≤ Dc) (hRa : Dc + 21 * H ≤ Ra)
    (hsmall : 2800 * εn ≤ 1) (hen : 0 ≤ εn) (hchartRa : 8 * hd ≤ Ra)
    (hdom : Dc + 5 * H ≤ 8 * hd) (hmargin : Dc + 2 * H ≤ Rl * H)
    (hold : IsGHChartPair n k εp Ra hRo βo αo)
    (hnew : IsGHChartPair n j εn (100 * H) hRn βn αn)
    (haccuracy : εp * Ra ≤ 200 * εo * H)
    (hsmall₀ : 2800 * εn + 2400 * εo ≤ 1)
    (hsmall₁ : C₂ * εo + 1200 * εn ≤ 1 / 4)
    (hsmall₂ : Cr * (εo + εn) + 1600 * εo + 800 * εn ≤ 1 / 4)
    (K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hK : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H),
      dist (K x) (compositeMap βo αn hH hoffset hRa hsmall hnew x) ≤ Cr * (εo + εn) * H)
    (hKzero : ‖K 0‖ ≤ Dc + (2800 * εn + 2400 * εo) * H)
    (hposition : ∀ (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd))
      (u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra),
      (u' : EuclideanSpace ℝ (Fin n)) = (u : EuclideanSpace ℝ (Fin n)) →
      dist (fo (po u)) (αo u' : Z) ≤ C₂ * εo * H)
    (hloc : ∀ (w : W) (r : ℝ), r < Rl → dist (fo w) k < r * H →
      ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd),
        po u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (r + C₂ * εo) * H)
    (w : W) (hw : dist (fo w) j < H / 2) :
    ∃ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H),
      transportedChart po K hH hKzero hsmall₀ hdom x = w ∧
        ‖(x : EuclideanSpace ℝ (Fin n))‖ < H := by
  obtain ⟨u, hu⟩ := localized_old_lift hH hoffset hmargin hloc w hw
  let u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra :=
    ⟨u, Metric.ball_subset_ball hchartRa u.property⟩
  have hp := hposition u u' rfl
  rw [hu] at hp
  have ht := dist_triangle (αo u' : Z) (fo w) j
  rw [dist_comm (αo u' : Z) (fo w)] at ht
  have hpj : dist (αo u' : Z) j < H / 2 + C₂ * εo * H := by
    linarith only [ht, hp, hw]
  have hinv := chart_inverse_small hH hoffset hRa hsmall hen hold hnew haccuracy
    hsmall₁ hsmall₂ K hK u' hpj
  let x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H) :=
    ⟨K.symm u', by rw [Metric.mem_ball, dist_zero_right]; linarith only [hinv, hH]⟩
  refine ⟨x, ?_, hinv⟩
  change po _ = w
  have hcast : (⟨K x, isometry_chart_domain K hH hKzero hsmall₀ hdom x⟩ :
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)) = u := by
    apply Subtype.ext
    exact K.apply_symm_apply u'
  rw [hcast, hu]

theorem dense_net_nonempty {Z : Type*} [MetricSpace Z] {z₀ : Z} {s h : ℝ}
    {T : Set Z} (hs : 0 ≤ s)
    (hdense : ∀ x ∈ Metric.closedBall z₀ s, ∃ y ∈ T, dist x y < h) :
    Nonempty T := by
  obtain ⟨y, hy, _⟩ := hdense z₀ (Metric.mem_closedBall_self hs)
  exact ⟨⟨y, hy⟩⟩

theorem exists_center_assignment {Z : Type*} [MetricSpace Z] {To Tn : Set Z} {Dc : ℝ}
    (hoffset : ∀ j : Tn, ∃ k : To, dist (j : Z) (k : Z) ≤ Dc) :
    ∃ center : Tn → To, ∀ j : Tn, dist (j : Z) (center j : Z) ≤ Dc := by
  classical
  exact ⟨fun j => Classical.choose (hoffset j), fun j => Classical.choose_spec (hoffset j)⟩

theorem gauge_le_coordinates {n : ℕ} {Z W : Type*} {T : Set Z} {hd : ℝ}
    (po : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W)
    {w₁ w₂ : W} {j : T}
    {u₁ u₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)}
    (h₁ : po j u₁ = w₁) (h₂ : po j u₂ = w₂) :
    glueChartGauge n T hd po w₁ w₂ ≤
      ENNReal.ofReal ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖ := by
  unfold glueChartGauge
  exact iInf_le_of_le j (iInf_le_of_le u₁ (iInf_le_of_le u₂
    (iInf_le_of_le h₁ (iInf_le_of_le h₂ le_rfl))))

theorem exists_coordinates_lt_of_gauge_eq {n : ℕ} {Z W : Type*} {T : Set Z} {hd d : ℝ}
    (po : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W)
    {w₁ w₂ : W} (hd₀ : 0 ≤ d) (hg : glueChartGauge n T hd po w₁ w₂ = ENNReal.ofReal d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (j : T) (u₁ u₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)),
      po j u₁ = w₁ ∧ po j u₂ = w₂ ∧
        ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖ < d + δ := by
  have hsum : 0 < d + δ := add_pos_of_nonneg_of_pos hd₀ hδ
  have hlt : glueChartGauge n T hd po w₁ w₂ < ENNReal.ofReal (d + δ) := by
    rw [hg, ENNReal.ofReal_lt_ofReal_iff hsum]
    linarith only [hδ]
  unfold glueChartGauge at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨j, u₁, u₂, h₁, h₂, hdist⟩ := hlt
  exact ⟨j, u₁, u₂, h₁, h₂, (ENNReal.ofReal_lt_ofReal_iff hsum).mp hdist⟩

theorem coordinates_le_factor_mul_gauge {n : ℕ} {Z W : Type*} {T : Set Z} {hd d factor : ℝ}
    (po : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W)
    {w₁ w₂ : W} (hd₀ : 0 ≤ d) (hfactor : 0 ≤ factor)
    (hg : glueChartGauge n T hd po w₁ w₂ = ENNReal.ofReal d)
    (hchange : ∀ (j k : T)
      (u₁ u₂ v₁ v₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)),
      po j u₁ = po k v₁ → po j u₂ = po k v₂ →
      ‖(v₁ : EuclideanSpace ℝ (Fin n)) - (v₂ : EuclideanSpace ℝ (Fin n))‖ ≤
        factor * ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖)
    {k : T} {v₁ v₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)}
    (hv₁ : po k v₁ = w₁) (hv₂ : po k v₂ = w₂) :
    ‖(v₁ : EuclideanSpace ℝ (Fin n)) - (v₂ : EuclideanSpace ℝ (Fin n))‖ ≤ factor * d := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hden : 0 < factor + 1 := by linarith only [hfactor]
  have hquot : 0 < δ / (factor + 1) := div_pos hδ hden
  obtain ⟨j, u₁, u₂, hu₁, hu₂, hnorm⟩ := exists_coordinates_lt_of_gauge_eq po hd₀ hg hquot
  have hc := hchange j k u₁ u₂ v₁ v₂ (hu₁.trans hv₁.symm) (hu₂.trans hv₂.symm)
  have hm := mul_le_mul_of_nonneg_left hnorm.le hfactor
  have hcancel := div_mul_cancel₀ δ hden.ne'
  linarith only [hc, hm, hcancel, hquot]

theorem rho_nonneg_of_gauge_compatibility {ρ H : ℝ} {g : ℝ≥0∞}
    (hH : 0 ≤ H)
    (hsmall : g ≤ ENNReal.ofReal (2 * H) → ρ = g.toReal)
    (hcompat : ρ ≤ H → g = ENNReal.ofReal ρ) : 0 ≤ ρ := by
  by_cases hρ : ρ ≤ H
  · have hg : g ≤ ENNReal.ofReal (2 * H) := by
      rw [hcompat hρ]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hρ, hH])
    rw [hsmall hg]
    exact ENNReal.toReal_nonneg
  · linarith only [hρ, hH]

theorem shifted_color_radius {N : ℕ} {c₁ c₂ : Fin N} {t : ℝ}
    (ht : 0 ≤ t) (hcolor : c₁.succ < c₂.succ) :
    (2 - (((c₂.succ : Fin (N + 1)) : ℕ) - (1 : ℝ)) / (N + 1)) * t ≤
      (2 - 1 / (N + 1 : ℝ)) * t := by
  have hval : 2 ≤ c₂.succ.val := by
    change c₁.val + 1 < c₂.val + 1 at hcolor
    change 2 ≤ c₂.val + 1
    omega
  have hvalR : (2 : ℝ) ≤ (c₂.succ.val : ℝ) := by exact_mod_cast hval
  have hden : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hdiv : 1 / (N + 1 : ℝ) ≤ ((c₂.succ.val : ℝ) - 1) / (N + 1 : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hvalR]) hden.le
  apply mul_le_mul_of_nonneg_right _ ht
  linarith only [hdiv]

theorem shifted_overlap_image_bound {N : ℕ} {n : ℕ} {c₁ c₂ : Fin N} {t ε : ℝ}
    {z image : EuclideanSpace ℝ (Fin n)} (ht : 0 ≤ t)
    (hcolor : c₁.succ < c₂.succ)
    (hz : ‖z‖ < (2 - (((c₂.succ : Fin (N + 1)) : ℕ) - (1 : ℝ)) / (N + 1)) * t)
    (hdefect : ‖image - z‖ ≤ ε * t) (hε : ε ≤ 1 / (N + 1 : ℝ)) :
    ‖image‖ < 2 * t := by
  have hr := shifted_color_radius ht hcolor
  have he := mul_le_mul_of_nonneg_right hε ht
  have hn : ‖image‖ ≤ ‖image - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (image - z) z
  linarith only [hr, hz, he, hn, hdefect]

theorem old_position_of_coordinate_close {n : ℕ} {Z W : Type*} [MetricSpace Z]
    {k : Z} {εo εp H hd Ra C₂ d : ℝ} {hRo : 0 < Ra}
    {βo : Metric.ball k Ra → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra}
    {αo : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra → Metric.ball k Ra}
    {po : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W} {fo : W → Z}
    (hchartRa : 8 * hd ≤ Ra)
    (hold : IsGHChartPair n k εp Ra hRo βo αo)
    (haccuracy : εp * Ra ≤ 200 * εo * H)
    (hposition : ∀ (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd))
      (u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra),
      (u' : EuclideanSpace ℝ (Fin n)) = (u : EuclideanSpace ℝ (Fin n)) →
      dist (fo (po u)) (αo u' : Z) ≤ C₂ * εo * H)
    (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)) (p : Metric.ball k Ra)
    (hu : dist (u : EuclideanSpace ℝ (Fin n)) (βo p : EuclideanSpace ℝ (Fin n)) ≤ d) :
    dist (fo (po u)) (p : Z) ≤ d + (C₂ + 4000) * εo * H := by
  let u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra :=
    ⟨u, Metric.ball_subset_ball hchartRa u.property⟩
  have hpos := hposition u u' rfl
  have ha := (abs_le.mp (hold.2.2.1 u' (βo p))).2
  have hi := hold.2.2.2.2.2.1 p
  have ht₁ := dist_triangle (fo (po u)) (αo u' : Z) (p : Z)
  have ht₂ := dist_triangle (αo u' : Z) (αo (βo p) : Z) (p : Z)
  change dist (αo u' : Z) (αo (βo p) : Z) -
    dist (u : EuclideanSpace ℝ (Fin n)) (βo p : EuclideanSpace ℝ (Fin n)) ≤ _ at ha
  change dist (αo (βo p) : Z) (p : Z) ≤ _ at hi
  linarith only [hpos, ha, hi, ht₁, ht₂, hu, haccuracy]

theorem transportedChart_position {n : ℕ} {Z W : Type*} [MetricSpace Z]
    {j k : Z} {εo εn εp H hd Ra Dc Cr C₂ : ℝ} {hRo : 0 < Ra} {hRn : 0 < 100 * H}
    {βo : Metric.ball k Ra → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra}
    {αo : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra → Metric.ball k Ra}
    {βn : Metric.ball j (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H)}
    {αn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j (100 * H)}
    (po : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W) (fo : W → Z)
    (hH : 0 < H) (hoffset : dist j k ≤ Dc) (hRa : Dc + 21 * H ≤ Ra)
    (hsmall : 2800 * εn ≤ 1) (hchartRa : 8 * hd ≤ Ra)
    (hdom : Dc + 5 * H ≤ 8 * hd)
    (hold : IsGHChartPair n k εp Ra hRo βo αo)
    (hnew : IsGHChartPair n j εn (100 * H) hRn βn αn)
    (haccuracy : εp * Ra ≤ 200 * εo * H)
    (hsmall₀ : 2800 * εn + 2400 * εo ≤ 1)
    (K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hK : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H),
      dist (K x) (compositeMap βo αn hH hoffset hRa hsmall hnew x) ≤ Cr * (εo + εn) * H)
    (hKzero : ‖K 0‖ ≤ Dc + (2800 * εn + 2400 * εo) * H)
    (hposition : ∀ (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd))
      (u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra),
      (u' : EuclideanSpace ℝ (Fin n)) = (u : EuclideanSpace ℝ (Fin n)) →
      dist (fo (po u)) (αo u' : Z) ≤ C₂ * εo * H)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H)) :
    dist (fo (transportedChart po K hH hKzero hsmall₀ hdom x))
        (αn ⟨x, Metric.ball_subset_ball (by linarith only [hH]) x.property⟩ : Z) ≤
      (Cr * (εo + εn) + (C₂ + 4000) * εo) * H := by
  let y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H) :=
    ⟨x, Metric.ball_subset_ball (by linarith only [hH]) x.property⟩
  let p : Metric.ball k Ra :=
    ⟨αn ⟨x, Metric.ball_subset_ball (by linarith only [hH]) x.property⟩,
      composite_domain hH hoffset hRa hsmall hnew y⟩
  let u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) :=
    ⟨K x, isometry_chart_domain K hH hKzero hsmall₀ hdom x⟩
  have hk := hK y
  change dist (u : EuclideanSpace ℝ (Fin n)) (βo p : EuclideanSpace ℝ (Fin n)) ≤ _ at hk
  have hb := old_position_of_coordinate_close hchartRa hold haccuracy hposition u p hk
  change dist (fo (po u)) (p : Z) ≤ _
  linarith only [hb]

theorem centers_close_of_chart_overlap {n : ℕ} {Z W : Type*} [MetricSpace Z]
    {j k : Z} {H error : ℝ} {ϕ ψ : EuclideanSpace ℝ (Fin n) → W} {fo : W → Z}
    (hH : 0 < H) (herror : 2 * error ≤ 1)
    (hϕ : ∀ x ∈ Metric.ball 0 (4 * H), dist (fo (ϕ x)) j ≤ ‖x‖ + error * H)
    (hψ : ∀ x ∈ Metric.ball 0 (4 * H), dist (fo (ψ x)) k ≤ ‖x‖ + error * H)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 (4 * H)) (hy : y ∈ Metric.ball 0 (4 * H))
    (hxy : ϕ x = ψ y) : dist j k < 9 * H := by
  have hj := hϕ x hx
  have hk := hψ y hy
  rw [hxy] at hj
  have ht := dist_triangle j (fo (ψ y)) k
  rw [dist_comm j (fo (ψ y))] at ht
  have hs := mul_le_mul_of_nonneg_right herror hH.le
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  linarith only [hj, hk, ht, hs, hx, hy]

theorem same_color_images_disjoint {n N : ℕ} {Z W : Type*} [MetricSpace Z]
    {T : Set Z} {G : SimpleGraph T} {c : T → Fin N} {H error : ℝ}
    (ϕ : T → EuclideanSpace ℝ (Fin n) → W) (fo : W → Z)
    (hH : 0 < H) (herror : 2 * error ≤ 1)
    (hposition : ∀ j x, x ∈ Metric.ball 0 (4 * H) →
      dist (fo (ϕ j x)) (j : Z) ≤ ‖x‖ + error * H)
    (hgraph : ∀ j k : T, G.Adj j k ↔ j ≠ k ∧ dist (j : Z) (k : Z) < 30 * (H / 2))
    (hproper : ∀ j k : T, G.Adj j k → c j ≠ c k)
    (j k : T) (hjk : j ≠ k) (hcolor : (c j).succ = (c k).succ) :
    Disjoint (ϕ j '' Metric.ball 0 (4 * H)) (ϕ k '' Metric.ball 0 (4 * H)) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨x, hx, hxw⟩ ⟨y, hy, hyw⟩
  have hd := centers_close_of_chart_overlap hH herror (hposition j) (hposition k)
    hx hy (hxw.trans hyw.symm)
  have hadj : G.Adj j k := (hgraph j k).mpr ⟨hjk, by linarith only [hd, hH]⟩
  exact hproper j k hadj ((Fin.succ_injective N) hcolor)

theorem exists_rigidity_smallness {Cr C₂ : ℝ} (hCr : 0 ≤ Cr) (hC₂ : 0 ≤ C₂) :
    ∃ ε₄ : ℝ, 0 < ε₄ ∧
      ∀ εo εn : ℝ, 0 ≤ εo → 0 < εn → εo ≤ ε₄ → εn ≤ ε₄ →
        2800 * εn ≤ 1 ∧
        100 * (εo + εn) < 1 ∧
        2800 * εn + 2400 * εo ≤ 1 ∧
        C₂ * εo + 1200 * εn ≤ 1 / 4 ∧
        Cr * (εo + εn) + 1600 * εo + 800 * εn ≤ 1 / 4 ∧
        2 * (Cr * (εo + εn) + (C₂ + 4000) * εo + 2800 * εn) ≤ 1 := by
  let B : ℝ := 1 + Cr + C₂
  have hB : 0 < B := by dsimp only [B]; linarith only [hCr, hC₂]
  refine ⟨1 / (20000 * B), by positivity, ?_⟩
  intro εo εn heo hen ho hn
  have hE : 0 < εo + εn := add_pos_of_nonneg_of_pos heo hen
  have hsum := add_le_add ho hn
  have hmul := mul_le_mul_of_nonneg_left hsum hB.le
  have hc : B * (1 / (20000 * B) + 1 / (20000 * B)) = 1 / 10000 := by
    field_simp; ring
  rw [hc] at hmul
  have hextra := mul_nonneg (add_nonneg hCr hC₂) hE.le
  have hextraCr := mul_nonneg (show 0 ≤ 1 + C₂ by linarith only [hC₂]) hE.le
  have hextraC₂ := mul_nonneg (show 0 ≤ 1 + Cr by linarith only [hCr]) hE.le
  have hC₂n := mul_nonneg hC₂ hen.le
  have hEbound : εo + εn ≤ 1 / 10000 := by
    dsimp only [B] at hmul
    linarith only [hmul, hextra]
  have hCrbound : Cr * (εo + εn) ≤ 1 / 10000 := by
    dsimp only [B] at hmul
    linarith only [hmul, hextraCr]
  have hC₂bound : C₂ * εo ≤ 1 / 10000 := by
    dsimp only [B] at hmul
    linarith only [hmul, hextraC₂, hC₂n]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals linarith only [hEbound, hCrbound, hC₂bound, heo, hen]

noncomputable def extendChart {n : ℕ} {W : Type*} {r : ℝ} (hr : 0 < r)
    (p : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → W)
    (x : EuclideanSpace ℝ (Fin n)) : W := by
  classical
  exact if hx : x ∈ Metric.ball 0 r then p ⟨x, hx⟩ else p ⟨0, Metric.mem_ball_self hr⟩

theorem extendChart_apply {n : ℕ} {W : Type*} {r : ℝ} (hr : 0 < r)
    (p : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → W)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) : extendChart hr p x = p x := by
  classical
  simp only [extendChart, dite_eq_left x.property]

theorem extendChart_injOn {n : ℕ} {W : Type*} {r : ℝ} (hr : 0 < r)
    (p : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → W)
    (hp : Function.Injective p) : Set.InjOn (extendChart hr p) (Metric.ball 0 r) := by
  intro x hx y hy hxy
  have heq : p ⟨x, hx⟩ = p ⟨y, hy⟩ := by
    rw [← extendChart_apply hr p ⟨x, hx⟩, ← extendChart_apply hr p ⟨y, hy⟩]
    exact hxy
  exact congrArg Subtype.val (hp heq)

theorem glued_map_injOn_chart_image {n : ℕ} {W W' : Type*} {t : ℝ}
    (ϕ : EuclideanSpace ℝ (Fin n) → W) (ψ : EuclideanSpace ℝ (Fin n) → W')
    (h : W → W') (Hs : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hψ : Set.InjOn ψ (Metric.ball 0 (2 * t)))
    (hchart : ∀ x, ‖x‖ < t → ‖Hs x‖ < 2 * t ∧ h (ϕ x) = ψ (Hs x)) :
    Set.InjOn h (ϕ '' Metric.ball 0 t) := by
  rintro w₁ ⟨x, hx, rfl⟩ w₂ ⟨y, hy, rfl⟩ hxy
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  obtain ⟨hxHs, hxform⟩ := hchart x hx
  obtain ⟨hyHs, hyform⟩ := hchart y hy
  rw [hxform, hyform] at hxy
  have hxmem : Hs x ∈ Metric.ball 0 (2 * t) := by
    rwa [Metric.mem_ball, dist_zero_right]
  have hymem : Hs y ∈ Metric.ball 0 (2 * t) := by
    rwa [Metric.mem_ball, dist_zero_right]
  exact congrArg ϕ (Hs.injective (hψ hxmem hymem hxy))

theorem dist_le_mul_of_derivative_sub_id_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {ε : ℝ} (hε : 0 ≤ ε) (hf : Differentiable ℝ f)
    (hbound : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ ε)
    (x y : E) : dist (f x) (f y) ≤ (1 + ε) * dist x y := by
  have hLip := lipschitzWith_sub_id_of_derivative_bound f ⟨ε, hε⟩ hf hbound
  have hdist := hLip.dist_le_mul x y
  change dist (f x - x) (f y - y) ≤ ε * dist x y at hdist
  have hdecomp : f x - f y = ((f x - x) - (f y - y)) + (x - y) := by abel
  simp only [dist_eq_norm] at hdist ⊢
  rw [hdecomp]
  have ht := norm_add_le ((f x - x) - (f y - y)) (x - y)
  linarith only [hdist, ht]

theorem distance_error_of_movement {Z : Type*} [MetricSpace Z]
    {o₁ o₂ n₁ n₂ : Z} {a b do' dn' movement : ℝ}
    (ho : |a - dist o₁ o₂| ≤ do') (hn : |b - dist n₁ n₂| ≤ dn')
    (h₁ : dist n₁ o₁ ≤ movement) (h₂ : dist n₂ o₂ ≤ movement) :
    |b - a| ≤ do' + dn' + 2 * movement := by
  have ht₁ := dist_triangle n₁ o₁ n₂
  have ht₂ := dist_triangle o₁ o₂ n₂
  have ht₃ := dist_triangle o₁ n₁ o₂
  have ht₄ := dist_triangle n₁ n₂ o₂
  rw [dist_comm o₂ n₂] at ht₂
  rw [dist_comm o₁ n₁] at ht₃
  obtain ⟨ho₁, ho₂⟩ := abs_le.mp ho
  obtain ⟨hn₁, hn₂⟩ := abs_le.mp hn
  apply abs_le.mpr
  constructor <;> linarith only [ht₁, ht₂, ht₃, ht₄, h₁, h₂, ho₁, ho₂, hn₁, hn₂]

theorem multiplicative_of_large_additive {a b H η : ℝ}
    (hH : 0 < H) (hη : 0 ≤ η) (hηone : η ≤ 1) (ha : H / 2 ≤ a)
    (herror : |b - a| ≤ η * H / 20) :
    (1 + η)⁻¹ * a ≤ b ∧ b ≤ (1 + η) * a := by
  have ha₀ : 0 ≤ a := by linarith only [hH, ha]
  have hηa := mul_nonneg hη ha₀
  have hηHa := mul_le_mul_of_nonneg_left ha hη
  have herr : |b - a| ≤ η * a / 10 := by linarith only [herror, hηHa]
  obtain ⟨herr₁, herr₂⟩ := abs_le.mp herr
  have hηasmall := mul_le_mul_of_nonneg_right hηone ha₀
  have hb : a / 2 ≤ b := by linarith only [herr₁, hηasmall, ha₀]
  have hηb := mul_le_mul_of_nonneg_left hb hη
  have hfactor : 0 < 1 + η := by linarith only [hη]
  refine ⟨(inv_mul_le_iff₀ hfactor).mpr ?_, ?_⟩
  · linarith only [herr₁, hηb, hηa]
  · linarith only [herr₂, hηa]

theorem inverse_coordinate_medium {n : ℕ} {Z : Type*} [MetricSpace Z]
    {j k : Z} {εo εn εp H Ra Dc Cr C₂ : ℝ} {hRo : 0 < Ra} {hRn : 0 < 100 * H}
    {βo : Metric.ball k Ra → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra}
    {αo : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra → Metric.ball k Ra}
    {βn : Metric.ball j (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H)}
    {αn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j (100 * H)}
    (hH : 0 < H) (hoffset : dist j k ≤ Dc) (hRa : Dc + 21 * H ≤ Ra)
    (hsmall : 2800 * εn ≤ 1) (hen : 0 ≤ εn)
    (hold : IsGHChartPair n k εp Ra hRo βo αo)
    (hnew : IsGHChartPair n j εn (100 * H) hRn βn αn)
    (haccuracy : εp * Ra ≤ 200 * εo * H)
    (hsmall₁ : C₂ * εo + 1200 * εn ≤ 1 / 4)
    (hsmall₂ : Cr * (εo + εn) + 1600 * εo + 800 * εn ≤ 1 / 4)
    (K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hK : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H),
      dist (K x) (compositeMap βo αn hH hoffset hRa hsmall hnew x) ≤ Cr * (εo + εn) * H)
    (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra)
    (hposition : dist (αo u : Z) j < 5 * H / 4 + C₂ * εo * H) :
    ‖K.symm u‖ < 7 * H / 4 := by
  have hs₁ := mul_le_mul_of_nonneg_right hsmall₁ hH.le
  have hs₂ := mul_le_mul_of_nonneg_right hsmall₂ hH.le
  have henH := mul_nonneg hen hH.le
  have hposdom : dist (αo u : Z) j < 100 * H := by
    linarith only [hposition, hs₁, henH, hH]
  let p : Metric.ball j (100 * H) := ⟨αo u, hposdom⟩
  have hrad := hnew.2.2.2.2.2.2.2.2.2 p
  have hynorm : ‖(βn p : EuclideanSpace ℝ (Fin n))‖ < 3 * H / 2 := by
    change ‖(βn p : EuclideanSpace ℝ (Fin n))‖ ≤ dist (αo u : Z) j + _ at hrad
    linarith only [hrad, hposition, hs₁]
  let y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H) :=
    ⟨βn p, by rw [Metric.mem_ball, dist_zero_right]; linarith only [hynorm, hH]⟩
  have hinv := inverse_coordinate_estimate hH hoffset hRa hsmall hold hnew haccuracy
    K hK u p rfl y rfl
  have htri := dist_triangle (K.symm (u : EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) 0
  simp only [dist_zero_right] at htri
  have hynorm' : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 3 * H / 2 := hynorm
  linarith only [hinv, htri, hynorm', hs₂]

theorem simultaneous_transport_charts {n : ℕ} {Z W : Type*} [MetricSpace Z]
    {z₀ : Z} {εo εn εp s H hd Ra Rl Dc Cr C₂ : ℝ}
    {hRo : 0 < Ra} {hRn : 0 < 100 * H}
    (To Tn : Set Z)
    (βo : (k : To) → Metric.ball (k : Z) Ra → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra)
    (αo : (k : To) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra → Metric.ball (k : Z) Ra)
    (βn : (j : Tn) → Metric.ball (j : Z) (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H))
    (αn : (j : Tn) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball (j : Z) (100 * H))
    (po : (k : To) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W)
    (fo : W → Z) (hH : 0 < H) (hen : 0 ≤ εn)
    (hchartRa : 8 * hd ≤ Ra) (hRa : Dc + 21 * H ≤ Ra)
    (hdom : Dc + 5 * H ≤ 8 * hd) (hmargin : Dc + 2 * H ≤ Rl * H)
    (haccuracy : εp * Ra ≤ 200 * εo * H)
    (hsmall : 2800 * εn ≤ 1) (hsmall₀ : 2800 * εn + 2400 * εo ≤ 1)
    (hsmall₁ : C₂ * εo + 1200 * εn ≤ 1 / 4)
    (hsmall₂ : Cr * (εo + εn) + 1600 * εo + 800 * εn ≤ 1 / 4)
    (hold : ∀ k : To, IsGHChartPair n (k : Z) εp Ra hRo (βo k) (αo k))
    (hnew : ∀ j : Tn, IsGHChartPair n (j : Z) εn (100 * H) hRn (βn j) (αn j))
    (hinjold : ∀ k : To, Function.Injective (po k))
    (hposition : ∀ (k : To) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd))
      (u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra),
      (u' : EuclideanSpace ℝ (Fin n)) = (u : EuclideanSpace ℝ (Fin n)) →
      dist (fo (po k u)) (αo k u' : Z) ≤ C₂ * εo * H)
    (hloc : ∀ (k : To) (w : W) (r : ℝ), r < Rl → dist (fo w) (k : Z) < r * H →
      ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd),
        po k u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (r + C₂ * εo) * H)
    (hdense : ∀ x ∈ Metric.closedBall z₀ s, ∃ j ∈ Tn, dist x j < H / 2)
    (hoffset : ∀ j : Tn, ∃ k : To, dist (j : Z) (k : Z) ≤ Dc)
    (hrigid : ∀ (j : Tn) (k : To) (hc : dist (j : Z) (k : Z) ≤ Dc),
      ∃ K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        (∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H),
          dist (K x) (compositeMap (βo k) (αn j) hH hc hRa hsmall (hnew j) x) ≤
            Cr * (εo + εn) * H) ∧
        ‖K 0‖ ≤ Dc + (2800 * εn + 2400 * εo) * H) :
    ∃ (center : Tn → To) (hc : ∀ j : Tn, dist (j : Z) (center j : Z) ≤ Dc)
      (K : Tn → EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
      (hz : ∀ j, ‖K j 0‖ ≤ Dc + (2800 * εn + 2400 * εo) * H)
      (ϕ : Tn → EuclideanSpace ℝ (Fin n) → W),
      (∀ (j : Tn) (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H)),
        ϕ j x = transportedChart (po (center j)) (K j) hH (hz j) hsmall₀ hdom x) ∧
      (∀ j, Set.InjOn (ϕ j) (Metric.ball 0 (4 * H))) ∧
      (∀ w : W, fo w ∈ Metric.closedBall z₀ s →
        ∃ (j : Tn) (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H)),
          ϕ j x = w ∧ ‖(x : EuclideanSpace ℝ (Fin n))‖ < H ∧ dist (fo w) (j : Z) < H / 2) ∧
      (∀ (j : Tn) (w : W), dist (fo w) (j : Z) < 5 * H / 4 →
        ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ < 7 * H / 4 ∧ ϕ j x = w) ∧
      (∀ (j : Tn) (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H)),
        dist (fo (ϕ j x))
          (αn j ⟨x, Metric.ball_subset_ball (by linarith only [hH]) x.property⟩ : Z) ≤
          (Cr * (εo + εn) + (C₂ + 4000) * εo) * H) ∧
      (∀ j x, x ∈ Metric.ball 0 (4 * H) → dist (fo (ϕ j x)) (j : Z) ≤
        ‖x‖ + (Cr * (εo + εn) + (C₂ + 4000) * εo + 2800 * εn) * H) ∧
      (∀ (j : Tn) (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H)),
        dist (K j x) (compositeMap (βo (center j)) (αn j) hH (hc j) hRa hsmall (hnew j) x) ≤
          Cr * (εo + εn) * H) := by
  classical
  obtain ⟨center, hc⟩ := exists_center_assignment hoffset
  choose K hK hz using fun j : Tn => hrigid j (center j) (hc j)
  let q (j : Tn) := transportedChart (po (center j)) (K j) hH (hz j) hsmall₀ hdom
  have h4H : 0 < 4 * H := by positivity
  let ϕ (j : Tn) := extendChart h4H (q j)
  have hform (j : Tn) (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H)) :
      ϕ j x = q j x := extendChart_apply h4H (q j) x
  refine ⟨center, hc, K, hz, ϕ, hform, ?_, ?_, ?_, ?_, ?_, hK⟩
  · intro j
    exact extendChart_injOn h4H (q j)
      (transportedChart_injective (po (center j)) (K j) hH (hz j) hsmall₀ hdom (hinjold _))
  · intro w hw
    obtain ⟨j, hj, hwj⟩ := hdense (fo w) hw
    let index : Tn := ⟨j, hj⟩
    obtain ⟨x, hx, hxnorm⟩ := transportedChart_covers_near_center (po (center index)) fo
      hH (hc index) hRa hsmall hen hchartRa hdom hmargin (hold _) (hnew _) haccuracy
      hsmall₀ hsmall₁ hsmall₂ (K index) (hK index) (hz index) (hposition _) (hloc _) w hwj
    exact ⟨index, x, (hform index x).trans hx, hxnorm, hwj⟩
  · intro j w hw
    have hrl : (Dc + 3 * H / 2) / H < Rl :=
      (div_lt_iff₀ hH).mpr (by linarith only [hmargin, hH])
    have ht := dist_triangle (fo w) (j : Z) (center j : Z)
    have hdist : dist (fo w) (center j : Z) < (Dc + 3 * H / 2) / H * H := by
      rw [div_mul_cancel₀ _ hH.ne']
      linarith only [ht, hc j, hw, hH]
    obtain ⟨u, hu, _⟩ := hloc (center j) w ((Dc + 3 * H / 2) / H) hrl hdist
    let u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra :=
      ⟨u, Metric.ball_subset_ball hchartRa u.property⟩
    have hp := hposition (center j) u u' rfl
    rw [hu] at hp
    have ht' := dist_triangle (αo (center j) u' : Z) (fo w) (j : Z)
    rw [dist_comm (αo (center j) u' : Z) (fo w)] at ht'
    have hpj : dist (αo (center j) u' : Z) (j : Z) < 5 * H / 4 + C₂ * εo * H := by
      linarith only [ht', hp, hw]
    have hi := inverse_coordinate_medium hH (hc j) hRa hsmall hen (hold _) (hnew _)
      haccuracy hsmall₁ hsmall₂ (K j) (hK j) u' hpj
    let x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H) :=
      ⟨(K j).symm u', by rw [Metric.mem_ball, dist_zero_right]; linarith only [hi, hH]⟩
    refine ⟨x, hi, ?_⟩
    rw [hform]
    change po (center j) ⟨K j ((K j).symm u'), _⟩ = w
    have heq : (⟨K j ((K j).symm u'), isometry_chart_domain (K j) hH (hz j) hsmall₀ hdom x⟩ :
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)) = u :=
      by
        apply Subtype.ext
        exact (K j).apply_symm_apply (u : EuclideanSpace ℝ (Fin n))
    exact (congrArg (po (center j)) heq).trans hu
  · intro j x
    rw [hform]
    exact transportedChart_position (po (center j)) fo hH (hc j) hRa hsmall hchartRa hdom
      (hold _) (hnew _) haccuracy hsmall₀ (K j) (hK j) (hz j) (hposition _) x
  · intro j x hx
    let xb : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H) := ⟨x, hx⟩
    have hp := transportedChart_position (po (center j)) fo hH (hc j) hRa hsmall hchartRa hdom
      (hold _) (hnew _) haccuracy hsmall₀ (K j) (hK j) (hz j) (hposition _) xb
    change dist (fo (q j xb)) _ ≤ _ at hp
    rw [← hform j xb] at hp
    have hn := (hnew j).2.2.2.2.2.2.2.2.1
      ⟨x, Metric.ball_subset_ball (by linarith only [hH]) hx⟩
    have ht := dist_triangle (fo (ϕ j x))
      (αn j ⟨x, Metric.ball_subset_ball (by linarith only [hH]) hx⟩ : Z) (j : Z)
    change dist (αn j ⟨x, Metric.ball_subset_ball (by linarith only [hH]) hx⟩ : Z) (j : Z) ≤
      ‖x‖ + 28 * εn * (100 * H) at hn
    linarith only [hp, hn, ht]

theorem isometry_exact_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : E ≃ᵢ E) {H ε : ℝ} (hH : 0 < H) (hε : 0 ≤ ε) :
    ∀ x, ‖I x - I x‖ ≤ ε * H ∧
      ‖fderiv ℝ (I : E → E) x - fderiv ℝ (I : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ (I : E → E)) x‖ ≤ ε / H := by
  obtain ⟨_, _, hsecond⟩ := isometryEquiv_contDiff_fderiv I ∞
  intro x
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sub_self, norm_zero] using mul_nonneg hε hH.le
  · simpa only [sub_self, norm_zero] using hε
  · rw [hsecond x, norm_zero]
    exact div_nonneg hε hH.le

theorem second_derivative_bound_of_isometry_defect {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (I : E ≃ᵢ E) (x : E) {b : ℝ}
    (hbound : ‖fderiv ℝ (fderiv ℝ f) x -
      fderiv ℝ (fderiv ℝ (I : E → E)) x‖ ≤ b) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ b := by
  obtain ⟨_, _, hzero⟩ := isometryEquiv_contDiff_fderiv I ∞
  simpa only [hzero x, sub_zero] using hbound

theorem conjugate_near_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (I L R : E ≃ᵢ E) {H ε : ℝ}
    (hH : 0 < H) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 100)
    (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ x, ‖f x - I x‖ ≤ ε * H ∧
      ‖fderiv ℝ f x - fderiv ℝ (I : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε / H) :
    ContDiff ℝ ∞ (fun x => L.symm (f (R x))) ∧
      ∀ x, ‖L.symm (f (R x)) - L.symm (I (R x))‖ ≤ 12 * ε * H ∧
        ‖fderiv ℝ (fun y => L.symm (f (R y))) x -
          fderiv ℝ (fun y => L.symm (I (R y))) x‖ ≤ 18 * ε ∧
        ‖fderiv ℝ (fderiv ℝ (fun y => L.symm (f (R y)))) x‖ ≤ 36 * ε / H := by
  obtain ⟨hR, _, _⟩ := isometryEquiv_contDiff_fderiv R ∞
  obtain ⟨hL, _, _⟩ := isometryEquiv_contDiff_fderiv L.symm ∞
  have he1 : ε ≤ 1 := by linarith only [hsmall]
  obtain ⟨hcomp, hcompbound⟩ := contDiff_and_bounds_comp_near_isometries
    (R : E → E) f R I H ε hH hε he1
    (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) (isometry_exact_bounds R hH hε) hbound
  let J : E ≃ᵢ E := R.trans I
  have he6 : 0 ≤ 6 * ε := by positivity
  have he6one : 6 * ε ≤ 1 := by linarith only [hsmall]
  have hfirst : ∀ x, ‖f (R x) - J x‖ ≤ (6 * ε) * H ∧
      ‖fderiv ℝ (fun y => f (R y)) x - fderiv ℝ (J : E → E) x‖ ≤ 6 * ε ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => f (R y))) x‖ ≤ (6 * ε) / H := by
    intro x
    obtain ⟨hb₀, hb₁, hb₂⟩ := hcompbound x
    have hεH := mul_nonneg hε hH.le
    refine ⟨?_, ?_, hb₂⟩
    · change ‖f (R x) - I (R x)‖ ≤ _
      linarith only [hb₀, hεH]
    · change ‖fderiv ℝ (fun y => f (R y)) x - fderiv ℝ (fun y => I (R y)) x‖ ≤ _
      linarith only [hb₁, hε]
  obtain ⟨_, hfinal⟩ := contDiff_and_bounds_comp_near_isometries
    (fun y => f (R y)) (L.symm : E → E) J L.symm H (6 * ε) hH he6 he6one
    hcomp (hL.of_le (by norm_num)) hfirst (isometry_exact_bounds L.symm hH he6)
  refine ⟨hL.comp (hf.comp hR), ?_⟩
  intro x
  obtain ⟨hb₀, hb₁, hb₂⟩ := hfinal x
  refine ⟨?_, ?_, ?_⟩
  · change ‖L.symm (f (R x)) - L.symm (I (R x))‖ ≤ 2 * (6 * ε) * H at hb₀
    linarith only [hb₀]
  · change ‖fderiv ℝ (fun y => L.symm (f (R y))) x -
      fderiv ℝ (fun y => L.symm (I (R y))) x‖ ≤ 3 * (6 * ε) at hb₁
    linarith only [hb₁]
  · convert hb₂ using 1; ring

noncomputable def oldTransition {ι E : Type*} (G : SimpleGraph ι)
    (F : (a b : ι) → G.Adj a b → E ≃ E) (a b : ι) : E ≃ E := by
  classical
  exact if hab : G.Adj a b then F a b hab else Equiv.refl E

noncomputable def oldIsometry {ι E : Type*} [PseudoMetricSpace E] (G : SimpleGraph ι)
    (A : (a b : ι) → G.Adj a b → E ≃ᵢ E) (a b : ι) : E ≃ᵢ E := by
  classical
  exact if hab : G.Adj a b then A a b hab else IsometryEquiv.refl E

theorem oldTransition_reciprocal {ι E : Type*} (G : SimpleGraph ι)
    (F : {F : (a b : ι) → G.Adj a b → E ≃ E //
      ∀ (a b : ι) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (a b : ι) : oldTransition G F.val b a = (oldTransition G F.val a b).symm := by
  classical
  by_cases hab : G.Adj a b
  · simp only [oldTransition, dite_eq_left hab, dite_eq_left hab.symm]
    exact F.property a b hab
  · have hba : ¬G.Adj b a := fun h => hab h.symm
    simp only [oldTransition, dite_eq_right hab, dite_eq_right hba, Equiv.refl_symm]

theorem oldTransition_smooth_bounds {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : SimpleGraph ι)
    (F : (a b : ι) → G.Adj a b → E ≃ E)
    (A : (a b : ι) → G.Adj a b → E ≃ᵢ E)
    {H ε : ℝ} (hH : 0 < H) (hε : 0 ≤ ε)
    (hsmooth : ∀ a b hab, ContDiff ℝ ∞ (F a b hab : E → E))
    (hclose : ∀ a b hab x, ‖F a b hab x - A a b hab x‖ ≤ ε * H ∧
      ‖fderiv ℝ (F a b hab : E → E) x - fderiv ℝ (A a b hab : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ (F a b hab : E → E)) x -
        fderiv ℝ (fderiv ℝ (A a b hab : E → E)) x‖ ≤ ε / H)
    (a b : ι) :
    ContDiff ℝ ∞ (oldTransition G F a b : E → E) ∧
      ∀ x, ‖oldTransition G F a b x - oldIsometry G A a b x‖ ≤ ε * H ∧
        ‖fderiv ℝ (oldTransition G F a b : E → E) x -
          fderiv ℝ (oldIsometry G A a b : E → E) x‖ ≤ ε ∧
        ‖fderiv ℝ (fderiv ℝ (oldTransition G F a b : E → E)) x‖ ≤ ε / H := by
  classical
  by_cases hab : G.Adj a b
  · simp only [oldTransition, oldIsometry, dite_eq_left hab]
    refine ⟨hsmooth a b hab, ?_⟩
    intro x
    obtain ⟨h₀, h₁, h₂⟩ := hclose a b hab x
    obtain ⟨_, _, hAzero⟩ := isometryEquiv_contDiff_fderiv (A a b hab) ∞
    rw [hAzero x, sub_zero] at h₂
    exact ⟨h₀, h₁, h₂⟩
  · simp only [oldTransition, oldIsometry, dite_eq_right hab]
    exact ⟨contDiff_id, isometry_exact_bounds (IsometryEquiv.refl E) hH hε⟩

noncomputable def overlapEquiv {ι ι' E : Type*} [PseudoMetricSpace E]
    (G : SimpleGraph ι) (F : (a b : ι) → G.Adj a b → E ≃ E)
    (center : ι' → ι) (K : ι' → E ≃ᵢ E) (j k : ι') : E ≃ E :=
  (((K k).toEquiv.trans (oldTransition G F (center j) (center k))).trans (K j).symm.toEquiv)

theorem overlapEquiv_inverse {ι ι' E : Type*} [PseudoMetricSpace E]
    (G : SimpleGraph ι)
    (F : {F : (a b : ι) → G.Adj a b → E ≃ E //
      ∀ (a b : ι) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (center : ι' → ι) (K : ι' → E ≃ᵢ E) (j k : ι') (x : E) :
    overlapEquiv G F.val center K k j (overlapEquiv G F.val center K j k x) = x := by
  change (K k).symm (oldTransition G F.val (center k) (center j)
    ((K j) ((K j).symm (oldTransition G F.val (center j) (center k) ((K k) x))))) = x
  rw [(K j).apply_symm_apply, oldTransition_reciprocal G F (center j) (center k),
    Equiv.symm_apply_apply, (K k).symm_apply_apply]

theorem old_chart_eq_transition {n : ℕ} {ι W : Type*} {r : ℝ}
    (G : SimpleGraph ι) (F : (a b : ι) → G.Adj a b → EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (p : ι → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → W)
    (hrel : ∀ (a b : ι) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r),
      p a u = p b v ↔ (a = b ∧ u = v) ∨ ∃ hab : G.Adj b a, F b a hab u = v)
    {a b : ι} {u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r}
    (heq : p a u = p b v) :
    oldTransition G F b a u = (v : EuclideanSpace ℝ (Fin n)) := by
  classical
  rcases (hrel a b u v).mp heq with ⟨rfl, rfl⟩ | ⟨hab, hmap⟩
  · simp only [oldTransition, dite_eq_right G.irrefl, Equiv.refl_apply]
  · simpa only [oldTransition, dite_eq_left hab] using hmap

theorem old_chart_eq_of_transition {n : ℕ} {ι W : Type*} {r : ℝ}
    (G : SimpleGraph ι) (F : (a b : ι) → G.Adj a b → EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (p : ι → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → W)
    (hrel : ∀ (a b : ι) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r),
      p a u = p b v ↔ (a = b ∧ u = v) ∨ ∃ hab : G.Adj b a, F b a hab u = v)
    {a b : ι} (hpair : a = b ∨ G.Adj b a)
    {u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r}
    (heq : oldTransition G F b a u = (v : EuclideanSpace ℝ (Fin n))) : p a u = p b v := by
  classical
  apply (hrel a b u v).mpr
  by_cases hab : G.Adj b a
  · right
    exact ⟨hab, by simpa only [oldTransition, dite_eq_left hab] using heq⟩
  · have heqab : a = b := hpair.resolve_right hab
    subst b
    left
    refine ⟨rfl, Subtype.ext ?_⟩
    simpa only [oldTransition, dite_eq_right hab, Equiv.refl_apply] using heq

theorem overlap_domain_alternative {n : ℕ} {ι ι' W : Type*} {r R : ℝ}
    (G : SimpleGraph ι) (F : (a b : ι) → G.Adj a b → EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (p : ι → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R → W)
    (hrel : ∀ (a b : ι) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R),
      p a u = p b v ↔ (a = b ∧ u = v) ∨ ∃ hab : G.Adj b a, F b a hab u = v)
    (center : ι' → ι) (K : ι' → EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (dom : ∀ j x, x ∈ Metric.ball 0 r → K j x ∈ Metric.ball 0 R)
    (ϕ : ι' → EuclideanSpace ℝ (Fin n) → W)
    (hform : ∀ j (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r),
      ϕ j x = p (center j) ⟨K j x, dom j x x.property⟩) (j k : ι') :
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ϕ j y ≠ ϕ k x) ∨
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      (overlapEquiv G F center K j k x ∈ Metric.ball 0 r ↔
        ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ϕ j y = ϕ k x) ∧
      (overlapEquiv G F center K j k x ∈ Metric.ball 0 r →
        ϕ j (overlapEquiv G F center K j k x) = ϕ k x)) := by
  classical
  by_cases hpair : center j = center k ∨ G.Adj (center j) (center k)
  · right
    intro x hx
    have hcoord (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Metric.ball 0 r) :
        ϕ j y = ϕ k x ↔ overlapEquiv G F center K j k x = y := by
      constructor
      · intro heq
        have heq' : p (center k) ⟨K k x, dom k x hx⟩ =
            p (center j) ⟨K j y, dom j y hy⟩ := by
          rw [← hform k ⟨x, hx⟩, ← hform j ⟨y, hy⟩]
          exact heq.symm
        have hc := old_chart_eq_transition G F p hrel heq'
        change (K j).symm (oldTransition G F (center j) (center k) (K k x)) = y
        rw [hc, (K j).symm_apply_apply]
      · intro heq
        have hc := congrArg (K j) heq
        change (K j) ((K j).symm (oldTransition G F (center j) (center k) (K k x))) = K j y at hc
        rw [(K j).apply_symm_apply] at hc
        have heq' : p (center k) ⟨K k x, dom k x hx⟩ =
            p (center j) ⟨K j y, dom j y hy⟩ :=
          old_chart_eq_of_transition G F p hrel
            (hpair.imp (fun he => he.symm) id) hc
        rw [← hform k ⟨x, hx⟩, ← hform j ⟨y, hy⟩] at heq'
        exact heq'.symm
    refine ⟨?_, ?_⟩
    · constructor
      · intro hg
        exact ⟨_, hg, (hcoord _ hg).mpr rfl⟩
      · rintro ⟨y, hy, heq⟩
        rw [(hcoord y hy).mp heq]
        exact hy
    · intro hg
      exact (hcoord _ hg).mpr rfl
  · left
    intro x hx y hy heq
    have heq' : p (center k) ⟨K k x, dom k x hx⟩ =
        p (center j) ⟨K j y, dom j y hy⟩ := by
      rw [← hform k ⟨x, hx⟩, ← hform j ⟨y, hy⟩]
      exact heq.symm
    rcases (hrel _ _ _ _).mp heq' with ⟨hc, _⟩ | ⟨hadj, _⟩
    · exact hpair (Or.inl hc.symm)
    · exact hpair (Or.inr hadj)

noncomputable def overlapIsometry {ι ι' E : Type*} [PseudoMetricSpace E]
    (G : SimpleGraph ι) (A : (a b : ι) → G.Adj a b → E ≃ᵢ E)
    (center : ι' → ι) (K : ι' → E ≃ᵢ E) (j k : ι') : E ≃ᵢ E :=
  (((K k).trans (oldIsometry G A (center j) (center k))).trans (K j).symm)

theorem overlap_analytic_bounds {ι ι' E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : SimpleGraph ι) (F : (a b : ι) → G.Adj a b → E ≃ E)
    (A : (a b : ι) → G.Adj a b → E ≃ᵢ E)
    (center : ι' → ι) (K : ι' → E ≃ᵢ E) {H ε : ℝ}
    (hH : 0 < H) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 100)
    (hsmooth : ∀ a b hab, ContDiff ℝ ∞ (F a b hab : E → E))
    (hclose : ∀ a b hab x, ‖F a b hab x - A a b hab x‖ ≤ ε * H ∧
      ‖fderiv ℝ (F a b hab : E → E) x - fderiv ℝ (A a b hab : E → E) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ (F a b hab : E → E)) x -
        fderiv ℝ (fderiv ℝ (A a b hab : E → E)) x‖ ≤ ε / H) (j k : ι') :
    ContDiff ℝ ∞ (overlapEquiv G F center K j k : E → E) ∧
      (∀ x, ‖fderiv ℝ (overlapEquiv G F center K j k : E → E) x‖ ≤ 2) ∧
      (∀ x, (2 * H) * ‖fderiv ℝ (fderiv ℝ (overlapEquiv G F center K j k : E → E)) x‖ ≤ 2) ∧
      (∀ x, ‖overlapEquiv G F center K j k x - overlapIsometry G A center K j k x‖ ≤ 12 * ε * H ∧
        ‖fderiv ℝ (overlapEquiv G F center K j k : E → E) x -
          fderiv ℝ (overlapIsometry G A center K j k : E → E) x‖ ≤ 18 * ε ∧
        ‖fderiv ℝ (fderiv ℝ (overlapEquiv G F center K j k : E → E)) x‖ ≤ 36 * ε / H) := by
  obtain ⟨hs, hb⟩ := oldTransition_smooth_bounds G F A hH hε hsmooth hclose (center j) (center k)
  obtain ⟨hconj, hcb⟩ := conjugate_near_isometry
    (oldTransition G F (center j) (center k) : E → E)
    (oldIsometry G A (center j) (center k)) (K j) (K k) hH hε hsmall hs hb
  have hbound : ∀ x, ‖overlapEquiv G F center K j k x - overlapIsometry G A center K j k x‖ ≤ 12 * ε * H ∧
      ‖fderiv ℝ (overlapEquiv G F center K j k : E → E) x -
        fderiv ℝ (overlapIsometry G A center K j k : E → E) x‖ ≤ 18 * ε ∧
      ‖fderiv ℝ (fderiv ℝ (overlapEquiv G F center K j k : E → E)) x‖ ≤ 36 * ε / H := hcb
  refine ⟨hconj, ?_, ?_, hbound⟩
  · intro x
    have hn : ‖fderiv ℝ (overlapIsometry G A center K j k : E → E) x‖ ≤ 1 :=
      norm_fderiv_le_of_lipschitz ℝ (overlapIsometry G A center K j k).isometry.lipschitzWith
    have ht := norm_le_norm_sub_add
      (fderiv ℝ (overlapEquiv G F center K j k : E → E) x)
      (fderiv ℝ (overlapIsometry G A center K j k : E → E) x)
    have hd := (hbound x).2.1
    linarith only [hn, ht, hd, hsmall]
  · intro x
    have hd := (le_div_iff₀ hH).mp (hbound x).2.2
    linarith only [hd, hsmall]

theorem regional_injective_of_cover_lift {n : ℕ} {Z W W' : Type*} [MetricSpace Z]
    {z₀ : Z} {s H movement : ℝ} {T : Set Z}
    (ϕ : T → EuclideanSpace ℝ (Fin n) → W) (fo : W → Z) (fn : W' → Z) (h : W → W')
    (hH : 0 < H) (hsmall : movement ≤ 1 / 8)
    (hcover : ∀ w : W, fo w ∈ Metric.closedBall z₀ s →
      ∃ (j : T) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ < H ∧ ϕ j x = w ∧ dist (fo w) (j : Z) < H / 2)
    (hlift : ∀ (j : T) (w : W), dist (fo w) (j : Z) < 5 * H / 4 →
      ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ < 7 * H / 4 ∧ ϕ j x = w)
    (hchartinj : ∀ j, Set.InjOn h (ϕ j '' Metric.ball 0 (2 * H)))
    (hmove : ∀ w : W, fo w ∈ Metric.closedBall z₀ s → dist (fn (h w)) (fo w) ≤ movement * H)
    {w₁ w₂ : W} (hw₁ : fo w₁ ∈ Metric.closedBall z₀ s)
    (hw₂ : fo w₂ ∈ Metric.closedBall z₀ s) (heq : h w₁ = h w₂) : w₁ = w₂ := by
  obtain ⟨j, x, hx, hxw, hnear⟩ := hcover w₁ hw₁
  have hm₁ := hmove w₁ hw₁
  have hm₂ := hmove w₂ hw₂
  rw [heq] at hm₁
  have ht₁ := dist_triangle (fo w₂) (fn (h w₁)) (fo w₁)
  rw [heq, dist_comm (fo w₂) (fn (h w₂))] at ht₁
  have ht₂ := dist_triangle (fo w₂) (fo w₁) (j : Z)
  have hs := mul_le_mul_of_nonneg_right hsmall hH.le
  have hnear₂ : dist (fo w₂) (j : Z) < 5 * H / 4 := by
    linarith only [hm₁, hm₂, ht₁, ht₂, hs, hnear, hH]
  obtain ⟨y, hy, hyw⟩ := hlift j w₂ hnear₂
  apply hchartinj j _ _ heq
  · exact ⟨x, by rw [Metric.mem_ball, dist_zero_right]; linarith only [hx, hH], hxw⟩
  · exact ⟨y, by rw [Metric.mem_ball, dist_zero_right]; linarith only [hy, hH], hyw⟩

theorem regional_onto_of_chartwise_control {n : ℕ} {Z W W' : Type*} [MetricSpace Z]
    {z₀ : Z} {s H error movement displacement : ℝ} {T : Set Z}
    (ϕ : T → EuclideanSpace ℝ (Fin n) → W)
    (pn : T → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)) → W')
    (fo : W → Z) (fn : W' → Z) (h : W → W')
    (Hs : T → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hH : 0 < H) (herror : error ≤ 1 / 100) (hdisplacement : displacement ≤ 1 / 100)
    (hdense : ∀ x ∈ Metric.closedBall z₀ s, ∃ j ∈ T, dist x j < H / 2)
    (hloc : ∀ (j : T) (w : W') (r : ℝ), r < 6 → dist (fn w) (j : Z) < r * (H / 2) →
      ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)),
        pn j u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (r + error) * (H / 2))
    (hHs : ∀ j x, ‖(Hs j).symm x - x‖ ≤ displacement * H)
    (hchart : ∀ j x, ‖x‖ < 2 * H → h (ϕ j x) =
      extendChart (show 0 < 8 * (H / 2) by positivity) (pn j) (Hs j x))
    (hmove : ∀ j x, ‖x‖ < 2 * H → dist (fn (h (ϕ j x))) (fo (ϕ j x)) ≤ movement * H)
    (w' : W') (hw' : fn w' ∈ Metric.closedBall z₀ s) :
    ∃ w : W, h w = w' ∧ dist (fo w) (fn w') ≤ movement * H := by
  obtain ⟨j, hj, hnear⟩ := hdense (fn w') hw'
  let index : T := ⟨j, hj⟩
  obtain ⟨u, hu, hnorm⟩ := hloc index w' 3 (by norm_num) (by linarith only [hnear, hH])
  have heH := mul_le_mul_of_nonneg_right herror hH.le
  have hdH := mul_le_mul_of_nonneg_right hdisplacement hH.le
  have ht : ‖(Hs index).symm (u : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖(Hs index).symm (u : EuclideanSpace ℝ (Fin n)) - (u : EuclideanSpace ℝ (Fin n))‖ +
        ‖(u : EuclideanSpace ℝ (Fin n))‖ := norm_le_norm_sub_add _ _
  have hinv := hHs index u
  have hx : ‖(Hs index).symm (u : EuclideanSpace ℝ (Fin n))‖ < 2 * H := by
    linarith only [ht, hinv, hnorm, heH, hdH, hH]
  have hmap : h (ϕ index ((Hs index).symm u)) = w' := by
    rw [hchart index _ hx, (Hs index).apply_symm_apply, extendChart_apply, hu]
  refine ⟨ϕ index ((Hs index).symm u), hmap, ?_⟩
  have hm := hmove index _ hx
  rw [hmap, dist_comm] at hm
  exact hm

theorem isometry_derivative_of_ball_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : E ≃ᵢ E) (z : E) {r b : ℝ} (hr : 0 < r)
    (hbound : ∀ x ∈ Metric.ball z r, ‖I x - x‖ ≤ b) :
    ∀ x, ‖fderiv ℝ (I : E → E) x - ContinuousLinearMap.id ℝ E‖ ≤ 4 * b / r := by
  let L : E →L[ℝ] E := I.toRealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hI (x : E) : I x = L x + I 0 := by
    change I x = I.toRealLinearIsometryEquiv x + I 0
    rw [I.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  have heq (x : E) : (L - ContinuousLinearMap.id ℝ E) x + (I z - z) = I (z + x) - (z + x) := by
    rw [hI (z + x), hI z, map_add]
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    abel
  have hL := norm_linear_le_of_affine_ball_bound (L - ContinuousLinearMap.id ℝ E) (I z - z) hr (by
    intro x hx
    rw [heq x]
    apply hbound
    rw [Metric.mem_ball, dist_eq_norm]
    have hz : z + x - z = x := by abel
    rwa [hz])
  obtain ⟨_, hD, _⟩ := isometryEquiv_contDiff_fderiv I ∞
  intro x
  rw [hD x]
  exact hL

theorem derivative_sub_id_of_local_near_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (I : E ≃ᵢ E) (z : E) {r a b c : ℝ} (hr : 0 < r)
    (hvalue : ∀ x, ‖f x - I x‖ ≤ b)
    (hderiv : ∀ x, ‖fderiv ℝ f x - fderiv ℝ (I : E → E) x‖ ≤ a)
    (hlocal : ∀ x ∈ Metric.ball z r, ‖f x - x‖ ≤ c) :
    ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ a + 4 * (b + c) / r := by
  have hI := isometry_derivative_of_ball_bound I z hr (by
    intro x hx
    have hn := norm_sub_le (I x - f x) (x - f x)
    have heq : (I x - f x) - (x - f x) = I x - x := by abel
    rw [heq, norm_sub_rev (I x) (f x), norm_sub_rev x (f x)] at hn
    exact hn.trans (add_le_add (hvalue x) (hlocal x hx)))
  intro x
  have ht := norm_sub_le
    (fderiv ℝ f x - fderiv ℝ (I : E → E) x)
    (ContinuousLinearMap.id ℝ E - fderiv ℝ (I : E → E) x)
  have heq : (fderiv ℝ f x - fderiv ℝ (I : E → E) x) -
      (ContinuousLinearMap.id ℝ E - fderiv ℝ (I : E → E) x) =
      fderiv ℝ f x - ContinuousLinearMap.id ℝ E := by abel
  rw [heq, norm_sub_rev (ContinuousLinearMap.id ℝ E)] at ht
  exact ht.trans (add_le_add (hderiv x) (hI x))

theorem rho_le_of_common_coordinates {n : ℕ} {Z W : Type*} {T : Set Z} {hd H d : ℝ}
    (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W)
    (ρ : W → W → ℝ) {w₁ w₂ : W} {j : T}
    {u₁ u₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)}
    (h₁ : p j u₁ = w₁) (h₂ : p j u₂ = w₂)
    (hnorm : ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖ ≤ d)
    (hthreshold : d ≤ 2 * H)
    (hρ : glueChartGauge n T hd p w₁ w₂ ≤ ENNReal.ofReal (2 * H) →
      ρ w₁ w₂ = (glueChartGauge n T hd p w₁ w₂).toReal) : ρ w₁ w₂ ≤ d := by
  have hle := (gauge_le_coordinates p h₁ h₂).trans (ENNReal.ofReal_le_ofReal hnorm)
  have hsmall := hle.trans (ENNReal.ofReal_le_ofReal hthreshold)
  rw [hρ hsmall]
  have hd₀ := (norm_nonneg _).trans hnorm
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  simpa only [ENNReal.toReal_ofReal hd₀] using ht

theorem chart_formula_inverse {n : ℕ} {ι W W' : Type*} {H : ℝ}
    (ϕ : ι → EuclideanSpace ℝ (Fin n) → W)
    (pn : ι → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)) → W')
    (h : W → W') (Hs : ι → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hmap : ∀ j x, ‖x‖ < 2 * H →
      ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)),
        (u : EuclideanSpace ℝ (Fin n)) = Hs j x ∧ pn j u = h (ϕ j x))
    (j : ι) (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)))
    (hx : ‖(Hs j).symm (u : EuclideanSpace ℝ (Fin n))‖ < 2 * H) :
    h (ϕ j ((Hs j).symm u)) = pn j u := by
  obtain ⟨v, hv, hvmap⟩ := hmap j ((Hs j).symm u) hx
  rw [(Hs j).apply_symm_apply] at hv
  have heq : v = u := Subtype.ext hv
  rw [heq] at hvmap
  exact hvmap.symm

theorem overlap_ball_subset_D {n : ℕ} {W : Type*} {t r trigger radius : ℝ}
    (ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin n) → W)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (hr : 0 < r) (hgap : trigger + 2 * r ≤ radius) (hmax : radius ≤ 2 * t)
    (hinj : Set.InjOn ϕ₁ (Metric.ball 0 (2 * t)))
    (hG : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t),
      (G x ∈ Metric.ball 0 (2 * t) ↔
        ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t), ϕ₁ y = ϕ₂ x) ∧
      (G x ∈ Metric.ball 0 (2 * t) → ϕ₁ (G x) = ϕ₂ x))
    (hLip : LipschitzWith 2 G)
    (hD : ∀ z, z ∈ D ↔ ‖z‖ < radius ∧ ∃ y, ‖y‖ < radius ∧ ϕ₁ y = ϕ₂ z)
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ‖x₀‖ < trigger) (hy₀ : ‖y₀‖ < trigger) (heq : ϕ₁ y₀ = ϕ₂ x₀) :
    Metric.ball x₀ r ⊆ D := by
  have htrigger : trigger ≤ 2 * t := by linarith only [hgap, hmax, hr]
  have hxmem : x₀ ∈ Metric.ball 0 (2 * t) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hx₀.trans_le htrigger
  have hymem : y₀ ∈ Metric.ball 0 (2 * t) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hy₀.trans_le htrigger
  have hGmem := (hG x₀ hxmem).1.mpr ⟨y₀, hymem, heq⟩
  have hGbase : G x₀ = y₀ := hinj hGmem hymem ((hG x₀ hxmem).2 hGmem |>.trans heq.symm)
  intro z hz
  have hdist : dist z x₀ < r := hz
  have hn := dist_triangle z x₀ 0
  simp only [dist_zero_right] at hn
  have hg := dist_triangle (G z) (G x₀) 0
  rw [hGbase] at hg
  simp only [dist_zero_right] at hg
  have hglip := hLip.dist_le_mul z x₀
  change dist (G z) (G x₀) ≤ 2 * dist z x₀ at hglip
  rw [hGbase] at hglip
  have hzrad : ‖z‖ < radius := by linarith only [hn, hdist, hx₀, hgap, hr]
  have hgrad : ‖G z‖ < radius := by linarith only [hg, hglip, hdist, hy₀, hgap]
  have hzmem : z ∈ Metric.ball 0 (2 * t) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hzrad.trans_le hmax
  have hgmem : G z ∈ Metric.ball 0 (2 * t) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hgrad.trans_le hmax
  exact (hD z).mpr ⟨hzrad, G z, hgrad, (hG z hzmem).2 hgmem⟩

theorem short_metric_of_chartwise_control {n : ℕ} {Z W W' : Type*} [MetricSpace Z]
    {z₀ : Z} {To Tn : Set Z} {H hd s κ εo εn C₂ movement displacement L q : ℝ}
    (po : To → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → W)
    (pn : Tn → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)) → W')
    (fo : W → Z) (fn : W' → Z) (ρo : W → W → ℝ) (ρn : W' → W' → ℝ)
    (center : Tn → To) (K : Tn → EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (dom : ∀ j x, x ∈ Metric.ball 0 (4 * H) → K j x ∈ Metric.ball 0 (8 * hd))
    (ϕ : Tn → EuclideanSpace ℝ (Fin n) → W) (h : W → W')
    (Hs : Tn → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hH : 0 < H) (hκ : 0 ≤ κ) (heo : 0 ≤ εo) (hen : 0 ≤ εn)
    (hsmallo : C₂ * εo ≤ 1 / 100) (hsmalln : C₂ * εn ≤ 1 / 100)
    (hsmallm : movement ≤ 1 / 100) (hsmalld : displacement ≤ 1 / 100)
    (hL : 0 ≤ L) (hq : 1 ≤ q) (hqmax : q ≤ 11 / 10)
    (hfactoro : L * (1 + κ * εo) ≤ q) (hfactorn : L * (1 + κ * εn) ≤ q)
    (hform : ∀ j (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H)),
      ϕ j x = po (center j) ⟨K j x, dom j x x.property⟩)
    (hcover : ∀ w : W, fo w ∈ Metric.closedBall z₀ s →
      ∃ (j : Tn) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ < H ∧ ϕ j x = w ∧ dist (fo w) (j : Z) < H / 2)
    (hlift : ∀ (j : Tn) (w : W), dist (fo w) (j : Z) < 5 * H / 4 →
      ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ < 7 * H / 4 ∧ ϕ j x = w)
    (hdense : ∀ x ∈ Metric.closedBall z₀ s, ∃ j ∈ Tn, dist x j < H / 2)
    (hlocn : ∀ (j : Tn) (w : W') (r : ℝ), r < 6 → dist (fn w) (j : Z) < r * (H / 2) →
      ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)),
        pn j u = w ∧ ‖(u : EuclideanSpace ℝ (Fin n))‖ < (r + C₂ * εn) * (H / 2))
    (hchangeo : ∀ (j k : To)
      (u₁ u₂ v₁ v₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)),
      po j u₁ = po k v₁ → po j u₂ = po k v₂ →
      ‖(v₁ : EuclideanSpace ℝ (Fin n)) - (v₂ : EuclideanSpace ℝ (Fin n))‖ ≤
        (1 + κ * εo) * ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖)
    (hchangen : ∀ (j k : Tn)
      (u₁ u₂ v₁ v₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2))),
      pn j u₁ = pn k v₁ → pn j u₂ = pn k v₂ →
      ‖(v₁ : EuclideanSpace ℝ (Fin n)) - (v₂ : EuclideanSpace ℝ (Fin n))‖ ≤
        (1 + κ * εn) * ‖(u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n))‖)
    (hρo : ∀ w₁ w₂, glueChartGauge n To hd po w₁ w₂ ≤ ENNReal.ofReal (2 * H) →
      ρo w₁ w₂ = (glueChartGauge n To hd po w₁ w₂).toReal)
    (hρn : ∀ w₁ w₂, glueChartGauge n Tn (H / 2) pn w₁ w₂ ≤ ENNReal.ofReal (2 * (H / 2)) →
      ρn w₁ w₂ = (glueChartGauge n Tn (H / 2) pn w₁ w₂).toReal)
    (hcompato : ∀ w₁ w₂, fo w₁ ∈ Metric.closedBall z₀ s → ρo w₁ w₂ ≤ H →
      glueChartGauge n To hd po w₁ w₂ = ENNReal.ofReal (ρo w₁ w₂))
    (hcompatn : ∀ w₁ w₂, fn w₁ ∈ Metric.closedBall z₀ s → ρn w₁ w₂ ≤ H / 2 →
      glueChartGauge n Tn (H / 2) pn w₁ w₂ = ENNReal.ofReal (ρn w₁ w₂))
    (hcloseo : ∀ w₁ w₂, |ρo w₁ w₂ - dist (fo w₁) (fo w₂)| ≤ C₂ * εo * H)
    (hclosen : ∀ w₁ w₂, |ρn w₁ w₂ - dist (fn w₁) (fn w₂)| ≤ C₂ * εn * (H / 2))
    (hmap : ∀ j x, ‖x‖ < 2 * H →
      ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)),
        (u : EuclideanSpace ℝ (Fin n)) = Hs j x ∧ pn j u = h (ϕ j x))
    (hHs : ∀ j x, ‖(Hs j).symm x - x‖ ≤ displacement * H)
    (hLip : ∀ j x y, dist (Hs j x) (Hs j y) ≤ L * dist x y)
    (hLipinv : ∀ j x y, dist ((Hs j).symm x) ((Hs j).symm y) ≤ L * dist x y)
    (hmove : ∀ w : W, fo w ∈ Metric.closedBall z₀ s → dist (fn (h w)) (fo w) ≤ movement * H)
    (hchartmove : ∀ j x, ‖x‖ < 2 * H → dist (fn (h (ϕ j x))) (fo (ϕ j x)) ≤ movement * H)
    (hinj : ∀ w₁ w₂, fo w₁ ∈ Metric.closedBall z₀ (s - H) → fo w₂ ∈ Metric.closedBall z₀ s →
      h w₁ = h w₂ → w₁ = w₂)
    (w₁ w₂ : W) (hw₁ : fo w₁ ∈ Metric.closedBall z₀ (s - H))
    (hw₂ : fo w₂ ∈ Metric.closedBall z₀ (s - H)) (hshort : ρo w₁ w₂ < H / 2) :
    q⁻¹ * ρo w₁ w₂ ≤ ρn (h w₁) (h w₂) ∧ ρn (h w₁) (h w₂) ≤ q * ρo w₁ w₂ := by
  have hw₁s : fo w₁ ∈ Metric.closedBall z₀ s :=
    Metric.closedBall_subset_closedBall (by linarith only [hH]) hw₁
  have hw₂s : fo w₂ ∈ Metric.closedBall z₀ s :=
    Metric.closedBall_subset_closedBall (by linarith only [hH]) hw₂
  have hBo : 0 ≤ 1 + κ * εo := by positivity
  have hBn : 0 ≤ 1 + κ * εn := by positivity
  have hqpos : 0 < q := by linarith only [hq]
  have ho₀ := rho_nonneg_of_gauge_compatibility hH.le (hρo w₁ w₂) (hcompato w₁ w₂ hw₁s)
  have hgo := hcompato w₁ w₂ hw₁s (by linarith only [hshort, hH])
  have herroroH := mul_le_mul_of_nonneg_right hsmallo hH.le
  have herrornH := mul_le_mul_of_nonneg_right hsmalln hH.le
  have hmoveH := mul_le_mul_of_nonneg_right hsmallm hH.le
  have hdispH := mul_le_mul_of_nonneg_right hsmalld hH.le
  let oldU (j : Tn) (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < 4 * H) :
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) :=
    ⟨K j x, dom j x (by simpa only [Metric.mem_ball, dist_zero_right] using hx)⟩
  have oldform (j : Tn) (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < 4 * H) :
      ϕ j x = po (center j) (oldU j x hx) := hform j ⟨x, by simpa only [Metric.mem_ball, dist_zero_right] using hx⟩
  have hupper : ρn (h w₁) (h w₂) ≤ q * ρo w₁ w₂ := by
    obtain ⟨j, x₁, hx₁, hx₁w, hnear⟩ := hcover w₁ hw₁s
    have hd := (abs_le.mp (hcloseo w₁ w₂)).1
    have ht := dist_triangle (fo w₂) (fo w₁) (j : Z)
    rw [dist_comm (fo w₂) (fo w₁)] at ht
    have hnear₂ : dist (fo w₂) (j : Z) < 5 * H / 4 := by
      linarith only [hd, ht, hnear, hshort, herroroH, hH]
    obtain ⟨x₂, hx₂, hx₂w⟩ := hlift j w₂ hnear₂
    have hx₁two : ‖x₁‖ < 2 * H := by linarith only [hx₁, hH]
    have hx₂two : ‖x₂‖ < 2 * H := by linarith only [hx₂, hH]
    have hx₁four : ‖x₁‖ < 4 * H := by linarith only [hx₁, hH]
    have hx₂four : ‖x₂‖ < 4 * H := by linarith only [hx₂, hH]
    have hu₁ : po (center j) (oldU j x₁ hx₁four) = w₁ := (oldform j x₁ hx₁four).symm.trans hx₁w
    have hu₂ : po (center j) (oldU j x₂ hx₂four) = w₂ := (oldform j x₂ hx₂four).symm.trans hx₂w
    have hc := coordinates_le_factor_mul_gauge po ho₀ hBo hgo hchangeo hu₁ hu₂
    change ‖K j x₁ - K j x₂‖ ≤ (1 + κ * εo) * ρo w₁ w₂ at hc
    have hdx : dist x₁ x₂ ≤ (1 + κ * εo) * ρo w₁ w₂ := by
      simpa only [← dist_eq_norm, (K j).dist_eq] using hc
    obtain ⟨v₁, hv₁, hv₁map⟩ := hmap j x₁ hx₁two
    obtain ⟨v₂, hv₂, hv₂map⟩ := hmap j x₂ hx₂two
    rw [hx₁w] at hv₁map
    rw [hx₂w] at hv₂map
    have hvdist : ‖(v₁ : EuclideanSpace ℝ (Fin n)) - (v₂ : EuclideanSpace ℝ (Fin n))‖ ≤ q * ρo w₁ w₂ := by
      rw [hv₁, hv₂, ← dist_eq_norm]
      calc
        _ ≤ L * dist x₁ x₂ := hLip j x₁ x₂
        _ ≤ L * ((1 + κ * εo) * ρo w₁ w₂) := mul_le_mul_of_nonneg_left hdx hL
        _ = (L * (1 + κ * εo)) * ρo w₁ w₂ := by ring
        _ ≤ q * ρo w₁ w₂ := mul_le_mul_of_nonneg_right hfactoro ho₀
    have hqmul := mul_le_mul_of_nonneg_right hqmax ho₀
    have hthreshold : q * ρo w₁ w₂ ≤ 2 * (H / 2) := by
      linarith only [hqmul, hshort, hH]
    exact rho_le_of_common_coordinates pn ρn hv₁map hv₂map hvdist hthreshold (hρn (h w₁) (h w₂))
  refine ⟨?_, hupper⟩
  by_cases hnshort : ρn (h w₁) (h w₂) < H / 2
  · have newregion (w : W) (hw : fo w ∈ Metric.closedBall z₀ (s - H)) :
        fn (h w) ∈ Metric.closedBall z₀ s := by
      have hws : fo w ∈ Metric.closedBall z₀ s :=
        Metric.closedBall_subset_closedBall (by linarith only [hH]) hw
      have hm := hmove w hws
      have ht := dist_triangle (fn (h w)) (fo w) z₀
      have hp : dist (fo w) z₀ ≤ s - H := hw
      rw [Metric.mem_closedBall]
      linarith only [hm, ht, hp, hmoveH, hH]
    have hw₁n := newregion w₁ hw₁
    have hn₀ := rho_nonneg_of_gauge_compatibility (half_pos hH).le
      (hρn (h w₁) (h w₂)) (hcompatn (h w₁) (h w₂) hw₁n)
    have hgn := hcompatn (h w₁) (h w₂) hw₁n hnshort.le
    obtain ⟨j, hj, hnear⟩ := hdense (fn (h w₁)) hw₁n
    let index : Tn := ⟨j, hj⟩
    have hnear₂ : dist (fn (h w₂)) j < 3 * (H / 2) := by
      have hd := (abs_le.mp (hclosen (h w₁) (h w₂))).1
      have ht := dist_triangle (fn (h w₂)) (fn (h w₁)) j
      rw [dist_comm (fn (h w₂)) (fn (h w₁))] at ht
      linarith only [hd, ht, hnshort, hnear, herrornH, hH]
    obtain ⟨u₁, hu₁, hunorm₁⟩ := hlocn index (h w₁) 3 (by norm_num) (by linarith only [hnear, hH])
    obtain ⟨u₂, hu₂, hunorm₂⟩ := hlocn index (h w₂) 3 (by norm_num) hnear₂
    have hinvnorm (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)))
        (hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ < (3 + C₂ * εn) * (H / 2)) :
        ‖(Hs index).symm (u : EuclideanSpace ℝ (Fin n))‖ < 2 * H := by
      have ht := norm_le_norm_sub_add ((Hs index).symm (u : EuclideanSpace ℝ (Fin n)))
        (u : EuclideanSpace ℝ (Fin n))
      have hm := hHs index u
      linarith only [ht, hm, hu, herrornH, hdispH, hH]
    let x₁ := (Hs index).symm (u₁ : EuclideanSpace ℝ (Fin n))
    let x₂ := (Hs index).symm (u₂ : EuclideanSpace ℝ (Fin n))
    have hx₁ : ‖x₁‖ < 2 * H := hinvnorm u₁ hunorm₁
    have hx₂ : ‖x₂‖ < 2 * H := hinvnorm u₂ hunorm₂
    have hm₁ : h (ϕ index x₁) = h w₁ := (chart_formula_inverse ϕ pn h Hs hmap index u₁ hx₁).trans hu₁
    have hm₂ : h (ϕ index x₂) = h w₂ := (chart_formula_inverse ϕ pn h Hs hmap index u₂ hx₂).trans hu₂
    have preimage_region (w : W) (hw : fo w ∈ Metric.closedBall z₀ (s - H))
        (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < 2 * H) (heq : h (ϕ index x) = h w) :
        fo (ϕ index x) ∈ Metric.closedBall z₀ s := by
      have hws : fo w ∈ Metric.closedBall z₀ s :=
        Metric.closedBall_subset_closedBall (by linarith only [hH]) hw
      have hm := hmove w hws
      have hm' := hchartmove index x hx
      rw [heq, dist_comm] at hm'
      have ht₁ := dist_triangle (fo (ϕ index x)) (fn (h w)) z₀
      have ht₂ := dist_triangle (fn (h w)) (fo w) z₀
      have hp : dist (fo w) z₀ ≤ s - H := hw
      rw [Metric.mem_closedBall]
      linarith only [hm, hm', ht₁, ht₂, hp, hmoveH, hH]
    have hx₁w : ϕ index x₁ = w₁ := (hinj w₁ _ hw₁ (preimage_region w₁ hw₁ x₁ hx₁ hm₁) hm₁.symm).symm
    have hx₂w : ϕ index x₂ = w₂ := (hinj w₂ _ hw₂ (preimage_region w₂ hw₂ x₂ hx₂ hm₂) hm₂.symm).symm
    have hc := coordinates_le_factor_mul_gauge pn hn₀ hBn hgn hchangen hu₁ hu₂
    have hdx : dist x₁ x₂ ≤ (L * (1 + κ * εn)) * ρn (h w₁) (h w₂) := by
      have hc' : dist (u₁ : EuclideanSpace ℝ (Fin n)) (u₂ : EuclideanSpace ℝ (Fin n)) ≤
          (1 + κ * εn) * ρn (h w₁) (h w₂) := by simpa only [dist_eq_norm] using hc
      calc
        _ ≤ L * dist (u₁ : EuclideanSpace ℝ (Fin n)) (u₂ : EuclideanSpace ℝ (Fin n)) := hLipinv index _ _
        _ ≤ L * ((1 + κ * εn) * ρn (h w₁) (h w₂)) := mul_le_mul_of_nonneg_left hc' hL
        _ = _ := by ring
    have hdxq := hdx.trans (mul_le_mul_of_nonneg_right hfactorn hn₀)
    have hx₁four : ‖x₁‖ < 4 * H := by linarith only [hx₁, hH]
    have hx₂four : ‖x₂‖ < 4 * H := by linarith only [hx₂, hH]
    have hold₁ : po (center index) (oldU index x₁ hx₁four) = w₁ := (oldform index x₁ hx₁four).symm.trans hx₁w
    have hold₂ : po (center index) (oldU index x₂ hx₂four) = w₂ := (oldform index x₂ hx₂four).symm.trans hx₂w
    have hnormold : ‖(oldU index x₁ hx₁four : EuclideanSpace ℝ (Fin n)) -
        (oldU index x₂ hx₂four : EuclideanSpace ℝ (Fin n))‖ ≤ q * ρn (h w₁) (h w₂) := by
      change ‖K index x₁ - K index x₂‖ ≤ _
      simpa only [← dist_eq_norm, (K index).dist_eq] using hdxq
    have hqmul := mul_le_mul_of_nonneg_right hqmax hn₀
    have hthreshold : q * ρn (h w₁) (h w₂) ≤ 2 * H := by linarith only [hqmul, hnshort, hH]
    have hbound := rho_le_of_common_coordinates po ρo hold₁ hold₂ hnormold hthreshold (hρo w₁ w₂)
    exact (inv_mul_le_iff₀ hqpos).mpr hbound
  · have hnlarge : H / 2 ≤ ρn (h w₁) (h w₂) := le_of_not_gt hnshort
    have hn₀ : 0 ≤ ρn (h w₁) (h w₂) := by linarith only [hnlarge, hH]
    have hmul := mul_nonneg (sub_nonneg.mpr hq) hn₀
    apply (inv_mul_le_iff₀ hqpos).mpr
    linarith only [hmul, hnlarge, hshort]

theorem new_transition_defect {n : ℕ} {Z : Type*} [MetricSpace Z]
    {j₁ j₂ : Z} {H ε κ error : ℝ} {hR : 0 < 100 * H}
    (β : Metric.ball j₂ (100 * H) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H))
    (α₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j₂ (100 * H))
    (α₁ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) → Metric.ball j₁ (100 * H))
    (A : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (_hH : 0 < H) (hpair : IsGHChartPair n j₂ ε (100 * H) hR β α₂)
    (hclose : ∀ x, ‖F x - A x‖ ≤ κ * ε * (H / 2))
    (y z : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H))
    (htie : ∃ p : Metric.ball j₂ (100 * H), (p : Z) = (α₁ y : Z) ∧
      dist (A y) (β p : EuclideanSpace ℝ (Fin n)) ≤ κ * ε * (H / 2))
    (hpositions : dist (α₁ y : Z) (α₂ z : Z) ≤ error * H) :
    ‖F y - (z : EuclideanSpace ℝ (Fin n))‖ ≤ (κ * ε + error + 800 * ε) * H := by
  obtain ⟨p, hp, htie⟩ := htie
  have hd := (abs_le.mp (hpair.1 p (α₂ z))).2
  change dist (β p : EuclideanSpace ℝ (Fin n)) (β (α₂ z) : EuclideanSpace ℝ (Fin n)) -
    dist (p : Z) (α₂ z : Z) ≤ _ at hd
  rw [hp] at hd
  have hi := hpair.2.2.2.2.1 z
  change dist (β (α₂ z) : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) ≤ _ at hi
  have ht₁ := dist_triangle (F y) (A y) (z : EuclideanSpace ℝ (Fin n))
  have ht₂ := dist_triangle (A y) (β p : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n))
  have ht₃ := dist_triangle (β p : EuclideanSpace ℝ (Fin n))
    (β (α₂ z) : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n))
  have hc := hclose y
  simp only [dist_eq_norm] at ht₁ ht₂ ht₃ htie hd hi
  linarith only [hc, htie, hd, hi, hpositions, ht₁, ht₂, ht₃]

theorem shifted_gluing_overlap {n N : ℕ} {W W' : Type*}
    (ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin n) → W)
    (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → W')
    (G T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (I : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    {H ε a b c : ℝ} {c₁ c₂ : Fin N}
    (hH : 0 < H) (hcolor : c₁.succ < c₂.succ)
    (hε : ε ≤ 1 / (N + 1 : ℝ)) (hc : c ≤ 2 * ε)
    (hbudget : a + 20 * (b + c) * (N + 1 : ℝ) ≤ ε)
    (hinj : Set.InjOn ϕ₁ (Metric.ball 0 (4 * H)))
    (hG : ∀ x ∈ Metric.ball 0 (4 * H),
      (G x ∈ Metric.ball 0 (4 * H) ↔ ∃ y ∈ Metric.ball 0 (4 * H), ϕ₁ y = ϕ₂ x) ∧
      (G x ∈ Metric.ball 0 (4 * H) → ϕ₁ (G x) = ϕ₂ x))
    (hLip : LipschitzWith 2 G) (hTsmooth : ContDiff ℝ ∞ T)
    (hvalue : ∀ x, ‖T x - I x‖ ≤ b * H)
    (hderiv : ∀ x, ‖fderiv ℝ T x - fderiv ℝ (I : EuclideanSpace ℝ (Fin n) → _) x‖ ≤ a)
    (hlocal : ∀ x y, ‖x‖ < 4 * H → ‖y‖ < 4 * H → ϕ₁ y = ϕ₂ x →
      ‖T x - x‖ ≤ c * H)
    (hmatch : ∀ x y, ‖x‖ < 4 * H → ‖y‖ < 4 * H → ϕ₁ y = ϕ₂ x →
      ‖T x‖ < 4 * H → ψ₂ (T x) = ψ₁ y)
    (htrigger : ∃ x y : EuclideanSpace ℝ (Fin n),
      ‖x‖ < (2 - ((c₂.succ.val : ℕ) : ℝ) / (N + 1 : ℝ)) * (2 * H) ∧
      ‖y‖ < (2 - ((c₂.succ.val : ℕ) : ℝ) / (N + 1 : ℝ)) * (2 * H) ∧ ϕ₁ x = ϕ₂ y)
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (hD : ∀ z, z ∈ D ↔
      ‖z‖ < (2 - ((c₂.succ.val : ℝ) - 1) / (N + 1 : ℝ)) * (2 * H) ∧
      ∃ y, ‖y‖ < (2 - ((c₂.succ.val : ℝ) - 1) / (N + 1 : ℝ)) * (2 * H) ∧ ϕ₁ y = ϕ₂ z) :
    ContDiffOn ℝ ∞ T D ∧
      (∀ z ∈ D, ∀ y, ‖y‖ < 4 * H → ϕ₁ y = ϕ₂ z →
        ‖T z‖ < 4 * H ∧ ψ₂ (T z) = ψ₁ y) ∧
      (∀ z ∈ D, ‖T z - z‖ ≤ ε * (2 * H) ∧
        ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ ε) := by
  let den : ℝ := N + 1
  let radius : ℝ := (2 - ((c₂.succ.val : ℝ) - 1) / den) * (2 * H)
  let trigger : ℝ := (2 - (c₂.succ.val : ℝ) / den) * (2 * H)
  let r : ℝ := H / (5 * den)
  have hden : 0 < den := by dsimp [den]; positivity
  have hr : 0 < r := div_pos hH (mul_pos (by norm_num) hden)
  have hrad : radius ≤ 4 * H := by
    have hs := shifted_color_radius (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH.le) hcolor
    have hp : 0 ≤ 1 / den := le_of_lt (one_div_pos.mpr hden)
    change radius ≤ (2 - 1 / den) * (2 * H) at hs
    nlinarith only [hs, hp, hH]
  have hgap : trigger + 2 * r ≤ radius := by
    dsimp [trigger, radius, r]
    field_simp
    linarith only [hH]
  have localbound (z) (hz : z ∈ D) : ‖T z - z‖ ≤ c * H := by
    obtain ⟨hzrad, y, hyrad, heq⟩ := (hD z).mp hz
    exact hlocal z y (hzrad.trans_le hrad) (hyrad.trans_le hrad) heq
  obtain ⟨x₀, y₀, hx₀, hy₀, heq₀⟩ := htrigger
  have hball : Metric.ball y₀ r ⊆ D :=
    overlap_ball_subset_D (t := 2 * H) ϕ₁ ϕ₂ G D hr hgap
      (by simpa only [show 2 * (2 * H) = 4 * H by ring] using hrad)
      (by simpa only [show 2 * (2 * H) = 4 * H by ring] using hinj)
      (by simpa only [show 2 * (2 * H) = 4 * H by ring] using hG)
      hLip hD hy₀ hx₀ heq₀
  have hglobal := derivative_sub_id_of_local_near_isometry T I y₀ hr hvalue hderiv
    (fun x hx => localbound x (hball hx))
  have hderivfinal (x) :
      ‖fderiv ℝ T x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ ε := by
    have heq : a + 4 * (b * H + c * H) / r = a + 20 * (b + c) * den := by
      dsimp [r]
      field_simp
      ring
    exact (hglobal x).trans (by rw [heq]; exact hbudget)
  have hdefect (z) (hz : z ∈ D) : ‖T z - z‖ ≤ ε * (2 * H) :=
    (localbound z hz).trans (by linarith only [mul_le_mul_of_nonneg_right hc hH.le])
  have himage (z) (hz : z ∈ D) : ‖T z‖ < 4 * H := by
    have hbound := shifted_overlap_image_bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH.le)
      hcolor ((hD z).mp hz).1 (hdefect z hz) hε
    linarith only [hbound]
  refine ⟨hTsmooth.contDiffOn, ?_, fun z hz => ⟨hdefect z hz, hderivfinal z⟩⟩
  intro z hz y hy heq
  exact ⟨himage z hz, hmatch z y (((hD z).mp hz).1.trans_le hrad) hy heq (himage z hz)⟩

theorem transition_budgets (N : ℕ) {κ Cr C₂ C₃ Ct C εo εn : ℝ}
    (hκ : 0 ≤ κ) (hCr : 0 < Cr) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hCt : 0 < Ct) (hE : 0 < εo + εn) (heo : 0 ≤ εo) (hen : 0 < εn)
    (hCtdef : Ct = 1000000 * (N + 1 : ℝ) * (1 + κ + Cr + C₂))
    (hCdef : C = 100000000 * (1 + Cr + C₂ + κ + Ct + C₃ * Ct))
    (hjoint : C * (1 + κ + Ct + C₂) * (εo + εn) ≤ 1 / 5000) :
    Ct * (εo + εn) ≤ 1 / (N + 1 : ℝ) ∧
    (2 * (Cr * (εo + εn) + (C₂ + 4000) * εo) + (κ + 800) * εn) ≤ 2 * (Ct * (εo + εn)) ∧
    3 * (36 * κ * (εo + εn)) + 20 * (2 * (36 * κ * (εo + εn)) +
      (2 * (Cr * (εo + εn) + (C₂ + 4000) * εo) + (κ + 800) * εn)) * (N + 1 : ℝ) ≤
      Ct * (εo + εn) := by
  let μ : ℝ := 36 * κ * (εo + εn)
  let c : ℝ := 2 * (Cr * (εo + εn) + (C₂ + 4000) * εo) + (κ + 800) * εn
  have hB : 0 < 1 + κ + Ct + C₂ := by positivity
  have hden : (1 : ℝ) ≤ N + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hCtden : (N + 1 : ℝ) ≤ Ct := by
    rw [hCtdef]
    have hp := mul_nonneg (show 0 ≤ κ + Cr + C₂ by positivity)
      (show (0 : ℝ) ≤ N + 1 by positivity)
    linarith only [hp, hden]
  have hCtC : Ct ≤ C := by
    rw [hCdef]
    linarith only [hCt, hCr, hC₂, hκ, mul_pos hC₃ hCt]
  have hεcolor : Ct * (εo + εn) ≤ 1 / (N + 1 : ℝ) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < N + 1)).mpr
    have hm : Ct * (N + 1 : ℝ) ≤ C * (1 + κ + Ct + C₂) := by
      calc
        _ ≤ (1 + κ + Ct + C₂) * C :=
          mul_le_mul (by linarith only [hκ, hC₂]) (hCtden.trans hCtC)
            (by positivity) hB.le
        _ = _ := mul_comm _ _
    have hme := mul_le_mul_of_nonneg_right hm hE.le
    linarith only [hme, hjoint]
  let B₀ : ℝ := 1 + κ + Cr + C₂
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hcB : c ≤ 10000 * B₀ * (εo + εn) := by
    dsimp [c, B₀]
    linarith only [heo, hen.le, mul_nonneg hκ heo, mul_nonneg hκ hen.le,
      mul_nonneg hCr.le heo, mul_nonneg hCr.le hen.le,
      mul_nonneg hC₂.le heo, mul_nonneg hC₂.le hen.le]
  have hμB : μ ≤ 36 * B₀ * (εo + εn) := by
    dsimp [μ, B₀]
    have hp := mul_nonneg (show 0 ≤ 1 + Cr + C₂ by positivity) hE.le
    linarith only [hp]
  have hCtB : 10000 * B₀ ≤ Ct := by
    change Ct = 1000000 * (N + 1 : ℝ) * B₀ at hCtdef
    have hp := mul_le_mul_of_nonneg_right hden hB₀.le
    linarith only [hCtdef, hp, hB₀]
  have hcε : c ≤ 2 * (Ct * (εo + εn)) := by
    have hp := mul_le_mul_of_nonneg_right hCtB hE.le
    linarith only [hcB, hp, mul_pos hCt hE]
  have hbudget : 3 * μ + 20 * (2 * μ + c) * (N + 1 : ℝ) ≤ Ct * (εo + εn) := by
    have hcD := mul_le_mul_of_nonneg_right hcB (show (0 : ℝ) ≤ N + 1 by positivity)
    have hμD := mul_le_mul_of_nonneg_right hμB (show (0 : ℝ) ≤ N + 1 by positivity)
    have hBD := mul_le_mul_of_nonneg_right hden (mul_pos hB₀ hE).le
    change Ct = 1000000 * (N + 1 : ℝ) * B₀ at hCtdef
    have hCtE := congrArg (fun a : ℝ => a * (εo + εn)) hCtdef
    linarith only [hcD, hμD, hμB, hBD, hCtE, mul_pos hB₀ hE]
  exact ⟨hεcolor, hcε, hbudget⟩

def castBallMap {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {x : X} {y : Y} {R S : ℝ} (heq : R = S)
    (f : Metric.ball x R → Metric.ball y R) : Metric.ball x S → Metric.ball y S :=
  fun u => ⟨f ⟨u, by simpa only [heq] using u.property⟩,
    by simpa only [heq] using (f ⟨u, by simpa only [heq] using u.property⟩).property⟩

theorem castGHChartPair {n : ℕ} {Z : Type*} [MetricSpace Z]
    {j : Z} {ε R S : ℝ} {hR : 0 < R} {hS : 0 < S}
    {β : Metric.ball j R → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R}
    {α : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R → Metric.ball j R}
    (heq : R = S) (hpair : IsGHChartPair n j ε R hR β α) :
    IsGHChartPair n j ε S hS (castBallMap heq β) (castBallMap heq α) := by
  subst S
  exact hpair

theorem local_gluing_control (n N : ℕ) (κ C₂ : ℝ) (hκ : 0 ≤ κ) (hC₂ : 0 < C₂) :
    ∃ C ε₄ : ℝ, 0 < C ∧ 0 < ε₄ ∧ 100 * C₂ ≤ C ∧ ε₄ ≤ 1 / (100 * C) ∧
    ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (εo εn εp s H hd Ra Rl Dc : ℝ),
      0 ≤ εo → 0 < εn → εo ≤ ε₄ → εn ≤ ε₄ → 0 ≤ s →
      ∀ (hH : 0 < H) (hRa : 0 < Ra),
      8 * hd ≤ Ra → Dc + 21 * H ≤ Ra → Dc + 5 * H ≤ 8 * hd → Dc + 2 * H ≤ Rl * H →
      εp * Ra ≤ 200 * εo * H →
      ∀ (To : Set Z) (Go : SimpleGraph To)
        (βo : (j : To) → Metric.ball (j : Z) Ra →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra)
        (αo : (j : To) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra →
          Metric.ball (j : Z) Ra)
        (Ao : {A : (a b : To) → Go.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : To) (hab : Go.Adj a b), A b a hab.symm = (A a b hab).symm})
        (Fo : {F : (a b : To) → Go.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : To) (hab : Go.Adj a b), F b a hab.symm = (F a b hab).symm})
        (Wo : Type u)
        (po : (j : To) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → Wo)
        (fo : Wo → Z) (ρo : Wo → Wo → ℝ),
      ((∃ a b : To, Go.Adj a b) → 8 * hd ≤ 44 * H) →
      IsOldLevelAtlas n z₀ κ C₂ εo εp s H hd Ra Rl hRa To Go βo αo Ao Fo po fo ρo →
      ∀ (Tn : Set Z) (Gn : SimpleGraph Tn) (cn : Tn → Fin N)
        (βn : (j : Tn) → Metric.ball (j : Z) (200 * (H / 2)) →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * (H / 2)))
        (αn : (j : Tn) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * (H / 2)) →
          Metric.ball (j : Z) (200 * (H / 2)))
        (An : {A : (a b : Tn) → Gn.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : Tn) (hab : Gn.Adj a b), A b a hab.symm = (A a b hab).symm})
        (Fn : {F : (a b : Tn) → Gn.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : Tn) (hab : Gn.Adj a b), F b a hab.symm = (F a b hab).symm})
        (Wn : Type u)
        (pn : (j : Tn) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)) → Wn)
        (fn : Wn → Z) (ρn : Wn → Wn → ℝ),
      IsLocalLevelData n z₀ κ εn s (H / 2) (half_pos hH) Tn Gn cn βn αn An Fn →
      IsGluedLevel n z₀ κ C₂ εn s (H / 2) Tn Gn cn αn Fn pn fn ρn →
      (∀ j : Tn, ∃ k : To, dist (j : Z) (k : Z) ≤ Dc) →
      ∃ h : Wo → Wn,
        (∀ w : Wo, fo w ∈ Metric.closedBall z₀ s →
          dist (fn (h w)) (fo w) ≤ (C / 100) * (εo + εn) * H) ∧
        (∀ w₁ w₂ : Wo, fo w₁ ∈ Metric.closedBall z₀ (s - H) →
          fo w₂ ∈ Metric.closedBall z₀ (s - H) → ρo w₁ w₂ < H / 2 →
          (1 + C * (εo + εn))⁻¹ * ρo w₁ w₂ ≤ ρn (h w₁) (h w₂) ∧
          ρn (h w₁) (h w₂) ≤ (1 + C * (εo + εn)) * ρo w₁ w₂) ∧
        (∀ w₁ w₂ : Wo, fo w₁ ∈ Metric.closedBall z₀ (s - H) →
          fo w₂ ∈ Metric.closedBall z₀ s → h w₁ = h w₂ → w₁ = w₂) ∧
        (∀ w' : Wn, fn w' ∈ Metric.closedBall z₀ s →
          ∃ w : Wo, h w = w' ∧ dist (fo w) (fn w') ≤ (C / 100) * (εo + εn) * H) := by
  classical
  obtain ⟨Cr, hCr, hrigid⟩ := exists_interscale_isometry n
  obtain ⟨εr, hεr, hsmallr⟩ := exists_rigidity_smallness hCr.le hC₂.le
  obtain ⟨C₃, ε₃, hC₃, hε₃, hA₃⟩ := chart_family_gluing_smooth n (N + 1)
  let Ct : ℝ := 1000000 * (N + 1 : ℝ) * (1 + κ + Cr + C₂)
  have hCtdef : Ct = 1000000 * (N + 1 : ℝ) * (1 + κ + Cr + C₂) := rfl
  have hCt : 0 < Ct := by dsimp [Ct]; positivity
  clear_value Ct
  let C : ℝ := 100000000 * (1 + Cr + C₂ + κ + Ct + C₃ * Ct)
  have hCdef : C = 100000000 * (1 + Cr + C₂ + κ + Ct + C₃ * Ct) := rfl
  have hC : 0 < C := by dsimp [C]; positivity
  clear_value C
  let ε₄ : ℝ := min εr (min (ε₃ / (2 * Ct)) (1 / (10000 * C * (1 + κ + Ct + C₂))))
  have hε₄ : 0 < ε₄ := by dsimp [ε₄]; positivity
  have hC₂C : 100 * C₂ ≤ C := by
    rw [hCdef]
    linarith only [hCr, hC₂, hκ, hCt, mul_pos hC₃ hCt]
  have hε₄C : ε₄ ≤ 1 / (100 * C) := by
    apply (min_le_right _ _).trans
    apply (min_le_right _ _).trans
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [hC, hκ, hCt, hC₂]
  refine ⟨C, ε₄, hC, hε₄, hC₂C, hε₄C, ?_⟩
  intro Z inst z₀ εo εn εp s H hd Ra Rl Dc heo hen heo₄ hen₄ hs hH hRa
    hchartRa hRaDom hdom hmargin haccuracy To Go βo αo Ao Fo Wo po fo ρo
    _holdRadius hold Tn Gn cn βn αn An Fn Wn pn fn ρn hlocal hglued hoffset
  obtain ⟨holdGH, _holdTie, holdSmooth, holdClose, holdInj, holdRel, holdPosition,
    holdLoc, holdFactor, holdRho, holdMetric, holdCompat⟩ := hold
  obtain ⟨_hnet, hfinite, hdense, hgraph, hproper, hnewGH, hnewTie, hnewSmooth,
    hnewClose, _hpath⟩ := hlocal
  obtain ⟨hnewInj, _hnewCover, hnewRel, _hnewDisj, hnewPosition, _hnewRadial,
    hnewLoc, _hnewRegional, _hnewLocalMetric, hnewFactor, hnewRho, hnewMetric,
    hnewCompat⟩ := hglued
  have hscl : 200 * (H / 2) = 100 * H := by ring
  let βn' (j : Tn) := castBallMap hscl (βn j)
  let αn' (j : Tn) := castBallMap hscl (αn j)
  have hnewGH' (j : Tn) : IsGHChartPair n (j : Z) εn (100 * H)
      (show 0 < 100 * H by positivity) (βn' j) (αn' j) := castGHChartPair hscl (hnewGH j)
  have heor : εo ≤ εr := heo₄.trans (min_le_left _ _)
  have henr : εn ≤ εr := hen₄.trans (min_le_left _ _)
  obtain ⟨hsmall, hδ, hsmall₀, hsmall₁, hsmall₂, hradsmall⟩ :=
    hsmallr εo εn heo hen heor henr
  have hrjoint : ∀ (j : Tn) (k : To) (hc : dist (j : Z) (k : Z) ≤ Dc),
      ∃ K : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        (∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (20 * H),
          dist (K x) (compositeMap (βo k) (αn' j) hH hc hRaDom hsmall (hnewGH' j) x) ≤
            Cr * (εo + εn) * H) ∧ ‖K 0‖ ≤ Dc + (2800 * εn + 2400 * εo) * H := by
    intro j k hc
    exact hrigid hH hc hRaDom hsmall heo hen hδ (holdGH k) (hnewGH' j) haccuracy
  have hnewPosition' (j : Tn)
      (u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)))
      (u' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H))
      (hu : (u' : EuclideanSpace ℝ (Fin n)) = u) :
      dist (fn (pn j u)) (αn' j u' : Z) ≤ C₂ * εn * (H / 2) :=
    hnewPosition j u ⟨u', by simpa only [hscl] using u'.property⟩ hu
  obtain ⟨center, hc, K, hz, ϕ, hform, hϕ, hcover', hlift, hposition, hradial, _hK⟩ :=
    simultaneous_transport_charts To Tn βo αo βn' αn' po fo hH hen.le hchartRa hRaDom
      hdom hmargin haccuracy hsmall hsmall₀ hsmall₁ hsmall₂ holdGH hnewGH' holdInj
      holdPosition holdLoc hdense hoffset hrjoint
  let dom (j : Tn) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (4 * H)) :=
    isometry_chart_domain (K j) hH (hz j) hsmall₀ hdom ⟨x, hx⟩
  have hform' (j : Tn) (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H)) :
      ϕ j x = po (center j) ⟨K j x, dom j x x.property⟩ := hform j x
  have hcover : ∀ w : Wo, fo w ∈ Metric.closedBall z₀ s →
      ∃ (j : Tn) (x : EuclideanSpace ℝ (Fin n)),
        ‖x‖ < H ∧ ϕ j x = w ∧ dist (fo w) (j : Z) < H / 2 := by
    intro w hw
    obtain ⟨j, x, hx, hnorm, hnear⟩ := hcover' w hw
    exact ⟨j, x, hnorm, hx, hnear⟩
  let ψ (j : Tn) := extendChart (show 0 < 8 * (H / 2) by positivity) (pn j)
  have hψ : ∀ j, Set.InjOn (ψ j) (Metric.ball 0 (4 * H)) := by
    intro j
    simpa only [show 8 * (H / 2) = 4 * H by ring] using
      extendChart_injOn (show 0 < 8 * (H / 2) by positivity) (pn j) (hnewInj j)
  have hdisj : ∀ j k : Tn, j ≠ k → (cn j).succ = (cn k).succ →
      Disjoint (ϕ j '' Metric.ball 0 (4 * H)) (ϕ k '' Metric.ball 0 (4 * H)) :=
    same_color_images_disjoint ϕ fo hH hradsmall hradial hgraph hproper
  have hCbig : 1 ≤ C := by
    rw [hCdef]
    linarith only [hCr, hC₂, hκ, hCt, mul_pos hC₃ hCt]
  have hE : 0 < εo + εn := add_pos_of_nonneg_of_pos heo hen
  have hB : 0 < 1 + κ + Ct + C₂ := by positivity
  have heob : εo ≤ 1 / (10000 * C * (1 + κ + Ct + C₂)) :=
    heo₄.trans ((min_le_right _ _).trans (min_le_right _ _))
  have henb : εn ≤ 1 / (10000 * C * (1 + κ + Ct + C₂)) :=
    hen₄.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hjoint : C * (1 + κ + Ct + C₂) * (εo + εn) ≤ 1 / 5000 := by
    have hb := mul_le_mul_of_nonneg_left (add_le_add heob henb) (mul_pos hC hB).le
    have hid : C * (1 + κ + Ct + C₂) *
        (1 / (10000 * C * (1 + κ + Ct + C₂)) +
          1 / (10000 * C * (1 + κ + Ct + C₂))) = 1 / 5000 := by
      field_simp
      ring
    rwa [hid] at hb
  have hCE : C * (εo + εn) ≤ 1 / 5000 := by
    have hp := mul_nonneg (show 0 ≤ κ + Ct + C₂ by positivity) (mul_pos hC hE).le
    linarith only [hjoint, hp]
  have hBE : (1 + κ + Ct + C₂) * (εo + εn) ≤ 1 / 5000 := by
    have hp := mul_nonneg (sub_nonneg.mpr hCbig) (mul_pos hB hE).le
    linarith only [hjoint, hp]
  have hκsmall : κ * εo ≤ 1 / 100 := by
    have hp := mul_nonneg (show 0 ≤ 1 + Ct + C₂ by positivity) hE.le
    have hn := mul_nonneg hκ hen.le
    linarith only [hBE, hp, hn]
  let G (j k : Tn) := (overlapEquiv Go Fo.val center K j k :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  have hG : ∀ j k : Tn,
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H),
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H), ϕ j y ≠ ϕ k x) ∨
      (ContDiff ℝ ∞ (G j k) ∧ (∀ x, ‖fderiv ℝ (G j k) x‖ ≤ 2) ∧
        (∀ x, (2 * H) * ‖fderiv ℝ (fderiv ℝ (G j k)) x‖ ≤ 2) ∧
        (∀ x, G k j (G j k x) = x) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H),
          (G j k x ∈ Metric.ball 0 (4 * H) ↔
            ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H), ϕ j y = ϕ k x) ∧
          (G j k x ∈ Metric.ball 0 (4 * H) → ϕ j (G j k x) = ϕ k x))) := by
    intro j k
    rcases overlap_domain_alternative Go Fo.val po holdRel center K dom ϕ hform' j k with hd | hg
    · exact Or.inl hd
    · obtain ⟨hsm, hD, hD₂, _hb⟩ := overlap_analytic_bounds Go Fo.val Ao.val center K
        hH (mul_nonneg hκ heo) hκsmall holdSmooth holdClose j k
      exact Or.inr ⟨hsm, hD, hD₂, overlapEquiv_inverse Go Fo center K j k, hg⟩
  let : Finite Tn := hfinite.to_subtype
  have hnnet : Nonempty Tn := dense_net_nonempty hs hdense
  let j₀ : Tn := Classical.choice hnnet
  let : Nonempty Wn := ⟨pn j₀ ⟨0, Metric.mem_ball_self (by positivity)⟩⟩
  have hεA : Ct * (εo + εn) ≤ ε₃ := by
    have ho : εo ≤ ε₃ / (2 * Ct) :=
      heo₄.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hn : εn ≤ ε₃ / (2 * Ct) :=
      hen₄.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hb := mul_le_mul_of_nonneg_left (add_le_add ho hn) hCt.le
    have hid : Ct * (ε₃ / (2 * Ct) + ε₃ / (2 * Ct)) = ε₃ := by field_simp; ring
    rwa [hid] at hb
  obtain ⟨h, Hs, hHsSmooth, hHsBounds, hformula⟩ := hA₃ (2 * H) (Ct * (εo + εn))
    (by positivity) (by positivity) hεA (fun j : Tn => (cn j).succ) ϕ ψ
    (by simpa only [show 2 * (2 * H) = 4 * H by ring] using hϕ)
    (by simpa only [show 2 * (2 * H) = 4 * H by ring] using hψ)
    (by simpa only [show 2 * (2 * H) = 4 * H by ring] using hdisj) G
    (by simpa only [show 2 * (2 * H) = 4 * H by ring] using hG)
    (by
      intro j₁ j₂ hcolor htrigger D hD
      have htradius : (2 - (((cn j₂).succ.val : ℕ) : ℝ) / (N + 1 : ℝ)) * (2 * H) ≤ 4 * H := by
        have hp : 0 ≤ (((cn j₂).succ.val : ℕ) : ℝ) / (N + 1 : ℝ) := by positivity
        nlinarith only [hp, hH]
      obtain ⟨x₀, y₀, hx₀, hy₀, heq₀⟩ := htrigger
      simp only [Nat.cast_add, Nat.cast_one] at hx₀ hy₀ hD
      have hxmem : x₀ ∈ Metric.ball 0 (4 * H) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hx₀.trans_le htradius
      have hymem : y₀ ∈ Metric.ball 0 (4 * H) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hy₀.trans_le htradius
      have hjne : j₁ ≠ j₂ := by
        intro heq
        subst j₂
        exact (lt_irrefl _) hcolor
      have hcenters := centers_close_of_chart_overlap hH hradsmall
        (hradial j₁) (hradial j₂) hxmem hymem heq₀
      have hadj : Gn.Adj j₂ j₁ := (hgraph _ _).mpr
        ⟨hjne.symm, by rw [dist_comm]; linarith only [hcenters, hH]⟩
      obtain ⟨hGsm, hGD, _hGD₂, _hGinv, hGdomain⟩ := (hG j₁ j₂).resolve_left
        (fun hd => hd y₀ hymem x₀ hxmem heq₀)
      have hGLip : LipschitzWith 2 (G j₁ j₂) :=
        lipschitzWith_of_nnnorm_fderiv_le
          (hGsm.differentiable (by norm_num)) (fun x => hGD x)
      let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun z => Fn.val j₂ j₁ hadj (G j₁ j₂ z)
      let I := (overlapIsometry Go Ao.val center K j₁ j₂).trans (An.val j₂ j₁ hadj)
      let μ : ℝ := 36 * κ * (εo + εn)
      let c : ℝ := 2 * (Cr * (εo + εn) + (C₂ + 4000) * εo) + (κ + 800) * εn
      have hμ : 0 ≤ μ := by dsimp [μ]; positivity
      have hkE : κ * (εo + εn) ≤ 1 / 5000 := by
        have hp := mul_nonneg (show 0 ≤ 1 + Ct + C₂ by positivity) hE.le
        linarith only [hBE, hp]
      have hμone : μ ≤ 1 := by dsimp [μ]; linarith only [hkE]
      obtain ⟨_hgs, _hgd, _hgd₂, hgb⟩ := overlap_analytic_bounds Go Fo.val Ao.val center K
        hH (mul_nonneg hκ heo) hκsmall holdSmooth holdClose j₁ j₂
      have hμo : 36 * (κ * εo) ≤ μ := by
        dsimp [μ]
        linarith only [mul_nonneg hκ hen.le]
      have hμn : 2 * (κ * εn) ≤ μ := by
        dsimp [μ]
        linarith only [mul_nonneg hκ heo, mul_nonneg hκ hen.le]
      have hgb' : ∀ x,
          ‖G j₁ j₂ x - overlapIsometry Go Ao.val center K j₁ j₂ x‖ ≤ μ * H ∧
          ‖fderiv ℝ (G j₁ j₂) x - fderiv ℝ
            (overlapIsometry Go Ao.val center K j₁ j₂ : EuclideanSpace ℝ (Fin n) → _) x‖ ≤ μ ∧
          ‖fderiv ℝ (fderiv ℝ (G j₁ j₂)) x‖ ≤ μ / H := by
        intro x
        obtain ⟨h₀, h₁, h₂⟩ := hgb x
        refine ⟨h₀.trans ?_, h₁.trans ?_, h₂.trans ?_⟩
        · exact mul_le_mul_of_nonneg_right
            (by linarith only [hμo, mul_nonneg hκ heo]) hH.le
        · linarith only [hμo, mul_nonneg hκ heo]
        · exact div_le_div_of_nonneg_right hμo hH.le
      have hfb : ∀ x,
          ‖Fn.val j₂ j₁ hadj x - An.val j₂ j₁ hadj x‖ ≤ μ * H ∧
          ‖fderiv ℝ (Fn.val j₂ j₁ hadj : EuclideanSpace ℝ (Fin n) → _) x -
            fderiv ℝ (An.val j₂ j₁ hadj : EuclideanSpace ℝ (Fin n) → _) x‖ ≤ μ ∧
          ‖fderiv ℝ (fderiv ℝ (Fn.val j₂ j₁ hadj : EuclideanSpace ℝ (Fin n) → _)) x‖ ≤ μ / H := by
        intro x
        obtain ⟨h₀, h₁, h₂⟩ := hnewClose j₂ j₁ hadj x
        have h₂' := second_derivative_bound_of_isometry_defect
          (Fn.val j₂ j₁ hadj : EuclideanSpace ℝ (Fin n) → _) (An.val j₂ j₁ hadj) x h₂
        refine ⟨?_, ?_, ?_⟩
        · have hp := mul_le_mul_of_nonneg_right hμn hH.le
          linarith only [h₀, hp, mul_nonneg (mul_nonneg hκ hen.le) hH.le]
        · linarith only [h₁, hμn, mul_nonneg hκ hen.le]
        · have hdiv : κ * εn / (H / 2) = (2 * (κ * εn)) / H := by field_simp
          exact h₂'.trans (hdiv.le.trans (div_le_div_of_nonneg_right hμn hH.le))
      obtain ⟨_hT₂, hTI⟩ := contDiff_and_bounds_comp_near_isometries
        (G j₁ j₂) (Fn.val j₂ j₁ hadj : EuclideanSpace ℝ (Fin n) → _)
        (overlapIsometry Go Ao.val center K j₁ j₂) (An.val j₂ j₁ hadj) H μ hH hμ hμone
        (hGsm.of_le (by norm_num)) ((hnewSmooth j₂ j₁ hadj).of_le (by norm_num)) hgb' hfb
      have hlocalT : ∀ z y, ‖z‖ < 4 * H → ‖y‖ < 4 * H → ϕ j₁ y = ϕ j₂ z →
          ‖T z - z‖ ≤ c * H := by
        intro z y hz' hy' heq
        have hzmem : z ∈ Metric.ball 0 (4 * H) := by simpa only [Metric.mem_ball, dist_zero_right] using hz'
        have hymem' : y ∈ Metric.ball 0 (4 * H) := by simpa only [Metric.mem_ball, dist_zero_right] using hy'
        have hGz := (hGdomain z hzmem).1.mpr ⟨y, hymem', heq⟩
        have hGy : G j₁ j₂ z = y := hϕ j₁ hGz hymem' ((hGdomain z hzmem).2 hGz |>.trans heq.symm)
        let yn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) :=
          ⟨y, Metric.ball_subset_ball (by linarith only [hH]) hymem'⟩
        let zn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) :=
          ⟨z, Metric.ball_subset_ball (by linarith only [hH]) hzmem⟩
        have htie : ∃ p : Metric.ball (j₂ : Z) (100 * H),
            (p : Z) = (αn' j₁ yn : Z) ∧
            dist (An.val j₂ j₁ hadj y) (βn' j₂ p : EuclideanSpace ℝ (Fin n)) ≤ κ * εn * (H / 2) := by
          obtain ⟨p, hp, hb⟩ := hnewTie j₂ j₁ hadj
            ⟨y, by rw [Metric.mem_ball, dist_zero_right]; linarith only [hy', hH]⟩
          exact ⟨⟨p, by simpa only [hscl] using p.property⟩, hp, hb⟩
        have hp₁ := hposition j₁ ⟨y, hymem'⟩
        have hp₂ := hposition j₂ ⟨z, hzmem⟩
        have ht := dist_triangle (αn' j₁ yn : Z) (fo (ϕ j₁ y)) (αn' j₂ zn : Z)
        rw [dist_comm (αn' j₁ yn : Z) (fo (ϕ j₁ y)), heq] at ht
        have hpdist : dist (αn' j₁ yn : Z) (αn' j₂ zn : Z) ≤
            (2 * (Cr * (εo + εn) + (C₂ + 4000) * εo)) * H := by
          change dist (fo (ϕ j₁ y)) (αn' j₁ yn : Z) ≤ _ at hp₁
          rw [heq] at hp₁
          change dist (fo (ϕ j₂ z)) (αn' j₂ zn : Z) ≤ _ at hp₂
          linarith only [ht, hp₁, hp₂]
        have hb := new_transition_defect (βn' j₂) (αn' j₂) (αn' j₁)
          (An.val j₂ j₁ hadj) (Fn.val j₂ j₁ hadj : EuclideanSpace ℝ (Fin n) → _)
          hH (hnewGH' j₂) (fun x => (hnewClose j₂ j₁ hadj x).1) yn zn htie hpdist
        dsimp [T]
        rw [hGy]
        dsimp [c]
        linarith only [hb]
      have hmatchT : ∀ z y, ‖z‖ < 4 * H → ‖y‖ < 4 * H → ϕ j₁ y = ϕ j₂ z →
          ‖T z‖ < 4 * H → ψ j₂ (T z) = ψ j₁ y := by
        intro z y hz' hy' heq hTz
        have hzmem : z ∈ Metric.ball 0 (4 * H) := by simpa only [Metric.mem_ball, dist_zero_right] using hz'
        have hymem' : y ∈ Metric.ball 0 (4 * H) := by simpa only [Metric.mem_ball, dist_zero_right] using hy'
        have hGz := (hGdomain z hzmem).1.mpr ⟨y, hymem', heq⟩
        have hGy : G j₁ j₂ z = y := hϕ j₁ hGz hymem' ((hGdomain z hzmem).2 hGz |>.trans heq.symm)
        let uy : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)) :=
          ⟨y, by rw [Metric.mem_ball, dist_zero_right]; linarith only [hy']⟩
        let uz : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)) :=
          ⟨T z, by rw [Metric.mem_ball, dist_zero_right]; linarith only [hTz]⟩
        have heqnew : pn j₁ uy = pn j₂ uz := (hnewRel _ _ _ _).mpr
          (Or.inr ⟨hadj, by change Fn.val j₂ j₁ hadj y = T z; dsimp [T]; rw [hGy]⟩)
        change extendChart _ (pn j₂) uz = extendChart _ (pn j₁) uy
        rw [extendChart_apply, extendChart_apply]
        exact heqnew.symm
      obtain ⟨hεcolor, hcε, hbudget⟩ := transition_budgets N hκ hCr hC₂ hC₃ hCt hE heo hen
        hCtdef hCdef hjoint
      refine ⟨T, ?_⟩
      simpa only [show 2 * (2 * H) = 4 * H by ring] using
        shifted_gluing_overlap (ϕ j₁) (ϕ j₂) (ψ j₁) (ψ j₂) (G j₁ j₂) T I hH hcolor
          hεcolor hcε hbudget (hϕ j₁) hGdomain hGLip ((hnewSmooth j₂ j₁ hadj).comp hGsm)
          (fun x => (hTI x).1) (fun x => (hTI x).2.1) hlocalT hmatchT
          ⟨x₀, y₀, hx₀, hy₀, heq₀⟩ D hD)
  let movement : ℝ := (C / 100) * (εo + εn)
  let displacement : ℝ := 2 * C₃ * Ct * (εo + εn)
  let L : ℝ := 1 + C₃ * Ct * (εo + εn)
  have hsmallo : C₂ * εo ≤ 1 / 100 := by
    have hp := mul_nonneg (show 0 ≤ 1 + κ + Ct by positivity) hE.le
    have hn := mul_nonneg hC₂.le hen.le
    linarith only [hBE, hp, hn]
  have hsmalln : C₂ * εn ≤ 1 / 100 := by
    have hp := mul_nonneg (show 0 ≤ 1 + κ + Ct by positivity) hE.le
    have ho := mul_nonneg hC₂.le heo
    linarith only [hBE, hp, ho]
  have hsmallm : movement ≤ 1 / 100 := by dsimp [movement]; linarith only [hCE]
  have hdominates : 2 * C₃ * Ct + Cr + C₂ + 6000 ≤ C / 100 := by
    rw [hCdef]
    linarith only [hCr, hC₂, hκ, hCt, mul_pos hC₃ hCt]
  have hsmalld : displacement ≤ 1 / 100 := by
    have hp := mul_le_mul_of_nonneg_right hdominates hE.le
    have hn := mul_nonneg (show 0 ≤ Cr + C₂ + 6000 by positivity) hE.le
    dsimp [displacement]
    linarith only [hp, hn, hCE]
  have hHs : ∀ j x, ‖(Hs j).symm x - x‖ ≤ displacement * H := by
    intro j x
    have hb := (hHsBounds j x).2.2.1
    dsimp [displacement]
    linarith only [hb]
  have hLip : ∀ j x y, dist (Hs j x) (Hs j y) ≤ L * dist x y := by
    intro j x y
    simpa only [L, mul_assoc] using dist_le_mul_of_derivative_sub_id_bound (by positivity)
      ((hHsSmooth j).1.differentiable (by norm_num)) (fun x => (hHsBounds j x).2.1) x y
  have hLipinv : ∀ j x y, dist ((Hs j).symm x) ((Hs j).symm y) ≤ L * dist x y := by
    intro j x y
    simpa only [L, mul_assoc] using dist_le_mul_of_derivative_sub_id_bound (by positivity)
      ((hHsSmooth j).2.differentiable (by norm_num)) (fun x => (hHsBounds j x).2.2.2) x y
  have hmap : ∀ j x, ‖x‖ < 2 * H →
      ∃ u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)),
        (u : EuclideanSpace ℝ (Fin n)) = Hs j x ∧ pn j u = h (ϕ j x) := by
    intro j x hx
    obtain ⟨hmem, heq⟩ := hformula j x hx
    let u : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)) :=
      ⟨Hs j x, by rw [Metric.mem_ball, dist_zero_right]; linarith only [hmem]⟩
    exact ⟨u, rfl, (extendChart_apply _ (pn j) u).symm.trans heq.symm⟩
  have hchartmove : ∀ j x, ‖x‖ < 2 * H →
      dist (fn (h (ϕ j x))) (fo (ϕ j x)) ≤ movement * H := by
    intro j x hx
    obtain ⟨u, hu, humap⟩ := hmap j x hx
    let xb : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * H) :=
      ⟨x, by rw [Metric.mem_ball, dist_zero_right]; linarith only [hx, hH]⟩
    let xn : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) :=
      ⟨x, Metric.ball_subset_ball (by linarith only [hH]) xb.property⟩
    let un : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (100 * H) :=
      ⟨u, Metric.ball_subset_ball (by linarith only [hH]) u.property⟩
    have hp := hposition j xb
    have hn := hnewPosition' j u un rfl
    have hd := (abs_le.mp ((hnewGH' j).2.2.1 un xn)).2
    change dist (αn' j un : Z) (αn' j xn : Z) -
      dist (u : EuclideanSpace ℝ (Fin n)) x ≤ _ at hd
    have huclose := (hHsBounds j x).1
    rw [dist_eq_norm, hu] at hd
    have ht₁ := dist_triangle (fn (pn j u)) (αn' j un : Z) (fo (ϕ j x))
    have ht₂ := dist_triangle (αn' j un : Z) (αn' j xn : Z) (fo (ϕ j x))
    rw [dist_comm (αn' j xn : Z) (fo (ϕ j x))] at ht₂
    rw [← humap]
    have hcoeff :
        (2 * C₃ * Ct + Cr + C₂ + 6000) * (εo + εn) ≤ movement :=
      mul_le_mul_of_nonneg_right hdominates hE.le
    have hεon := mul_nonneg (mul_nonneg (show 0 ≤ C₂ + 4000 by positivity) hen.le) hH.le
    have hεno := mul_nonneg (mul_nonneg (show 0 ≤ C₂ + 4000 by positivity) heo) hH.le
    dsimp [movement] at hcoeff
    have hcH := mul_le_mul_of_nonneg_right hcoeff hH.le
    change dist (fo (ϕ j x)) (αn' j xn : Z) ≤ _ at hp
    dsimp [movement]
    nlinarith only [hn, hd, huclose, hp, ht₁, ht₂, hcH, hεon, hεno,
      mul_nonneg hC₂.le heo, mul_nonneg hC₂.le hen.le, heo, hen.le, hH]
  have hmove : ∀ w : Wo, fo w ∈ Metric.closedBall z₀ s →
      dist (fn (h w)) (fo w) ≤ movement * H := by
    intro w hw
    obtain ⟨j, x, hx, hxw, _hnear⟩ := hcover w hw
    rw [← hxw]
    exact hchartmove j x (by linarith only [hx, hH])
  have hchartinj : ∀ j, Set.InjOn h (ϕ j '' Metric.ball 0 (2 * H)) := by
    intro j
    exact glued_map_injOn_chart_image (ϕ j) (ψ j) h (Hs j)
      (by simpa only [show 2 * (2 * H) = 4 * H by ring] using hψ j) (hformula j)
  have hinjs : ∀ w₁ w₂, fo w₁ ∈ Metric.closedBall z₀ s → fo w₂ ∈ Metric.closedBall z₀ s →
      h w₁ = h w₂ → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ heq
    exact regional_injective_of_cover_lift ϕ fo fn h hH (by linarith only [hsmallm])
      hcover hlift hchartinj hmove hw₁ hw₂ heq
  have hinj : ∀ w₁ w₂, fo w₁ ∈ Metric.closedBall z₀ (s - H) →
      fo w₂ ∈ Metric.closedBall z₀ s → h w₁ = h w₂ → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ heq
    exact hinjs w₁ w₂ (Metric.closedBall_subset_closedBall (by linarith only [hH]) hw₁) hw₂ heq
  refine ⟨h, hmove, ?_, hinj, ?_⟩
  · have hfactor : ∀ e : ℝ, 0 ≤ e → e ≤ εo + εn → L * (1 + κ * e) ≤ 1 + C * (εo + εn) := by
      intro e he hesum
      have ha : 0 ≤ C₃ * Ct * (εo + εn) := by positivity
      have haone : C₃ * Ct * (εo + εn) ≤ 1 := by
        have hp := mul_le_mul_of_nonneg_right hdominates hE.le
        have hn := mul_nonneg (show 0 ≤ Cr + C₂ + 6000 by positivity) hE.le
        linarith only [hp, hn, hCE]
      have hprod := mul_le_mul_of_nonneg_right haone (mul_nonneg hκ he)
      have hk := mul_le_mul_of_nonneg_left hesum hκ
      have hdom : C₃ * Ct + 2 * κ ≤ C := by
        rw [hCdef]
        linarith only [hCr, hC₂, hκ, hCt, mul_pos hC₃ hCt]
      have hsum := mul_le_mul_of_nonneg_right hdom hE.le
      dsimp [L]
      linarith only [hprod, hk, hsum]
    exact short_metric_of_chartwise_control po pn fo fn ρo ρn center K dom ϕ h Hs hH hκ heo hen.le
      hsmallo hsmalln hsmallm hsmalld (by dsimp [L]; positivity) (by linarith only [mul_pos hC hE])
      (by linarith only [hCE]) (hfactor εo heo (by linarith only [hen.le]))
      (hfactor εn hen.le (by linarith only [heo])) hform' hcover hlift hdense hnewLoc
      holdFactor hnewFactor holdRho (fun w₁ w₂ => (hnewRho w₁ w₂).1)
      (fun w₁ w₂ hw hρ => holdCompat w₁ w₂ hw (Or.inl hρ))
      (fun w₁ w₂ hw hρ => hnewCompat w₁ w₂ hw (Or.inl hρ))
      holdMetric hnewMetric hmap hHs hLip hLipinv hmove hchartmove hinj
  · intro w' hw'
    exact regional_onto_of_chartwise_control ϕ pn fo fn h Hs hH hsmalln hsmalld hdense hnewLoc hHs
      (fun j x hx => (hformula j x hx).2) hchartmove w' hw'


end A4

theorem local_interscale_step_proof (n N : ℕ) (κ C₂ : ℝ) (hκ : 0 ≤ κ) (hC₂ : 0 < C₂) :
    ∃ C ε₄ : ℝ, 0 < C ∧ 0 < ε₄ ∧
    ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (εo εn εp s H hd Ra Rl Dc : ℝ),
      0 ≤ εo → 0 < εn → εo ≤ ε₄ → εn ≤ ε₄ → 0 ≤ s →
      ∀ (hH : 0 < H) (hRa : 0 < Ra),
      8 * hd ≤ Ra → Dc + 21 * H ≤ Ra → Dc + 5 * H ≤ 8 * hd → Dc + 2 * H ≤ Rl * H →
      εp * Ra ≤ 200 * εo * H →
      ∀ (To : Set Z) (Go : SimpleGraph To)
        (βo : (j : To) → Metric.ball (j : Z) Ra →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra)
        (αo : (j : To) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Ra →
          Metric.ball (j : Z) Ra)
        (Ao : {A : (a b : To) → Go.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : To) (hab : Go.Adj a b), A b a hab.symm = (A a b hab).symm})
        (Fo : {F : (a b : To) → Go.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : To) (hab : Go.Adj a b), F b a hab.symm = (F a b hab).symm})
        (Wo : Type u)
        (po : (j : To) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → Wo)
        (fo : Wo → Z) (ρo : Wo → Wo → ℝ),
      ((∃ a b : To, Go.Adj a b) → 8 * hd ≤ 44 * H) →
      IsOldLevelAtlas n z₀ κ C₂ εo εp s H hd Ra Rl hRa To Go βo αo Ao Fo po fo ρo →
      ∀ (Tn : Set Z) (Gn : SimpleGraph Tn) (cn : Tn → Fin N)
        (βn : (j : Tn) → Metric.ball (j : Z) (200 * (H / 2)) →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * (H / 2)))
        (αn : (j : Tn) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * (H / 2)) →
          Metric.ball (j : Z) (200 * (H / 2)))
        (An : {A : (a b : Tn) → Gn.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : Tn) (hab : Gn.Adj a b), A b a hab.symm = (A a b hab).symm})
        (Fn : {F : (a b : Tn) → Gn.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : Tn) (hab : Gn.Adj a b), F b a hab.symm = (F a b hab).symm})
        (Wn : Type u)
        (pn : (j : Tn) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (H / 2)) → Wn)
        (fn : Wn → Z) (ρn : Wn → Wn → ℝ),
      IsLocalLevelData n z₀ κ εn s (H / 2) (half_pos hH) Tn Gn cn βn αn An Fn →
      IsGluedLevel n z₀ κ C₂ εn s (H / 2) Tn Gn cn αn Fn pn fn ρn →
      (∀ j : Tn, ∃ k : To, dist (j : Z) (k : Z) ≤ Dc) →
      ∃ h : Wo → Wn,
        (∀ w : Wo, fo w ∈ Metric.closedBall z₀ s →
          dist (fn (h w)) (fo w) ≤ C * (εo + εn) * H) ∧
        (∀ w₁ w₂ : Wo, fo w₁ ∈ Metric.closedBall z₀ (s - H) →
          fo w₂ ∈ Metric.closedBall z₀ (s - H) →
          (1 + C * (εo + εn))⁻¹ * ρo w₁ w₂ ≤ ρn (h w₁) (h w₂) ∧
          ρn (h w₁) (h w₂) ≤ (1 + C * (εo + εn)) * ρo w₁ w₂) ∧
        (∀ w₁ w₂ : Wo, fo w₁ ∈ Metric.closedBall z₀ (s - H) →
          fo w₂ ∈ Metric.closedBall z₀ s → h w₁ = h w₂ → w₁ = w₂) ∧
        (∀ w' : Wn, fn w' ∈ Metric.closedBall z₀ s →
          ∃ w : Wo, h w = w' ∧ dist (fo w) (fn w') ≤ C * (εo + εn) * H) := by
  classical
  obtain ⟨C, ε₄, hC, hε₄, hC₂bound, hε₄small, hcontrol⟩ :=
    A4.local_gluing_control n N κ C₂ hκ hC₂
  refine ⟨C, ε₄, hC, hε₄, ?_⟩
  intro Z inst z₀ εo εn εp s H hd Ra Rl Dc heo hen hεo hεn hs hH hRa
    hchartRa hRaoffset hdom hmargin haccuracy To Go βo αo Ao Fo Wo po fo ρo
    hbound hold Tn Gn cn βn αn An Fn Wn pn fn ρn hlevel hglue hoffset
  obtain ⟨h, hmove, hshort, hinj, hsurj⟩ := hcontrol Z z₀ εo εn εp s H hd Ra Rl Dc
    heo hen hεo hεn hs hH hRa hchartRa hRaoffset hdom hmargin haccuracy
    To Go βo αo Ao Fo Wo po fo ρo hbound hold Tn Gn cn βn αn An Fn Wn pn fn ρn
    hlevel hglue hoffset
  have hE : 0 ≤ εo + εn := add_nonneg heo hen.le
  have hEH := mul_nonneg hE hH.le
  have hCEH := mul_nonneg hC.le hEH
  refine ⟨h, ?_, ?_, hinj, ?_⟩
  · intro w hw
    have hm := hmove w hw
    linarith only [hm, hCEH]
  · intro w₁ w₂ hw₁ hw₂
    by_cases hsmall : ρo w₁ w₂ < H / 2
    · exact hshort w₁ w₂ hw₁ hw₂ hsmall
    · have hw₁s : fo w₁ ∈ Metric.closedBall z₀ s :=
        Metric.closedBall_subset_closedBall (by linarith only [hH]) hw₁
      have hw₂s : fo w₂ ∈ Metric.closedBall z₀ s :=
        Metric.closedBall_subset_closedBall (by linarith only [hH]) hw₂
      have ho := hold.2.2.2.2.2.2.2.2.2.2.1 w₁ w₂
      have hn := hglue.2.2.2.2.2.2.2.2.2.2.2.1 (h w₁) (h w₂)
      have hd := A4.distance_error_of_movement ho hn (hmove w₁ hw₁s) (hmove w₂ hw₂s)
      have hco := mul_le_mul_of_nonneg_right hC₂bound (mul_nonneg heo hH.le)
      have hcn := mul_le_mul_of_nonneg_right hC₂bound (mul_nonneg hen.le hH.le)
      have hCenH := mul_nonneg hC.le (mul_nonneg hen.le hH.le)
      have herr : |ρn (h w₁) (h w₂) - ρo w₁ w₂| ≤ C * (εo + εn) * H / 20 := by
        linarith only [hd, hco, hcn, hCEH, hCenH]
      have hden : 0 < 100 * C := by positivity
      have hscale := (le_div_iff₀ hden).mp hε₄small
      have hco' := mul_le_mul_of_nonneg_left hεo hC.le
      have hcn' := mul_le_mul_of_nonneg_left hεn hC.le
      have hsmallη : C * (εo + εn) ≤ 1 := by
        linarith only [hscale, hco', hcn']
      exact A4.multiplicative_of_large_additive hH (mul_nonneg hC.le hE)
        hsmallη (le_of_not_gt hsmall) herr
  · intro w' hw'
    obtain ⟨w, hw, hdist⟩ := hsurj w' hw'
    refine ⟨w, hw, ?_⟩
    linarith only [hdist, hCEH]


end ReifenbergCheegerColding
