module

public import ReifenbergCheegerColding.Local.PackageConclusion
public import ReifenbergCheegerColding.Local.ZeroDimension
public import ReifenbergCheegerColding.Frozen.LocalLevelGluedSet
public import ReifenbergCheegerColding.Frozen.LocalInterscaleStep
public import ReifenbergCheegerColding.Frozen.LocalChartEdgeFamily
public import ReifenbergCheegerColding.Frozen.GlobalCocycleModification
public import ReifenbergCheegerColding.Frozen.GHEDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Construction half

For `n ≥ 1` the root flatness hypothesis produces every hypothesis of
`gigliViolo_conclusion_of_package` (bundled as `IsA6Package`), using Theorem 7.5,
the local chart edge family, the glued level and the interscale step.
Numerals (units `d`): `R = 3/4`, `h_i = R * lambda * 2^-i = (3/4000) 2^-i`,
`s = 33/40`, `b = 1/20`, package radius `r = R (1 - b) = 57/80`, level-0 chart radius
`8 hd = 15/16` (`hd = 15/128`). -/

@[expose] public section

open Set Metric Filter Topology
open scoped ENNReal ContDiff

universe u

namespace ReifenbergCheegerColding

/-! ## Definitions -/

/-- The root flatness hypothesis of Theorem 1.2, at accuracy `ε`. -/
def A6Flat (n : ℕ) {Z : Type*} [MetricSpace Z] (z₀ : Z) (ε : ℝ) : Prop :=
  ∀ (z : Z), z ∈ Metric.ball z₀ 1 → ∀ (r : ℝ), 0 < r → r < 1 →
    ghEDist (Metric.ball z r) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
      ≤ ENNReal.ofReal (ε * r)

/-- Level scale in `d`-units for the shifted index: `a6Scale i = R λ 2^-(i+1)`, the scale of the
`(i+1)`-st level (`R = 3/4`, `λ = 1/1000`). -/
noncomputable def a6Scale (i : ℕ) : ℝ := (3 / 4000) * (1 / 2 : ℝ) ^ (i + 1)

/-- Level-0 carrier: the Euclidean ball `B_{8 hd}(0)` lifted to universe `u`. -/
abbrev A6W0 (n : ℕ) (hd : ℝ) : Type u :=
  ULift.{u} (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd))

/-- Joint output of sealed A1 + Theorem 7.5 (`IsLocalLevelData`) and sealed A2 (`IsGluedLevel`)
at one level: net, graph, colouring, charts, `A`, `F`, carrier `W : Type u`, `p`, `f`, `ρ`. -/
structure A6Level (n : ℕ) {Z : Type u} [MetricSpace Z] (z₀ : Z) (N : ℕ)
    (κ C₂ ε s h : ℝ) (hh : 0 < h) : Type (u + 1) where
  T : Set Z
  G : SimpleGraph T
  c : T → Fin N
  β : (j : T) → Metric.ball (j : Z) (200 * h) →
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h)
  α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
    Metric.ball (j : Z) (200 * h)
  A : {A : (a b : T) → G.Adj a b →
      (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
    ∀ (a b : T) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm}
  F : {F : (a b : T) → G.Adj a b →
      (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
    ∀ (a b : T) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm}
  W : Type u
  p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W
  f : W → Z
  ρ : W → W → ℝ
  data : IsLocalLevelData n z₀ κ ε s h hh T G c β α A F
  glued : IsGluedLevel n z₀ κ C₂ ε s h T G c α F p f ρ

/-- Abstract output of the whole construction (shifted indexing): level `i` of this structure is
package level `i + 1`; `h0 : W0 → W 0` is the step `0 → 1` and `hs i : W i → W (i+1)` the step
`(i+1) → (i+2)`.  Only constants-free numerals appear in the step fields: all regions are
`closedBall z₀ (4/5)`, and the bounds are exactly the package bounds of the consumer.
Level 0 is `A6W0` with `f₀ = α0`, `ρ₀ = dist` (`R-A4-1`). -/
structure A6Steps (n : ℕ) {Z : Type u} [MetricSpace Z] (z₀ : Z) (hd ε C : ℝ)
    (α0 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → Metric.ball z₀ (8 * hd)) :
    Type (u + 1) where
  W : ℕ → Type u
  f : ∀ i, W i → Z
  ρ : ∀ i, W i → W i → ℝ
  E : ℕ → ℝ
  h0 : A6W0.{u} n hd → W 0
  hs : ∀ i, W i → W (i + 1)
  ρ_nonneg : ∀ i w w', 0 ≤ ρ i w w'
  err : ∀ i w w', |ρ i w w' - dist (f i w) (f i w')| ≤ (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ (i + 1)
  E_tendsto : Tendsto E atTop (𝓝 0)
  E_le : ∀ i, E i ≤ 1 / 200
  dense : ∀ i (z : Z), z ∈ Metric.ball z₀ (1 / 2) → ∃ w, dist (f i w) z ≤ E i
  pos0 : ∀ w : A6W0.{u} n hd, dist (α0 w.down : Z) z₀ ≤ 4 / 5 →
    dist (f 0 (h0 w)) (α0 w.down : Z) ≤ 1 / 2000
  mul0 : ∀ w w' : A6W0.{u} n hd, dist (α0 w.down : Z) z₀ ≤ 4 / 5 →
    dist (α0 w'.down : Z) z₀ ≤ 4 / 5 →
    (1 / 2) * dist w.down w'.down ≤ ρ 0 (h0 w) (h0 w') ∧
      ρ 0 (h0 w) (h0 w') ≤ 2 * dist w.down w'.down
  surj0 : ∀ w', dist (f 0 w') z₀ ≤ 4 / 5 →
    ∃ w : A6W0.{u} n hd, h0 w = w' ∧ dist (α0 w.down : Z) (f 0 w') ≤ 1 / 2000
  posS : ∀ i w, dist (f i w) z₀ ≤ 4 / 5 →
    dist (f (i + 1) (hs i w)) (f i w) ≤ 2 * (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ (i + 1)
  mulS : ∀ i w₁ w₂, dist (f i w₁) z₀ ≤ 4 / 5 → dist (f i w₂) z₀ ≤ 4 / 5 →
    (1 + 2 * C * ε)⁻¹ * ρ i w₁ w₂ ≤ ρ (i + 1) (hs i w₁) (hs i w₂) ∧
      ρ (i + 1) (hs i w₁) (hs i w₂) ≤ (1 + 2 * C * ε) * ρ i w₁ w₂
  surjS : ∀ i w', dist (f (i + 1) w') z₀ ≤ 4 / 5 →
    ∃ w, hs i w = w' ∧ dist (f i w) (f (i + 1) w') ≤ 2 * (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ (i + 1)

/-- Bundled package: exactly the hypotheses of `gigliViolo_conclusion_of_package` (same order),
the dependent `hr` being a parameter. -/
def IsA6Package (n : ℕ) {Z : Type u} [MetricSpace Z] (z₀ : Z)
    (r C c₁ c₂ ε b a c₀ d η ρ₀ : ℝ) (hr : 0 < r)
    (f : ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → Z)
    (ρ : ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → ℝ)
    (e : ℕ → ℝ) : Prop :=
  r ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε ∧ 0 < b ∧ b < 1 / 10 ∧ C * ε < 1 / 100 ∧
  (∀ i x y, 0 ≤ ρ i x y) ∧
  (∀ x y, ρ 0 x y = dist x y) ∧
  (∀ x y, c₁ * dist x y ≤ ρ 1 x y ∧ ρ 1 x y ≤ c₂ * dist x y) ∧
  (∀ i, 1 ≤ i → ∀ x y,
    (1 + 2 * C * ε)⁻¹ * ρ i x y ≤ ρ (i + 1) x y ∧ ρ (i + 1) x y ≤ (1 + 2 * C * ε) * ρ i x y) ∧
  (∀ i, 1 ≤ i → ∀ x y,
    |ρ i x y - dist (f i x) (f i y)| ≤ (C * ε * b) * (1 / 2 : ℝ) ^ i) ∧
  (∀ x, dist (f 1 x) (f 0 x) ≤ b / 100) ∧
  (∀ i, 1 ≤ i → ∀ x,
    dist (f (i + 1) x) (f i x) ≤ 2 * (C * ε * b) * (1 / 2 : ℝ) ^ i) ∧
  Tendsto e atTop (𝓝 0) ∧ (∀ i, e i ≤ η) ∧
  2 * (C * ε * b) + b / 100 ≤ e 0 ∧
  (∀ i, 1 ≤ i → 4 * (C * ε * b) * (1 / 2 : ℝ) ^ i ≤ e i) ∧
  (∀ i (z : Z), z ∈ Metric.ball z₀ (1 / 2) → ∃ x, dist (f i x) z ≤ e i) ∧
  dist (f 0 ⟨0, Metric.mem_ball_self hr⟩) z₀ ≤ c₀ ∧
  (∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
    dist (x : EuclideanSpace ℝ (Fin n)) 0 ≤
      dist (f 0 x) (f 0 ⟨0, Metric.mem_ball_self hr⟩) + a) ∧
  (∀ i x, dist (f i x) (f 0 x) ≤ d) ∧
  ρ₀ < r ∧ 1 / 2 + a + c₀ + d + η ≤ ρ₀

/-- The consumer, applied to a bundled package. -/
theorem gigliViolo_conclusion_of_A6Package (n : ℕ) {Z : Type u} [MetricSpace Z] [CompleteSpace Z]
    (z₀ : Z) (r C c₁ c₂ ε b a c₀ d η ρ₀ : ℝ) (hr : 0 < r)
    (f : ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → Z)
    (ρ : ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → ℝ)
    (e : ℕ → ℝ) (h : IsA6Package n z₀ r C c₁ c₂ ε b a c₀ d η ρ₀ hr f ρ e) :
    ∃ (F : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 → Z) (β H K : ℝ),
      0 < β ∧ β < 1 ∧ 0 < H ∧ 0 < K ∧ Function.Injective F ∧
      (∀ x y, dist (F x) (F y) ≤ H * dist x y ^ β) ∧
      (∀ x y, dist x y ≤ K * dist (F x) (F y) ^ β) ∧
      Metric.ball z₀ (1 / 2) ⊆ range F := by
  obtain ⟨hr1, hC, hc₁, hc₂, hε, hb, hb', hsmall, hρ, hρ₀, hinitial, hmul, herr, hzero, hmove,
    he, he_bound, he_zero, he_pos, hdense, hcenter, hdist, hmoveAll, hρ₀r, hbudget⟩ := h
  exact gigliViolo_conclusion_of_package n z₀ r C c₁ c₂ ε b a c₀ d η ρ₀ hr hr1 hC hc₁ hc₂ hε
    hb hb' hsmall f ρ hρ hρ₀ hinitial hmul herr hzero hmove e he he_bound he_zero he_pos
    hdense hcenter hdist hmoveAll hρ₀r hbudget

/-! ## Scale lemmas (elementary) -/

lemma a6Scale_pos (i : ℕ) : 0 < a6Scale i := by unfold a6Scale; positivity

lemma a6Scale_le (i : ℕ) : a6Scale i ≤ 3 / 8000 := by
  unfold a6Scale
  have : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero i)
  linarith

lemma a6Scale_succ (i : ℕ) : a6Scale (i + 1) = a6Scale i / 2 := by
  unfold a6Scale; rw [pow_succ]; ring

lemma a6Scale_zero : a6Scale 0 = 3 / 8000 := by unfold a6Scale; norm_num

lemma a6Scale_window (i : ℕ) : 200 * a6Scale i < 1 := by
  have := a6Scale_le i; linarith

lemma a6Scale_margin (i : ℕ) : 4 / 5 ≤ 33 / 40 - a6Scale i := by
  have := a6Scale_le i; linarith

lemma a6Scale_tendsto : Tendsto a6Scale atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat (f := fun k : ℕ => (1 / 2 : ℝ) ^ k) 1).2
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have h2 := h.const_mul (3 / 4000 : ℝ)
  have hfun : a6Scale = fun k : ℕ => (3 / 4000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
    funext k; rfl
  rw [hfun]; simpa using h2

lemma a6_move_arith {C ε : ℝ} (i : ℕ) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    2 * C * ε * a6Scale i ≤ 2 * (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ (i + 1) := by
  unfold a6Scale
  have hp : 0 ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
  have hCε : 0 ≤ C * ε := mul_nonneg hC hε
  linarith [mul_nonneg hCε hp]

lemma a6_err_arith {C C₂ ε : ℝ} (i : ℕ) (hCC : C₂ ≤ C) (hC₂ : 0 ≤ C₂) (hε : 0 ≤ ε) :
    C₂ * ε * a6Scale i ≤ (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ (i + 1) := by
  unfold a6Scale
  have hp : 0 ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
  linarith [mul_nonneg (mul_nonneg hε hp) (sub_nonneg.2 hCC), mul_nonneg (mul_nonneg hε hp) hC₂]

lemma a6_E_le {C C₂ ε : ℝ} (i : ℕ) (hCC : C₂ ≤ C) (_hC₂ : 5600 ≤ C₂) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 10000) (hCε : C * ε ≤ 1 / 200) :
    (1 + (C₂ + 3200) * ε) * a6Scale i ≤ 1 / 200 := by
  have h1 : C₂ * ε ≤ C * ε := mul_le_mul_of_nonneg_right hCC hε.le
  have h2 : (1 + (C₂ + 3200) * ε) ≤ 2 := by linarith
  have h3 := a6Scale_le i
  have h4 := (a6Scale_pos i).le
  calc (1 + (C₂ + 3200) * ε) * a6Scale i ≤ 2 * (3 / 8000) := mul_le_mul h2 h3 h4 (by norm_num)
    _ ≤ 1 / 200 := by norm_num

/-! ## Level lemmas -/

section Level

variable {n N : ℕ} {Z : Type u} [MetricSpace Z] {z₀ : Z} {κ C₂ ε s h : ℝ} {hh : 0 < h}

/-- `0 ≤ ρ` on a glued level, from the gauge clause (11) of `IsGluedLevel`. -/
theorem A6Level.rho_nonneg (L : A6Level.{u} n z₀ N κ C₂ ε s h hh) (w₁ w₂ : L.W) :
    0 ≤ L.ρ w₁ w₂ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -, -⟩ := L.glued
  rcases le_or_gt (glueChartGauge n L.T h L.p w₁ w₂) (ENNReal.ofReal (2 * h)) with hle | hlt
  · rw [(h11 w₁ w₂).1 hle]; exact ENNReal.toReal_nonneg
  · rw [(h11 w₁ w₂).2 hlt]; exact dist_nonneg

/-- Clause (12) of `IsGluedLevel`: `|ρ - dist (f ·) (f ·)| ≤ C₂ ε h` globally. -/
theorem A6Level.err (L : A6Level.{u} n z₀ N κ C₂ ε s h hh) (w₁ w₂ : L.W) :
    |L.ρ w₁ w₂ - dist (L.f w₁) (L.f w₂)| ≤ C₂ * ε * h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := L.glued
  exact h12 w₁ w₂

/-- Density of the glued level over the net region: for `x` in
`closedBall z₀ s` take a net point `j` with `dist x j < h` (`IsLocalLevelData` clause 3), the
point `p j 0`, glued clause (5) with `u = u' = 0` (`dist (f (p j 0)) (α j 0) ≤ C₂ ε h`) and the
chart-pair clause 8 (`dist (α j 0) j ≤ 16 ε (200 h) = 3200 ε h`). -/
theorem A6Level.dense (L : A6Level.{u} n z₀ N κ C₂ ε s h hh) :
    ∀ z ∈ Metric.closedBall z₀ s, ∃ w : L.W,
      dist (L.f w) z ≤ (1 + (C₂ + 3200) * ε) * h := by
  intro z hz
  obtain ⟨-, -, hdense, -, -, hchart, -⟩ := L.data
  obtain ⟨y, hy, hzy⟩ := hdense z hz
  obtain ⟨-, -, -, -, h5, -⟩ := L.glued
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) :=
    Metric.mem_ball_self (by positivity)
  have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) :=
    Metric.mem_ball_self (by positivity)
  refine ⟨L.p ⟨y, hy⟩ ⟨0, h0⟩, ?_⟩
  have e1 := h5 ⟨y, hy⟩ ⟨0, h0⟩ ⟨0, h0'⟩ rfl
  have e2 := (hchart ⟨y, hy⟩).2.2.2.2.2.2.2.1
  calc dist (L.f (L.p ⟨y, hy⟩ ⟨0, h0⟩)) z
      ≤ dist (L.f (L.p ⟨y, hy⟩ ⟨0, h0⟩)) (L.α ⟨y, hy⟩ ⟨0, h0'⟩ : Z) +
        dist (L.α ⟨y, hy⟩ ⟨0, h0'⟩ : Z) y + dist y z := dist_triangle4 _ _ _ _
    _ ≤ C₂ * ε * h + 16 * ε * (200 * h) + h := by
        rw [dist_comm y z]; linarith
    _ = (1 + (C₂ + 3200) * ε) * h := by ring

end Level

/-! ## Bridge lemmas (ordinary lemmas, statements from the audited A4 candidate) -/

/-- **Bridge lemma (NOT an anchor).** An A2 level is an old-level atlas, with the constant
`C₂` enlarged to any `C₂' ≥ C₂`: scale `H = hd = h`, pair radius `Ra = 200 h`, localisation
range `Rl = 6`, pair accuracy `εp = ε`. -/
theorem isOldLevelAtlas_of_isGluedLevel (n : ℕ) {Z : Type*} [MetricSpace Z] (z₀ : Z)
    (κ C₂ C₂' ε s h : ℝ) (hh : 0 < h) (hε : 0 ≤ ε) (hC : C₂ ≤ C₂') {N : ℕ}
    (T : Set Z) (G : SimpleGraph T) (c : T → Fin N)
    (β : (j : T) → Metric.ball (j : Z) (200 * h) →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
    (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
      Metric.ball (j : Z) (200 * h))
    (A : {A : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (F : {F : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    {W : Type*}
    (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W)
    (f : W → Z) (ρ : W → W → ℝ)
    (hP : IsLocalLevelData n z₀ κ ε s h hh T G c β α A F)
    (hQ : IsGluedLevel n z₀ κ C₂ ε s h T G c α F p f ρ) :
    IsOldLevelAtlas n z₀ κ C₂' ε ε s h h (200 * h) 6 (mul_pos (by norm_num) hh)
      T G β α A F p f ρ := by
  obtain ⟨-, -, -, -, -, hchart, htie, hsm, hcl, -⟩ := hP
  obtain ⟨h1, -, h3, -, h5, -, h7, -, -, h10, h11, h12, h13⟩ := hQ
  have hεh : 0 ≤ ε * h := by positivity
  have hd : C₂ * ε * h ≤ C₂' * ε * h := by
    have := mul_le_mul_of_nonneg_right hC hεh
    linarith
  have hd' : C₂ * ε ≤ C₂' * ε := mul_le_mul_of_nonneg_right hC hε
  refine ⟨hchart, ?_, hsm, hcl, h1, h3, ?_, ?_, h10, fun w₁ w₂ hg => (h11 w₁ w₂).1 hg, ?_, h13⟩
  · intro a b hab x x' hx
    have hx' : x' = Set.inclusion (Metric.ball_subset_ball (by linarith only [hh])) x :=
      Subtype.ext hx
    subst hx'
    exact htie a b hab x
  · intro j u u' hu
    exact (h5 j u u' hu).trans hd
  · intro j w r hr hw
    obtain ⟨u, hu, hn⟩ := h7 j w r (by linarith) hw
    exact ⟨u, hu, hn.trans_le (mul_le_mul_of_nonneg_right (by linarith) hh.le)⟩
  · intro w₁ w₂
    exact (h12 w₁ w₂).trans hd

/-- **Monotonicity lemma (NOT an anchor).** `IsGluedLevel` is monotone in `C₂`. -/
theorem isGluedLevel_mono (n : ℕ) {Z : Type*} [MetricSpace Z] (z₀ : Z)
    (κ C₂ C₂' ε s h : ℝ) (hh : 0 < h) (hε : 0 ≤ ε) (hC : C₂ ≤ C₂') {N : ℕ}
    (T : Set Z) (G : SimpleGraph T) (c : T → Fin N)
    (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
      Metric.ball (j : Z) (200 * h))
    (F : {F : (a b : T) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    {W : Type*}
    (p : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * h) → W)
    (f : W → Z) (ρ : W → W → ℝ)
    (hQ : IsGluedLevel n z₀ κ C₂ ε s h T G c α F p f ρ) :
    IsGluedLevel n z₀ κ C₂' ε s h T G c α F p f ρ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hQ
  have hεh : 0 ≤ ε * h := by positivity
  have hd : C₂ * ε * h ≤ C₂' * ε * h := by
    have := mul_le_mul_of_nonneg_right hC hεh
    linarith
  have hd' : C₂ * ε ≤ C₂' * ε := mul_le_mul_of_nonneg_right hC hε
  refine ⟨h1, h2, h3, h4, ?_, h6, ?_, ?_, ?_, h10, h11, ?_, h13⟩
  · intro j u u' hu
    exact (h5 j u u' hu).trans hd
  · intro j w r hr hw
    obtain ⟨u, hu, hn⟩ := h7 j w r hr hw
    exact ⟨u, hu, hn.trans_le (mul_le_mul_of_nonneg_right (by linarith) hh.le)⟩
  · intro w hw
    obtain ⟨j, u, hu, hn⟩ := h8 w hw
    exact ⟨j, u, hu, hn.trans_le (mul_le_mul_of_nonneg_right (by linarith) hh.le)⟩
  · intro j u v
    exact (h9 j u v).trans hd
  · intro w₁ w₂
    exact (h12 w₁ w₂).trans hd

/-! ## A1 + Theorem 7.5 ⇒ `IsLocalLevelData` (copy of the lead's proved composition check) -/

theorem exists_local_level_data_of_flatness (n : ℕ) :
    ∃ (N : ℕ) (κ ε₀ : ℝ), 3 ≤ N ∧ 0 ≤ κ ∧ 0 < ε₀ ∧
    ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      (∀ z ∈ Metric.ball z₀ 1, ∀ r : ℝ, 0 < r → r < 1 →
        ghEDist (Metric.ball z r)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤ ENNReal.ofReal (ε * r)) →
      ∀ (s h : ℝ) (hh : 0 < h), 0 ≤ s → s < 1 → 200 * h < 1 →
      ∃ (T : Set Z) (G : SimpleGraph T) (c : T → Fin N)
        (β : (j : T) → Metric.ball (j : Z) (200 * h) →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h))
        (α : (j : T) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (200 * h) →
          Metric.ball (j : Z) (200 * h))
        (A : {A : (a b : T) → G.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : T) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
        (F : {F : (a b : T) → G.Adj a b →
            (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
          ∀ (a b : T) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm}),
        IsLocalLevelData n z₀ κ ε s h hh T G c β α A F := by
  obtain ⟨N, C, ε₁, hN, hC, hε₁, -, hA1⟩ := exists_local_chart_edge_family.{u} n
  obtain ⟨Cg, βbar, hCg, hβbar, h75⟩ := exists_smooth_global_cocycle_modification n N
  refine ⟨N, max C (Cg * C), min ε₁ (βbar / (2 * C)), hN,
    le_trans hC.le (le_max_left _ _), lt_min hε₁ (by positivity), ?_⟩
  intro Z _ z₀ ε hε hεle hflat s h hh hs0 hs1 hwin
  have hεε₁ : ε ≤ ε₁ := le_trans hεle (min_le_left _ _)
  have hεβ : ε ≤ βbar / (2 * C) := le_trans hεle (min_le_right _ _)
  obtain ⟨T, G, c, β, α, A, hTsub, hTfin, -, hdense, hadj, -, hproper, hnbr, hchart, htie,
    hB, hCyc⟩ := hA1 Z z₀ ε hε hεε₁ hflat s h hh hs0 hs1 hwin
  have : Finite T := hTfin.to_subtype
  have hβlt : C * ε < βbar := by
    have h2C : 0 < 2 * C := by positivity
    have : C * ε ≤ C * (βbar / (2 * C)) := mul_le_mul_of_nonneg_left hεβ hC.le
    have hval : C * (βbar / (2 * C)) = βbar / 2 := by field_simp
    linarith
  obtain ⟨F, hFsmooth, hFbd, hFpath⟩ := h75 h hh N hN le_rfl G c hproper hnbr A hB (C * ε)
    (by positivity) hβlt hCyc
  have hκC : C ≤ max C (Cg * C) := le_max_left _ _
  have hκg : Cg * C ≤ max C (Cg * C) := le_max_right _ _
  refine ⟨T, G, c, β, α, A, F, hTsub, hTfin, hdense, hadj, hproper, hchart, ?_, hFsmooth, ?_,
    hFpath⟩
  · intro a b hab x
    obtain ⟨y, hy, hd⟩ := htie a b hab x
    refine ⟨y, hy, le_trans hd ?_⟩
    have : 0 ≤ ε * h := by positivity
    nlinarith
  · intro a b hab x
    obtain ⟨h1, h2, h3⟩ := hFbd a b hab x
    have hεh : 0 ≤ ε * h := by positivity
    have hεh' : 0 ≤ ε / h := by positivity
    refine ⟨le_trans h1 ?_, le_trans h2 ?_, le_trans h3 ?_⟩
    · linarith [mul_le_mul_of_nonneg_right hκg hεh]
    · linarith [mul_le_mul_of_nonneg_right hκg hε.le]
    · have e1 : Cg * (C * ε) / h = (Cg * C) * (ε / h) := by ring
      have e2 : max C (Cg * C) * ε / h = max C (Cg * C) * (ε / h) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_right hκg hεh'

/-! ## The family of levels -/

/-- For `n` there are constants `N, κ, C₂ ≥ 5600, ε₂` such that for every
`ε ≤ ε₂` under flatness and every admissible `(s, h)` there is an `A6Level` (with
`C₂` enlarged to `max C₂ 5600` by `isGluedLevel_mono`). -/
theorem a6_level_family (n : ℕ) :
    ∃ (N : ℕ) (κ C₂ ε₂ : ℝ), 3 ≤ N ∧ 0 ≤ κ ∧ 5600 ≤ C₂ ∧ 0 < ε₂ ∧
    ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ), 0 < ε → ε ≤ ε₂ → A6Flat n z₀ ε →
      ∀ (s h : ℝ) (hh : 0 < h), 0 ≤ s → s < 1 → 200 * h < 1 →
        Nonempty (A6Level.{u} n z₀ N κ C₂ ε s h hh) := by
  obtain ⟨N, κ, ε₀, hN, hκ, hε₀, hdata⟩ := exists_local_level_data_of_flatness.{u} n
  obtain ⟨C₂a, ε₂a, hC₂a, hε₂a, -, hglue⟩ := exists_local_level_glued_set.{u} n κ hκ
  refine ⟨N, κ, max C₂a 5600, min ε₀ ε₂a, hN, hκ, le_max_right _ _, lt_min hε₀ hε₂a, ?_⟩
  intro Z _ z₀ ε hε hεle hflat s h hh hs0 hs1 hwin
  obtain ⟨T, G, c, β, α, A, F, hD⟩ :=
    hdata Z z₀ ε hε (hεle.trans (min_le_left _ _)) hflat s h hh hs0 hs1 hwin
  obtain ⟨W, p, f, ρ, hQ⟩ :=
    hglue Z z₀ ε hε.le (hεle.trans (min_le_right _ _)) s h hh N T G c β α A F hD
  exact ⟨⟨T, G, c, β, α, A, F, W, p, f, ρ, hD,
    isGluedLevel_mono n z₀ κ C₂a (max C₂a 5600) ε s h hh hε.le (le_max_left _ _)
      T G c α F p f ρ hQ⟩⟩

/-! ## Level 0 -/

/-- Vacuous initial isometries on the edgeless graph `⊥`. -/
def a6TrivialA (n : ℕ) {Z : Type u} (T : Set Z) :
    {A : (a b : T) → (⊥ : SimpleGraph T).Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : (⊥ : SimpleGraph T).Adj a b), A b a hab.symm = (A a b hab).symm} :=
  ⟨fun _ _ hab => ((SimpleGraph.bot_adj _ _).1 hab).elim,
   fun _ _ hab => ((SimpleGraph.bot_adj _ _).1 hab).elim⟩

/-- Vacuous smooth family on the edgeless graph `⊥`. -/
def a6TrivialF (n : ℕ) {Z : Type u} (T : Set Z) :
    {F : (a b : T) → (⊥ : SimpleGraph T).Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : T) (hab : (⊥ : SimpleGraph T).Adj a b), F b a hab.symm = (F a b hab).symm} :=
  ⟨fun _ _ hab => ((SimpleGraph.bot_adj _ _).1 hab).elim,
   fun _ _ hab => ((SimpleGraph.bot_adj _ _).1 hab).elim⟩

private lemma a6_gauge_single (n : ℕ) {Z : Type u} (z₀ : Z) (hd : ℝ)
    (a b : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)) :
    glueChartGauge n ({z₀} : Set Z) hd
      (fun (_ : ({z₀} : Set Z)) u => (ULift.up u : A6W0.{u} n hd)) (ULift.up a) (ULift.up b) =
      ENNReal.ofReal ‖(a : EuclideanSpace ℝ (Fin n)) - (b : EuclideanSpace ℝ (Fin n))‖ := by
  unfold glueChartGauge
  apply le_antisymm
  · exact iInf_le_of_le ⟨z₀, rfl⟩ (iInf_le_of_le a (iInf_le_of_le b
      (iInf_le_of_le rfl (iInf_le_of_le rfl le_rfl))))
  · refine le_iInf fun j => le_iInf fun u₁ => le_iInf fun u₂ => le_iInf fun h1 =>
      le_iInf fun h2 => ?_
    have e1 : u₁ = a := by simpa using h1
    have e2 : u₂ = b := by simpa using h2
    subst e1 e2
    exact le_rfl

/-- **Level 0.** Level 0 is an `IsOldLevelAtlas`: `T = {z₀}`, `G = ⊥`,
`W = ULift (B_{8hd}(0))`, `p = up`, `f = α z₀`, `ρ = dist`, `Ra = 8 hd`, `εp = ε`, with the
absolute-accuracy relation `ε Ra ≤ 200 εo H` and `C₂ ≥ 5600`.  Chart pair from
`exists_compatible_ball_charts_with_radial_bounds` transported to the subtype `{z₀}`
(`rcases j with ⟨j, rfl⟩`); clauses (8) and (11) use `28 ε Ra ≤ 5600 εo H ≤ C₂ εo H`; clause (12)
and (10): the gauge of a single chart with `p = up` is `ofReal ‖u₁ - u₂‖`. -/
theorem a6_level_zero_atlas (n : ℕ) (κ C₂ : ℝ) (hκ : 0 ≤ κ) (hC₂ : 5600 ≤ C₂)
    {Z : Type u} [MetricSpace Z] (z₀ : Z) (ε εo s H hd Rl : ℝ) (hR : 0 < 8 * hd)
    (hε : 0 < ε) (hεo : 0 ≤ εo) (hH : 0 < H)
    (hεRa : ε * (8 * hd) ≤ 200 * εo * H)
    (hflat0 : ghEDist (Metric.ball z₀ (8 * hd))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd)) ≤ ENNReal.ofReal (ε * (8 * hd))) :
    ∃ (β : (j : ({z₀} : Set Z)) → Metric.ball (j : Z) (8 * hd) →
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd))
      (α : (j : ({z₀} : Set Z)) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) →
          Metric.ball (j : Z) (8 * hd)),
      IsOldLevelAtlas n z₀ κ C₂ εo ε s H hd (8 * hd) Rl hR ({z₀} : Set Z) ⊥ β α
        (a6TrivialA n _) (a6TrivialF n _)
        (fun _ u => (ULift.up u : A6W0.{u} n hd))
        (fun w => ((α ⟨z₀, Set.mem_singleton z₀⟩ w.down : Metric.ball z₀ (8 * hd)) : Z))
        (fun w w' => dist w.down w'.down) := by
  choose β α hpair using fun j : ({z₀} : Set Z) =>
    exists_compatible_ball_charts_with_radial_bounds n (j : Z) hε hR
      (by rw [show (j : Z) = z₀ from j.2]; exact hflat0)
  refine ⟨β, α, ?_⟩
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hεoH : 0 ≤ εo * H := mul_nonneg hεo hH.le
  have hεR : 0 ≤ ε * (8 * hd) := mul_nonneg hε.le hR.le
  have hpos : 0 ≤ C₂ * εo * H := by
    have := mul_nonneg hC₂0 hεoH
    linarith
  have h16 : 16 * ε * (8 * hd) ≤ C₂ * εo * H := by
    have := mul_nonneg (sub_nonneg.2 hC₂) hεoH
    linarith
  have h12 : 12 * ε * (8 * hd) ≤ C₂ * εo * H := by linarith
  have hrho : ∀ a b : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd),
      dist a b = ‖(a : EuclideanSpace ℝ (Fin n)) - (b : EuclideanSpace ℝ (Fin n))‖ := by
    intro a b; rw [Subtype.dist_eq, dist_eq_norm]
  have hbot : ∀ (a b : ({z₀} : Set Z)), (⊥ : SimpleGraph ({z₀} : Set Z)).Adj a b → False :=
    fun a b hab => (SimpleGraph.bot_adj _ _).1 hab
  refine ⟨fun j => hpair j, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; exact (hbot a b hab).elim
  · intro a b hab; exact (hbot a b hab).elim
  · intro a b hab; exact (hbot a b hab).elim
  · intro j u v h; exact ULift.up.inj h
  · intro j k u v
    have hjk : j = k := Subtype.ext (j.2.trans k.2.symm)
    constructor
    · intro h; exact Or.inl ⟨hjk, ULift.up.inj h⟩
    · rintro (⟨-, rfl⟩ | ⟨hkj, -⟩)
      · rfl
      · exact (hbot k j hkj).elim
  · intro j u u' hu
    have : u' = u := Subtype.ext hu
    subst this
    have hj : j = ⟨z₀, Set.mem_singleton z₀⟩ := Subtype.ext j.2
    subst hj
    simpa using hpos
  · intro j w r hr hw
    obtain ⟨u0⟩ := w
    have hj : (j : Z) = z₀ := j.2
    rw [hj] at hw
    obtain ⟨-, -, -, -, h5, -, -, -, -, h10⟩ := hpair ⟨z₀, Set.mem_singleton z₀⟩
    have e5 := h5 u0
    have e10 := h10 (α ⟨z₀, Set.mem_singleton z₀⟩ u0)
    rw [Subtype.dist_eq] at e5
    have e0 : dist (u0 : EuclideanSpace ℝ (Fin n)) 0 ≤
        dist (u0 : EuclideanSpace ℝ (Fin n))
          (β ⟨z₀, Set.mem_singleton z₀⟩ (α ⟨z₀, Set.mem_singleton z₀⟩ u0) :
            EuclideanSpace ℝ (Fin n)) +
        dist (β ⟨z₀, Set.mem_singleton z₀⟩ (α ⟨z₀, Set.mem_singleton z₀⟩ u0) :
            EuclideanSpace ℝ (Fin n)) 0 := dist_triangle _ _ _
    rw [dist_zero_right, dist_zero_right, dist_comm] at e0
    refine ⟨u0, ?_, ?_⟩
    · rfl
    · have hw' : dist (α ⟨z₀, Set.mem_singleton z₀⟩ u0 : Z) z₀ < r * H := hw
      show ‖(u0 : EuclideanSpace ℝ (Fin n))‖ < (r + C₂ * εo) * H
      linarith
  · intro j k u₁ u₂ v₁ v₂ h1 h2
    have e1 : u₁ = v₁ := ULift.up.inj h1
    have e2 : u₂ = v₂ := ULift.up.inj h2
    subst e1 e2
    have : 0 ≤ κ * εo := mul_nonneg hκ hεo
    nlinarith [norm_nonneg ((u₁ : EuclideanSpace ℝ (Fin n)) - (u₂ : EuclideanSpace ℝ (Fin n)))]
  · intro w₁ w₂ hg
    obtain ⟨a⟩ := w₁
    obtain ⟨b⟩ := w₂
    show dist a b = _
    rw [a6_gauge_single, ENNReal.toReal_ofReal (norm_nonneg _), hrho]
  · intro w₁ w₂
    obtain ⟨a⟩ := w₁
    obtain ⟨b⟩ := w₂
    obtain ⟨-, -, h3, -⟩ := hpair ⟨z₀, Set.mem_singleton z₀⟩
    have := h3 a b
    rw [Subtype.dist_eq] at this
    show |dist a b - dist (α ⟨z₀, Set.mem_singleton z₀⟩ a : Z) (α ⟨z₀, Set.mem_singleton z₀⟩ b : Z)| ≤ _
    rw [abs_sub_comm]
    have h3' : |dist (α ⟨z₀, Set.mem_singleton z₀⟩ a : Z) (α ⟨z₀, Set.mem_singleton z₀⟩ b : Z) -
        dist a b| ≤ 12 * ε * (8 * hd) := by
      have := h3 a b
      simpa [Subtype.dist_eq] using this
    exact h3'.trans h12
  · intro w₁ w₂ _ _
    obtain ⟨a⟩ := w₁
    obtain ⟨b⟩ := w₂
    show _ = ENNReal.ofReal (dist a b)
    rw [a6_gauge_single, hrho]

/-- **The interscale step at step 0.**  Constants `N, κ, C₂` given; `ε₄` explicit:
`ε₄ = min (ε₄^{A4} / 7) (1 / (12 C₄^{A4}))`.  Level-0 chart pair at radius `8 hd = 15/16`
(`hd = 15/128`, flatness at `r = 15/16 < 1`), then the interscale step with `Wo = A6W0`, `To = {z₀}`,
`εo = 7 ε`, `εn = εp = ε`, `H = 3/4000`, `hd = 15/128`, `Ra = 8 hd`, `Rl = 1200`, `Dc = s = 33/40`,
via `a6_level_zero_atlas`; premises: `8hd ≤ Ra` (equal), `Dc + 21H ≤ Ra` (0.841 ≤ 0.9375),
`Dc + 5H ≤ 8hd`, `Dc + 2H ≤ Rl H` (0.8265 ≤ 0.9), `ε Ra ≤ 200 εo H` (0.9375 ε ≤ 1.05 ε),
`εo, εn ≤ ε₄`, adjacency premise vacuous (`⊥`).  Conversion: `C₄ (7ε+ε) H ≤ 1/2000` and
`C₄(7ε+ε) ≤ 1` (so `(1+x)⁻¹ ≥ 1/2`, `1+x ≤ 2`), regions via `4/5 ≤ s - H`. -/
theorem a6_step_zero (n N : ℕ) (κ C₂ : ℝ) (hκ : 0 ≤ κ) (hC₂ : 5600 ≤ C₂) :
    ∃ ε₄ : ℝ, 0 < ε₄ ∧
    ∀ (hd : ℝ) (hR : 0 < 8 * hd), hd = 15 / 128 →
    ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ), 0 < ε → ε ≤ ε₄ → A6Flat n z₀ ε →
      ∃ (β0 : Metric.ball z₀ (8 * hd) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd))
        (α0 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → Metric.ball z₀ (8 * hd)),
        IsGHChartPair n z₀ ε (8 * hd) hR β0 α0 ∧
        ∀ (h' : ℝ) (hh' : 0 < h'), h' = 3 / 8000 →
          ∀ (Ln : A6Level.{u} n z₀ N κ C₂ ε (33 / 40) h' hh'),
            ∃ h0 : A6W0.{u} n hd → Ln.W,
              (∀ w : A6W0.{u} n hd, dist (α0 w.down : Z) z₀ ≤ 4 / 5 →
                dist (Ln.f (h0 w)) (α0 w.down : Z) ≤ 1 / 2000) ∧
              (∀ w w' : A6W0.{u} n hd, dist (α0 w.down : Z) z₀ ≤ 4 / 5 →
                dist (α0 w'.down : Z) z₀ ≤ 4 / 5 →
                (1 / 2) * dist w.down w'.down ≤ Ln.ρ (h0 w) (h0 w') ∧
                  Ln.ρ (h0 w) (h0 w') ≤ 2 * dist w.down w'.down) ∧
              (∀ w', dist (Ln.f w') z₀ ≤ 4 / 5 →
                ∃ w : A6W0.{u} n hd, h0 w = w' ∧ dist (α0 w.down : Z) (Ln.f w') ≤ 1 / 2000) := by
  obtain ⟨C₄, ε₄, hC₄, hε₄, hA4⟩ := exists_local_interscale_step.{u} n N κ C₂ hκ (by linarith)
  refine ⟨min (ε₄ / 7) (1 / (12 * C₄)), lt_min (by positivity) (by positivity), ?_⟩
  intro hd hR hhd Z _ z₀ ε hε hεle hflat
  subst hhd
  have hε7 : ε ≤ ε₄ / 7 := hεle.trans (min_le_left _ _)
  have hε12 : ε ≤ 1 / (12 * C₄) := hεle.trans (min_le_right _ _)
  have hCε : ε * (12 * C₄) ≤ 1 := (le_div_iff₀ (by positivity)).1 hε12
  have hx0 : 0 ≤ C₄ * (7 * ε + ε) := by positivity
  have hx1 : C₄ * (7 * ε + ε) ≤ 2 / 3 := by linarith
  have hxH : C₄ * (7 * ε + ε) * (3 / 4000) ≤ 1 / 2000 := by linarith
  have hflat0 := hflat z₀ (Metric.mem_ball_self one_pos) (8 * (15 / 128)) hR (by norm_num)
  have hεRa : ε * (8 * (15 / 128 : ℝ)) ≤ 200 * (7 * ε) * (3 / 4000) := by linarith
  obtain ⟨β, α, hold⟩ := a6_level_zero_atlas.{u} n κ C₂ hκ hC₂ z₀ ε (7 * ε) (33 / 40)
    (3 / 4000) (15 / 128) 1200 hR hε (by positivity) (by norm_num) hεRa hflat0
  refine ⟨β ⟨z₀, Set.mem_singleton z₀⟩, α ⟨z₀, Set.mem_singleton z₀⟩,
    hold.1 ⟨z₀, Set.mem_singleton z₀⟩, ?_⟩
  intro h' hh' hh'eq Ln
  have e : h' = 3 / 4000 / 2 := by rw [hh'eq]; norm_num
  subst e
  obtain ⟨h, hpos, hmul, -, hsurj⟩ := hA4 Z z₀ (7 * ε) ε ε (33 / 40) (3 / 4000) (15 / 128)
    (8 * (15 / 128)) 1200 (33 / 40) (by positivity) hε (by linarith) (by linarith)
    (by norm_num) (by norm_num) hR le_rfl (by norm_num) (by norm_num) (by norm_num) hεRa
    {z₀} ⊥ β α (a6TrivialA n _) (a6TrivialF n _) (A6W0.{u} n (15 / 128))
    (fun _ u => ULift.up u) (fun w => (α ⟨z₀, Set.mem_singleton z₀⟩ w.down : Z))
    (fun w w' => dist w.down w'.down)
    (fun hex => by
      obtain ⟨a, b, hab⟩ := hex
      exact ((SimpleGraph.bot_adj _ _).1 hab).elim)
    hold Ln.T Ln.G Ln.c Ln.β Ln.α Ln.A Ln.F Ln.W Ln.p Ln.f Ln.ρ Ln.data Ln.glued
    (fun j => ⟨⟨z₀, Set.mem_singleton z₀⟩, mem_closedBall.1 (Ln.data.1 j.2)⟩)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro w hw
    exact (hpos w (mem_closedBall.2 (hw.trans (by norm_num)))).trans hxH
  · intro w w' h1 h2
    obtain ⟨hl, hu⟩ := hmul w w' (mem_closedBall.2 (h1.trans (by norm_num)))
      (mem_closedBall.2 (h2.trans (by norm_num)))
    have hd0 : 0 ≤ dist w.down w'.down := dist_nonneg
    have hinv : (1 / 2 : ℝ) ≤ (1 + C₄ * (7 * ε + ε))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hinv hd0) hl,
      hu.trans (mul_le_mul_of_nonneg_right (by linarith) hd0)⟩
  · intro w' hw'
    obtain ⟨w, hw, hd⟩ := hsurj w' (mem_closedBall.2 (hw'.trans (by norm_num)))
    exact ⟨w, hw, hd.trans hxH⟩

/-! ## The interscale step at steps `i ≥ 1` (from the interscale step and the bridge lemma) -/

theorem a6_step_succ (n N : ℕ) (κ C₂ : ℝ) (hκ : 0 ≤ κ) (hC₂ : 0 < C₂) :
    ∃ C₄ ε₄ : ℝ, 0 < C₄ ∧ 0 < ε₄ ∧
    ∀ (C : ℝ), C₄ ≤ C → ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ), 0 < ε → ε ≤ ε₄ →
      ∀ (s H H' : ℝ) (hH : 0 < H) (hH' : 0 < H'), 0 ≤ s → H' = H / 2 → 4 / 5 ≤ s - H →
        200 * H < 1 →
        ∀ (Lo : A6Level.{u} n z₀ N κ C₂ ε s H hH) (Ln : A6Level.{u} n z₀ N κ C₂ ε s H' hH'),
          ∃ h : Lo.W → Ln.W,
            (∀ w, dist (Lo.f w) z₀ ≤ 4 / 5 →
              dist (Ln.f (h w)) (Lo.f w) ≤ 2 * C * ε * H) ∧
            (∀ w₁ w₂, dist (Lo.f w₁) z₀ ≤ 4 / 5 → dist (Lo.f w₂) z₀ ≤ 4 / 5 →
              (1 + 2 * C * ε)⁻¹ * Lo.ρ w₁ w₂ ≤ Ln.ρ (h w₁) (h w₂) ∧
                Ln.ρ (h w₁) (h w₂) ≤ (1 + 2 * C * ε) * Lo.ρ w₁ w₂) ∧
            (∀ w', dist (Ln.f w') z₀ ≤ 4 / 5 →
              ∃ w, h w = w' ∧ dist (Lo.f w) (Ln.f w') ≤ 2 * C * ε * H) := by
  obtain ⟨C₄, ε₄, hC₄, hε₄, hA4⟩ := exists_local_interscale_step.{u} n N κ C₂ hκ hC₂
  refine ⟨C₄, ε₄, hC₄, hε₄, ?_⟩
  intro C hC Z _ z₀ ε hε hεle s H H' hH hH' hs hH'eq hsH hwin Lo Ln
  subst hH'eq
  have hold := isOldLevelAtlas_of_isGluedLevel n z₀ κ C₂ C₂ ε s H hH hε.le le_rfl
    Lo.T Lo.G Lo.c Lo.β Lo.α Lo.A Lo.F Lo.p Lo.f Lo.ρ Lo.data Lo.glued
  obtain ⟨h, hpos, hmul, -, hsurj⟩ := hA4 Z z₀ ε ε ε s H H (200 * H) 6 H hε.le hε hεle hεle hs
    hH (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
    (le_of_eq (by ring))
    Lo.T Lo.G Lo.β Lo.α Lo.A Lo.F Lo.W Lo.p Lo.f Lo.ρ (fun _ => by linarith) hold
    Ln.T Ln.G Ln.c Ln.β Ln.α Ln.A Ln.F Ln.W Ln.p Ln.f Ln.ρ Ln.data Ln.glued
    (fun j => by
      obtain ⟨y, hy, hd⟩ := Lo.data.2.2.1 (j : Z) (Ln.data.1 j.2)
      exact ⟨⟨y, hy⟩, hd.le⟩)
  have hCε : C₄ * (ε + ε) * H ≤ 2 * C * ε * H := by
    calc C₄ * (ε + ε) * H ≤ C * (ε + ε) * H := by gcongr
      _ = 2 * C * ε * H := by ring
  have hin : ∀ w, dist (Lo.f w) z₀ ≤ 4 / 5 → Lo.f w ∈ Metric.closedBall z₀ (s - H) := by
    intro w hw; rw [mem_closedBall]; linarith
  refine ⟨h, ?_, ?_, ?_⟩
  · intro w hw
    have := hpos w (by rw [mem_closedBall]; linarith)
    exact this.trans hCε
  · intro w₁ w₂ h1 h2
    obtain ⟨hl, hu⟩ := hmul w₁ w₂ (hin w₁ h1) (hin w₂ h2)
    have hρ := Lo.rho_nonneg w₁ w₂
    have hx : C₄ * (ε + ε) ≤ 2 * C * ε := by
      linarith [mul_le_mul_of_nonneg_right hC hε.le]
    refine ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      (by linarith)) hρ) hl, hu.trans (mul_le_mul_of_nonneg_right (by linarith) hρ)⟩
  · intro w' hw'
    obtain ⟨w, hw, hd⟩ := hsurj w' (by rw [mem_closedBall]; linarith)
    exact ⟨w, hw, hd.trans hCε⟩

/-! ## The whole construction as an `A6Steps` -/

theorem exists_a6_steps (n : ℕ) :
    ∃ (C ε₁ : ℝ), 0 < C ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 10000 ∧ C * ε₁ ≤ 1 / 200 ∧
      ∀ (Z : Type u) [MetricSpace Z] (z₀ : Z) (ε : ℝ), 0 < ε → ε ≤ ε₁ → A6Flat n z₀ ε →
        ∀ (hd : ℝ) (hR : 0 < 8 * hd), hd = 15 / 128 →
          ∃ (β0 : Metric.ball z₀ (8 * hd) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd))
            (α0 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) →
              Metric.ball z₀ (8 * hd)),
            IsGHChartPair n z₀ ε (8 * hd) hR β0 α0 ∧ Nonempty (A6Steps.{u} n z₀ hd ε C α0) := by
  obtain ⟨N, κ, C₂, ε₂, hN, hκ, hC₂, hε₂, hlev⟩ := a6_level_family.{u} n
  obtain ⟨C₄, ε₄, hC₄, hε₄, hsucc⟩ := a6_step_succ.{u} n N κ C₂ hκ (by linarith)
  obtain ⟨ε₀, hε₀, hzero⟩ := a6_step_zero.{u} n N κ C₂ hκ hC₂
  have hCpos : 0 < C₄ + C₂ := by linarith
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min (min ε₂ ε₄)
      (min ε₀ (min (1 / 10000) (1 / (200 * (C₄ + C₂))))) := ⟨_, rfl⟩
  have h1 : ε₁ ≤ ε₂ := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ε₁ ≤ ε₄ := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ε₁ ≤ ε₀ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h4 : ε₁ ≤ 1 / 10000 := by
    rw [hε₁def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h5 : ε₁ ≤ 1 / (200 * (C₄ + C₂)) := by
    rw [hε₁def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεpos : 0 < ε₁ := by
    rw [hε₁def]
    exact lt_min (lt_min hε₂ hε₄) (lt_min hε₀ (lt_min (by norm_num)
      (div_pos one_pos (by linarith))))
  have hCε₁ : (C₄ + C₂) * ε₁ ≤ 1 / 200 := by
    calc (C₄ + C₂) * ε₁ ≤ (C₄ + C₂) * (1 / (200 * (C₄ + C₂))) :=
          mul_le_mul_of_nonneg_left h5 hCpos.le
      _ = 1 / 200 := by field_simp
  refine ⟨C₄ + C₂, ε₁, hCpos, hεpos, h4, hCε₁, ?_⟩
  intro Z _ z₀ ε hε hεle hflat hd hR hhd
  have hεl : ε ≤ ε₂ := hεle.trans h1
  have hε4 : ε ≤ ε₄ := hεle.trans h2
  have hε0 : ε ≤ ε₀ := hεle.trans h3
  have hε1 : ε ≤ 1 / 10000 := hεle.trans h4
  have hCε : (C₄ + C₂) * ε ≤ 1 / 200 :=
    (mul_le_mul_of_nonneg_left hεle hCpos.le).trans hCε₁
  have hCC₂ : C₂ ≤ C₄ + C₂ := by linarith
  obtain ⟨β0, α0, hpair, hstep0⟩ := hzero hd hR hhd Z z₀ ε hε hε0 hflat
  refine ⟨β0, α0, hpair, ?_⟩
  have hL : ∀ i, Nonempty (A6Level.{u} n z₀ N κ C₂ ε (33 / 40) (a6Scale i) (a6Scale_pos i)) :=
    fun i => hlev Z z₀ ε hε hεl hflat (33 / 40) (a6Scale i) (a6Scale_pos i)
      (by norm_num) (by norm_num) (a6Scale_window i)
  let L : ∀ i, A6Level.{u} n z₀ N κ C₂ ε (33 / 40) (a6Scale i) (a6Scale_pos i) :=
    fun i => Classical.choice (hL i)
  have hS := fun i => hsucc (C₄ + C₂) (by linarith) Z z₀ ε hε hε4 (33 / 40) (a6Scale i)
    (a6Scale (i + 1)) (a6Scale_pos i) (a6Scale_pos (i + 1)) (by norm_num) (a6Scale_succ i)
    (a6Scale_margin i) (a6Scale_window i) (L i) (L (i + 1))
  choose hs hspos hsmul hssurj using hS
  obtain ⟨h0, h0pos, h0mul, h0surj⟩ :=
    hstep0 (a6Scale 0) (a6Scale_pos 0) a6Scale_zero (L 0)
  exact ⟨{
    W := fun i => (L i).W
    f := fun i => (L i).f
    ρ := fun i => (L i).ρ
    E := fun i => (1 + (C₂ + 3200) * ε) * a6Scale i
    h0 := h0
    hs := hs
    ρ_nonneg := fun i => (L i).rho_nonneg
    err := fun i w w' => ((L i).err w w').trans
      (a6_err_arith i hCC₂ (by linarith) hε.le)
    E_tendsto := by
      have := a6Scale_tendsto.const_mul (1 + (C₂ + 3200) * ε)
      simpa using this
    E_le := fun i => a6_E_le i hCC₂ hC₂ hε hε1 hCε
    dense := fun i z hz => by
      obtain ⟨w, hw⟩ := (L i).dense z (by
        rw [mem_closedBall]; rw [mem_ball] at hz; linarith)
      exact ⟨w, hw⟩
    pos0 := h0pos
    mul0 := h0mul
    surj0 := h0surj
    posS := fun i w hw => (hspos i w hw).trans (a6_move_arith i hCpos.le hε.le)
    mulS := fun i w₁ w₂ h1 h2 => hsmul i w₁ w₂ h1 h2
    surjS := fun i w' hw' => by
      obtain ⟨w, hw, hd'⟩ := hssurj i w' hw'
      exact ⟨w, hw, hd'.trans (a6_move_arith i hCpos.le hε.le)⟩ }⟩

/-! ## Abstract steps ⇒ package -/

section A6Pkg

variable {n : ℕ} {Z : Type u} [MetricSpace Z] {z₀ : Z} {hd ε C : ℝ}
  {α0 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → Metric.ball z₀ (8 * hd)}

private noncomputable def a6ι (hU : (57 / 80 : ℝ) ≤ 8 * hd)
    (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (57 / 80)) : A6W0.{u} n hd :=
  ULift.up ⟨x.1, Metric.ball_subset_ball hU x.2⟩

private noncomputable def a6G (D : A6Steps.{u} n z₀ hd ε C α0) : ∀ i, A6W0.{u} n hd → D.W i
  | 0 => D.h0
  | i + 1 => fun w => D.hs i (a6G D i w)

private noncomputable def a6f (D : A6Steps.{u} n z₀ hd ε C α0) (hU : (57 / 80 : ℝ) ≤ 8 * hd) :
    ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (57 / 80) → Z
  | 0, x => (α0 (a6ι.{u} hU x).down : Z)
  | j + 1, x => D.f j (a6G D j (a6ι.{u} hU x))

private noncomputable def a6ρ (D : A6Steps.{u} n z₀ hd ε C α0) (hU : (57 / 80 : ℝ) ≤ 8 * hd) :
    ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (57 / 80) →
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (57 / 80) → ℝ
  | 0, x, y => dist x y
  | j + 1, x, y => D.ρ j (a6G D j (a6ι.{u} hU x)) (a6G D j (a6ι.{u} hU y))

private noncomputable def a6e (D : A6Steps.{u} n z₀ hd ε C α0) : ℕ → ℝ
  | 0 => 1 / 200
  | j + 1 => max (D.E j) (4 * (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ (j + 1))

private lemma a6_drift (D : A6Steps.{u} n z₀ hd ε C α0) (hc0 : 0 ≤ C * ε * (1 / 20))
    (hc1 : 2 * (C * ε * (1 / 20)) ≤ 1 / 2000) (w : A6W0.{u} n hd)
    (hw : dist (α0 w.down : Z) z₀ ≤ 4 / 5 - 1 / 1000) :
    ∀ j, dist (D.f j (a6G D j w)) (α0 w.down : Z) ≤
      1 / 2000 + 2 * (C * ε * (1 / 20)) * (1 - (1 / 2 : ℝ) ^ j) := by
  intro j
  induction j with
  | zero =>
    have := D.pos0 w (by linarith)
    simpa [a6G] using this
  | succ j ih =>
    have hp0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    have hps : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j / 2 := by rw [pow_succ]; ring
    have hb : 2 * (C * ε * (1 / 20)) * (1 - (1 / 2 : ℝ) ^ j) ≤ 1 / 2000 := by
      linarith [mul_nonneg hc0 hp0]
    have hpos : dist (D.f j (a6G D j w)) z₀ ≤ 4 / 5 := by
      have h1 := dist_triangle (D.f j (a6G D j w)) (α0 w.down : Z) z₀
      linarith
    have h3 := D.posS j (a6G D j w) hpos
    have e : a6G D (j + 1) w = D.hs j (a6G D j w) := rfl
    rw [e]
    have h4 := dist_triangle (D.f (j + 1) (D.hs j (a6G D j w))) (D.f j (a6G D j w))
      (α0 w.down : Z)
    rw [hps] at h3 ⊢
    linarith [mul_nonneg hc0 hp0]

private lemma a6_lift (D : A6Steps.{u} n z₀ hd ε C α0) (hc0 : 0 ≤ C * ε * (1 / 20))
    (hc1 : 2 * (C * ε * (1 / 20)) ≤ 1 / 2000) :
    ∀ j (w' : D.W j),
      dist (D.f j w') z₀ ≤ 3 / 4 + 2 * (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ j →
      ∃ w : A6W0.{u} n hd, a6G D j w = w' ∧
        dist (α0 w.down : Z) (D.f j w') ≤
          1 / 2000 + 2 * (C * ε * (1 / 20)) * (1 - (1 / 2 : ℝ) ^ j) := by
  intro j
  induction j with
  | zero =>
    intro w' hw'
    rw [pow_zero] at hw'
    obtain ⟨w, hw, hdd⟩ := D.surj0 w' (by linarith)
    refine ⟨w, hw, ?_⟩
    simpa using hdd
  | succ j ih =>
    intro w'' hw''
    have hp0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    have hp1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hps : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j / 2 := by rw [pow_succ]; ring
    have hw4 : dist (D.f (j + 1) w'') z₀ ≤ 4 / 5 := by
      rw [hps] at hw''
      linarith [mul_nonneg hc0 (sub_nonneg.2 hp1)]
    obtain ⟨w, hw, hdd⟩ := D.surjS j w'' hw4
    rw [hps] at hw'' hdd
    have hwpos : dist (D.f j w) z₀ ≤ 3 / 4 + 2 * (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ j := by
      have := dist_triangle (D.f j w) (D.f (j + 1) w'') z₀
      linarith
    obtain ⟨w₀, hw₀, hd₀⟩ := ih w hwpos
    refine ⟨w₀, ?_, ?_⟩
    · show D.hs j (a6G D j w₀) = w''
      rw [hw₀]; exact hw
    · have := dist_triangle (α0 w₀.down : Z) (D.f j w) (D.f (j + 1) w'')
      rw [hps]
      linarith

end A6Pkg

/-- **Abstract assembly** (pure Lean, no GH input beyond the level-0 chart pair).
Define `ι : B_r(0) → A6W0` (`r = 57/80 < 8 hd = 15/16`), `H₀ = h0 ∘ ι`, `H_{i+1} = hs i ∘ H_i`
(`Nat.rec`), and the package `f 0 = α0 ∘ ι`, `f (i+1) x = D.f i (H_i x)`, `ρ 0 = dist`,
`ρ (i+1) x y = D.ρ i (H_i x) (H_i y)`, `e 0 = 1/200`, `e (i+1) = max (D.E i) (4Cεb 2^-(i+1))`.
Sub-steps:
(1) forward drift: `dist (f i (H_i x)) (f 0 x) ≤ 1/2000 + 2Cεb (1 - 2^-i) ≤ 1/1000` and position
`≤ 4/5`, by induction on `i` using `pos0`, `posS`, the chart-pair clauses (3), (8), and
`|x| < 57/80` (this gives `hmoveAll`, `hzero`, `hmove`);
(2) `hρ, hρ₀` (`rfl`), `hinitial` (`mul0` with `ρ 0 = dist`), `hmul` (`mulS`), `herr` (`err`);
(3) descent by induction on `i` using `surj0`, `surjS` (preimages stay in `closedBall z₀ 4/5`,
total drift `≤ 1/1000`), landing in `B_r(0)` via `‖w‖ ≤ dist (α0 w, z₀) + 28 ε (15/16)` (this
gives `hdense`);
(4) numerics: `a = 12 ε (8hd)`, `c₀ = 16 ε (8hd)`, `d = 1/1000`, `η = 1/100`, `ρ₀ = 7/10 < 57/80`,
`1/2 + a + c₀ + d + η ≤ 0.5137 ≤ 7/10`, `he_zero` (`1/1000 ≤ e 0`, from `C ε ≤ 1/200`),
`he_pos`, `Tendsto e` (`Filter.Tendsto.max`), level-0 density with `β0` (clauses 6 and 10). -/
theorem a6_package_of_steps (n : ℕ) {Z : Type u} [MetricSpace Z] (z₀ : Z) (hd ε C : ℝ)
    (hR : 0 < 8 * hd) (hhd : hd = 15 / 128) (hε : 0 < ε) (hC : 0 < C) (hε' : ε ≤ 1 / 10000)
    (hCε : C * ε ≤ 1 / 200)
    (β0 : Metric.ball z₀ (8 * hd) → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd))
    (α0 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * hd) → Metric.ball z₀ (8 * hd))
    (hpair : IsGHChartPair n z₀ ε (8 * hd) hR β0 α0) (D : A6Steps.{u} n z₀ hd ε C α0) :
    ∃ (hr : (0 : ℝ) < 57 / 80)
      (f : ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (57 / 80) → Z)
      (ρ : ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (57 / 80) →
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (57 / 80) → ℝ) (e : ℕ → ℝ),
      IsA6Package n z₀ (57 / 80) C (1 / 2) 2 ε (1 / 20) (12 * ε * (8 * hd))
        (16 * ε * (8 * hd)) (1 / 1000) (1 / 100) (7 / 10) hr f ρ e := by
  subst hhd
  have hU : (57 / 80 : ℝ) ≤ 8 * (15 / 128) := by norm_num
  have hc0 : 0 ≤ C * ε * (1 / 20) := by positivity
  have hc1 : 2 * (C * ε * (1 / 20)) ≤ 1 / 2000 := by linarith
  obtain ⟨-, -, p3, p4, p5, -, -, p8, p9, p10⟩ := hpair
  have hnorm : ∀ y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (8 * (15 / 128)),
      ‖(y : EuclideanSpace ℝ (Fin n))‖ ≤ dist (α0 y : Z) z₀ + 16 * ε * (8 * (15 / 128)) := by
    intro y
    have h1 := p5 y
    have h2 := p10 (α0 y)
    rw [Subtype.dist_eq] at h1
    have h4 : dist (y : EuclideanSpace ℝ (Fin n)) (β0 (α0 y) : EuclideanSpace ℝ (Fin n)) ≤
        4 * ε * (8 * (15 / 128)) := by rw [dist_comm]; exact h1
    have h3 := dist_triangle (y : EuclideanSpace ℝ (Fin n))
      (β0 (α0 y) : EuclideanSpace ℝ (Fin n)) 0
    simp only [dist_zero_right] at h3
    linarith
  have hxU : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (57 / 80),
      dist (α0 (a6ι.{u} hU x).down : Z) z₀ ≤ 4 / 5 - 1 / 1000 := by
    intro x
    have h := p9 (a6ι.{u} hU x).down
    have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 57 / 80 := mem_ball_zero_iff.1 x.2
    have e : ‖((a6ι.{u} hU x).down : EuclideanSpace ℝ (Fin n))‖ =
        ‖(x : EuclideanSpace ℝ (Fin n))‖ := rfl
    rw [e] at h
    linarith
  have hdr : ∀ (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (57 / 80)) (j : ℕ),
      dist (D.f j (a6G D j (a6ι.{u} hU x))) (α0 (a6ι.{u} hU x).down : Z) ≤ 1 / 1000 := by
    intro x j
    have h := a6_drift D hc0 hc1 (a6ι.{u} hU x) (hxU x) j
    have hp0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    linarith [mul_nonneg hc0 hp0]
  have hpos : ∀ (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (57 / 80)) (j : ℕ),
      dist (D.f j (a6G D j (a6ι.{u} hU x))) z₀ ≤ 4 / 5 := by
    intro x j
    have h1 := hdr x j
    have h2 := hxU x
    have h3 := dist_triangle (D.f j (a6G D j (a6ι.{u} hU x))) (α0 (a6ι.{u} hU x).down : Z) z₀
    linarith
  refine ⟨by norm_num, a6f D hU, a6ρ D hU, a6e D, ?_⟩
  refine ⟨by norm_num, hC, by norm_num, by norm_num, hε, by norm_num, by norm_num,
    by linarith, ?_, fun x y => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by norm_num, by linarith⟩
  · intro i x y
    cases i with
    | zero => show 0 ≤ dist x y; exact dist_nonneg
    | succ j => exact D.ρ_nonneg j _ _
  · intro x y
    exact D.mul0 (a6ι.{u} hU x) (a6ι.{u} hU y) (by linarith [hxU x]) (by linarith [hxU y])
  · intro i hi x y
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact D.mulS j _ _ (hpos x j) (hpos y j)
  · intro i hi x y
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact D.err j _ _
  · intro x
    have := D.pos0 (a6ι.{u} hU x) (by linarith [hxU x])
    show dist (D.f 0 (D.h0 (a6ι.{u} hU x))) (α0 (a6ι.{u} hU x).down : Z) ≤ 1 / 20 / 100
    linarith
  · intro i hi x
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact D.posS j _ (hpos x j)
  · have h2 : Tendsto (fun j : ℕ => 4 * (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
      have := ((tendsto_add_atTop_iff_nat (f := fun k : ℕ => (1 / 2 : ℝ) ^ k) 1).2
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num))).const_mul (4 * (C * ε * (1 / 20)))
      rw [mul_zero] at this
      exact this
    have hT := D.E_tendsto.max h2
    rw [max_self] at hT
    exact (tendsto_add_atTop_iff_nat 1).1 hT
  · intro i
    cases i with
    | zero => show (1 / 200 : ℝ) ≤ 1 / 100; norm_num
    | succ j =>
      have hp1 : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      show max (D.E j) (4 * (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ (j + 1)) ≤ 1 / 100
      refine max_le (by linarith [D.E_le j]) ?_
      linarith [mul_nonneg hc0 (sub_nonneg.2 hp1)]
  · show 2 * (C * ε * (1 / 20)) + 1 / 20 / 100 ≤ (1 / 200 : ℝ)
    linarith
  · intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact le_max_right _ _
  · intro i z hz
    have hz' := mem_ball.1 hz
    cases i with
    | zero =>
      have hzR : z ∈ Metric.ball z₀ (8 * (15 / 128)) := by
        rw [mem_ball]; linarith
      obtain ⟨y, hy⟩ := p4 ⟨z, hzR⟩
      have hy' : dist (α0 y : Z) z ≤ 8 * ε * (8 * (15 / 128)) := hy
      have hn := hnorm y
      have h5 := dist_triangle (α0 y : Z) z z₀
      have hlt : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 57 / 80 := by linarith
      refine ⟨⟨(y : EuclideanSpace ℝ (Fin n)), mem_ball_zero_iff.2 hlt⟩, ?_⟩
      show dist (α0 y : Z) z ≤ 1 / 200
      linarith
    | succ j =>
      obtain ⟨w, hw⟩ := D.dense j z hz
      have hE := D.E_le j
      have hp0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
      have hwpos : dist (D.f j w) z₀ ≤ 3 / 4 + 2 * (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ j := by
        have := dist_triangle (D.f j w) z z₀
        linarith [mul_nonneg hc0 hp0]
      obtain ⟨w₀, hw₀, hd₀⟩ := a6_lift D hc0 hc1 j w hwpos
      have hb : 2 * (C * ε * (1 / 20)) * (1 - (1 / 2 : ℝ) ^ j) ≤ 1 / 2000 := by
        linarith [mul_nonneg hc0 hp0]
      have hn := hnorm w₀.down
      have h5 := dist_triangle (α0 w₀.down : Z) (D.f j w) z₀
      have h6 := dist_triangle (D.f j w) z z₀
      have hlt : ‖(w₀.down : EuclideanSpace ℝ (Fin n))‖ < 57 / 80 := by linarith
      refine ⟨⟨(w₀.down : EuclideanSpace ℝ (Fin n)), mem_ball_zero_iff.2 hlt⟩, ?_⟩
      have hι : a6ι.{u} hU ⟨(w₀.down : EuclideanSpace ℝ (Fin n)), mem_ball_zero_iff.2 hlt⟩ = w₀ :=
        rfl
      show dist (D.f j (a6G D j (a6ι.{u} hU ⟨(w₀.down : EuclideanSpace ℝ (Fin n)),
        mem_ball_zero_iff.2 hlt⟩))) z ≤ max (D.E j) (4 * (C * ε * (1 / 20)) * (1 / 2 : ℝ) ^ (j + 1))
      rw [hι, hw₀]
      exact hw.trans (le_max_left _ _)
  · exact p8
  · intro x
    have h : |dist (α0 (a6ι.{u} hU x).down : Z)
        (α0 (a6ι.{u} hU ⟨0, Metric.mem_ball_self (by norm_num)⟩).down : Z) -
        dist (x : EuclideanSpace ℝ (Fin n)) 0| ≤ 12 * ε * (8 * (15 / 128)) :=
      p3 (a6ι.{u} hU x).down (a6ι.{u} hU ⟨0, Metric.mem_ball_self (by norm_num)⟩).down
    have h' := (abs_le.1 h).1
    show dist (x : EuclideanSpace ℝ (Fin n)) 0 ≤ dist (α0 (a6ι.{u} hU x).down : Z)
      (α0 (a6ι.{u} hU ⟨0, Metric.mem_ball_self (by norm_num)⟩).down : Z) + 12 * ε * (8 * (15 / 128))
    linarith
  · intro i x
    cases i with
    | zero => show dist (α0 (a6ι.{u} hU x).down : Z) (α0 (a6ι.{u} hU x).down : Z) ≤ 1 / 1000
              rw [dist_self]; norm_num
    | succ j =>
      have h := hdr x j
      exact h

/-! ## Top lemma and root provider -/

/-- **A6 construction half.** For `n ≥ 1` the flatness hypothesis produces every hypothesis of
`gigliViolo_conclusion_of_package`, bundled as `IsA6Package`. -/
theorem exists_package_of_flatness (n : ℕ) (_hn : 1 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (Z : Type u) [MetricSpace Z] [CompleteSpace Z] (z₀ : Z),
        (∀ (z : Z), z ∈ Metric.ball z₀ 1 → ∀ (r : ℝ),
          0 < r → r < 1 →
          (ghEDist (Metric.ball z r)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) ≤ ENNReal.ofReal (ε * r)) →
        ∃ (r : ℝ) (hr : 0 < r) (C c₁ c₂ ε' b a c₀ d η ρ₀ : ℝ)
          (f : ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → Z)
          (ρ : ℕ → Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r →
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → ℝ) (e : ℕ → ℝ),
          IsA6Package n z₀ r C c₁ c₂ ε' b a c₀ d η ρ₀ hr f ρ e := by
  obtain ⟨C, ε₁, hC, hε₁, hε₁', hCε, hmain⟩ := exists_a6_steps.{u} n
  refine ⟨ε₁, hε₁, ?_⟩
  intro Z _ _ z₀ hflat
  obtain ⟨β0, α0, hpair, ⟨D⟩⟩ := hmain Z z₀ ε₁ hε₁ le_rfl hflat (15 / 128) (by norm_num) rfl
  obtain ⟨hr, f, ρ, e, hpack⟩ := a6_package_of_steps.{u} n z₀ (15 / 128) ε₁ C (by norm_num) rfl
    hε₁ hC hε₁' hCε β0 α0 hpair D
  exact ⟨57 / 80, hr, C, 1 / 2, 2, ε₁, 1 / 20, _, _, 1 / 1000, 1 / 100, 7 / 10, f, ρ, e, hpack⟩

end ReifenbergCheegerColding
