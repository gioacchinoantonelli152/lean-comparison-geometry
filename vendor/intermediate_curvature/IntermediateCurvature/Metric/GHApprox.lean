module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import IntermediateCurvature.Metric.HopfRinow

/-!
# Pointed Gromov–Hausdorff approximations between closed balls

All balls are **closed**
balls `Metric.closedBall`; all comparisons are **pointed** at the displayed centres.

* `IsPointedApprox f a b T ε` (the *strong* convention, used for
  Definition 2.1 of the paper): `f` maps `B̄_T(a)` into `B̄_T(b)`, `f a = b`, the distortion of `f`
  on `B̄_T(a)` is `≤ ε`, and every point of `B̄_T(b)` is within `ε` of `f(B̄_T(a))`.
* `GHClose f a b T ε` (the *weak*
  convention, used for every "`d_GH(B̄_T(a), B̄_T(b)) ≤ ε`" of the paper): `d(f a, b) ≤ ε`, the
  distortion of `f` on `B̄_T(a)` is `≤ ε`, and every point of `B̄_T(b)` is within `ε` of
  `f(B̄_T(a))` (`f` need not map the ball into the ball).
  Every standard reading of a pointed bound `d_GH ≤ ε` implies `GHClose (3ε)`,
  and, for a target with segments, `GHClose ε` implies a pointed `7ε`-approximation.
* `HasApproxSegments Y`: for `0 ≤ a ≤ d(x,y)` and `η > 0` there is `z` with `d(x,z) ≤ a` and
  `d(z,y) ≤ d(x,y) - a + η`. Holds in length spaces, geodesic spaces, normed spaces, and is stable
  under `ℓ²` products (`HasApproxSegments.withLp`).
* `IsGeodesicSpace Y`: any two points are joined by a unit-speed segment `[0, d(x,y)] → Y`.

Main results:
* `GHClose.recenter` — **restriction and recentering** with the explicit universal constant
  `C₁ = 6` (`recenterConst`), the "`C₁`" of Proposition 4.5: if `f` is `GHClose`
  at radius `T` with error `ε`, `q ∈ B̄_T(a)` and `d(f q, c) ≤ ε`, and `d(b,c) + S + 3ε ≤ T`,
  then `f` is `GHClose` at `(q, c)`, radius `S`, error `6ε`, and `d(q, a) ≤ d(b, c) + 3ε`.
* `GHClose.restrict` — concentric restriction (the case `q = a`, `c = b`).
* `IsPointedApprox.comp` — composition: error `ε₁ + 2ε₂`.
* `ℓ²` products `WithLp 2 (V × Z)` (Mathlib's default `Prod` metric is the sup metric):
  `dist_withLp_two`, projections, `GHClose.fst` (projection onto the first factor when the second
  components stay close to the base point), `IsPointedApprox.prodMap` (`(v,w) ↦ (v, g w)`),
  `abs_sqrt_sq_add_sq_sub_le`, `isPointedApprox_toLp_subsingleton` (`Z ≅ ℝ⁰ × Z`).
* `IsGeodesicSpace.exists_centered_segment`: unit-speed segments centred at a point of a segment;
  `IsLengthSpace.isGeodesicSpace` (Hopf–Rinow for proper length spaces).
-/

@[expose] public section

open Set Metric

noncomputable section

namespace IntermediateCurvature

variable {X Y V Z : Type*}

section Defs

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The distortion of `f` on `S` is at most `ε`. -/
def DistortionLE (f : X → Y) (S : Set X) (ε : ℝ) : Prop :=
  ∀ x ∈ S, ∀ x' ∈ S, |dist (f x) (f x') - dist x x'| ≤ ε

/-- **Pointed `ε`-approximation** `B̄_T(a) → B̄_T(b)` (blueprint Def C.3.1). `f` is a total
function; only its values on `B̄_T(a)` matter. -/
structure IsPointedApprox (f : X → Y) (a : X) (b : Y) (T ε : ℝ) : Prop where
  mapsTo : MapsTo f (closedBall a T) (closedBall b T)
  map_base : f a = b
  distortion : DistortionLE f (closedBall a T) ε
  dense : ∀ y ∈ closedBall b T, ∃ x ∈ closedBall a T, dist (f x) y ≤ ε

/-- **Pointed `ε`-closeness** of `B̄_T(a)` and `B̄_T(b)` witnessed by `f` (the hypotheses of
blueprint Lemma C.4.1 with `θ = 0`; the weak reading of a pointed bound `d_GH ≤ ε`). -/
structure GHClose (f : X → Y) (a : X) (b : Y) (T ε : ℝ) : Prop where
  dist_base : dist (f a) b ≤ ε
  distortion : DistortionLE f (closedBall a T) ε
  dense : ∀ y ∈ closedBall b T, ∃ x ∈ closedBall a T, dist (f x) y ≤ ε

/-- Approximate segments: for `0 ≤ a ≤ d(x,y)` and `η > 0` there is `z` with `d(x,z) ≤ a` and
`d(z,y) ≤ d(x,y) - a + η`. -/
def HasApproxSegments (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ x y : Y, ∀ a : ℝ, 0 ≤ a → a ≤ dist x y → ∀ η : ℝ, 0 < η →
    ∃ z, dist x z ≤ a ∧ dist z y ≤ dist x y - a + η

/-- A **geodesic space**: any two points `x, y` are joined by a unit-speed segment
`γ : [0, d(x,y)] → Y` (`γ 0 = x`, `γ (d(x,y)) = y`, `d(γ s, γ t) = |s - t|`). -/
def IsGeodesicSpace (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ x y : Y, ∃ γ : ℝ → Y, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

/-- The universal restriction-and-recentering constant `C₁` (Proposition 4.5), for the
`GHClose` convention: `C₁ = 6`. -/
def recenterConst : ℝ := 6

end Defs

section Basic

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem DistortionLE.mono {f : X → Y} {S S' : Set X} {ε ε' : ℝ} (h : DistortionLE f S ε)
    (hS : S' ⊆ S) (hε : ε ≤ ε') : DistortionLE f S' ε' :=
  fun x hx x' hx' => (h x (hS hx) x' (hS hx')).trans hε

/-- On a set of distortion `≤ ε`: `d(x,x') ≤ d(fx,fx') + ε`. -/
theorem DistortionLE.dist_le {f : X → Y} {S : Set X} {ε : ℝ} (h : DistortionLE f S ε) {x x' : X}
    (hx : x ∈ S) (hx' : x' ∈ S) : dist x x' ≤ dist (f x) (f x') + ε := by
  have := h x hx x' hx'
  rw [abs_le] at this
  linarith

/-- On a set of distortion `≤ ε`: `d(fx,fx') ≤ d(x,x') + ε`. -/
theorem DistortionLE.dist_map_le {f : X → Y} {S : Set X} {ε : ℝ} (h : DistortionLE f S ε)
    {x x' : X} (hx : x ∈ S) (hx' : x' ∈ S) : dist (f x) (f x') ≤ dist x x' + ε := by
  have := h x hx x' hx'
  rw [abs_le] at this
  linarith

theorem GHClose.nonneg {f : X → Y} {a : X} {b : Y} {T ε : ℝ} (h : GHClose f a b T ε) :
    0 ≤ ε :=
  dist_nonneg.trans h.dist_base

theorem GHClose.mono {f : X → Y} {a : X} {b : Y} {T ε ε' : ℝ} (h : GHClose f a b T ε)
    (hε : ε ≤ ε') : GHClose f a b T ε' where
  dist_base := h.dist_base.trans hε
  distortion := h.distortion.mono subset_rfl hε
  dense y hy := by
    obtain ⟨x, hx, hxy⟩ := h.dense y hy
    exact ⟨x, hx, hxy.trans hε⟩

theorem IsPointedApprox.ghClose {f : X → Y} {a : X} {b : Y} {T ε : ℝ}
    (h : IsPointedApprox f a b T ε) (hT : 0 ≤ T) : GHClose f a b T ε where
  dist_base := by
    obtain ⟨x, -, hx⟩ := h.dense b (mem_closedBall_self hT)
    rw [h.map_base, dist_self]
    exact dist_nonneg.trans hx
  distortion := h.distortion
  dense := h.dense

theorem IsPointedApprox.nonneg {f : X → Y} {a : X} {b : Y} {T ε : ℝ}
    (h : IsPointedApprox f a b T ε) (hT : 0 ≤ T) : 0 ≤ ε :=
  (h.ghClose hT).nonneg

theorem IsPointedApprox.mono {f : X → Y} {a : X} {b : Y} {T ε ε' : ℝ}
    (h : IsPointedApprox f a b T ε) (hε : ε ≤ ε') : IsPointedApprox f a b T ε' where
  mapsTo := h.mapsTo
  map_base := h.map_base
  distortion := h.distortion.mono subset_rfl hε
  dense y hy := by
    obtain ⟨x, hx, hxy⟩ := h.dense y hy
    exact ⟨x, hx, hxy.trans hε⟩

/-- **Composition** (blueprint C.3.4(a)). -/
theorem IsPointedApprox.comp [PseudoMetricSpace Z] {f : X → Y} {g : Y → Z} {a : X} {b : Y} {c : Z}
    {T ε₁ ε₂ : ℝ} (hf : IsPointedApprox f a b T ε₁) (hg : IsPointedApprox g b c T ε₂) :
    IsPointedApprox (g ∘ f) a c T (ε₁ + 2 * ε₂) where
  mapsTo := hg.mapsTo.comp hf.mapsTo
  map_base := by simp [hf.map_base, hg.map_base]
  distortion x hx x' hx' := by
    have h1 := hf.distortion x hx x' hx'
    have h2 := hg.distortion _ (hf.mapsTo hx) _ (hf.mapsTo hx')
    have h0 : 0 ≤ ε₂ := hg.nonneg (le_trans dist_nonneg (mem_closedBall.1 hx))
    simp only [Function.comp]
    calc |dist (g (f x)) (g (f x')) - dist x x'|
        ≤ |dist (g (f x)) (g (f x')) - dist (f x) (f x')| + |dist (f x) (f x') - dist x x'| := by
          have := abs_add_le (dist (g (f x)) (g (f x')) - dist (f x) (f x'))
            (dist (f x) (f x') - dist x x')
          simpa using this
      _ ≤ ε₁ + 2 * ε₂ := by linarith
  dense z hz := by
    obtain ⟨y, hy, hyz⟩ := hg.dense z hz
    obtain ⟨x, hx, hxy⟩ := hf.dense y hy
    refine ⟨x, hx, ?_⟩
    have := hg.distortion.dist_map_le (hf.mapsTo hx) hy
    calc dist (g (f x)) z ≤ dist (g (f x)) (g y) + dist (g y) z := dist_triangle _ _ _
      _ ≤ ε₁ + 2 * ε₂ := by linarith

end Basic

section Segments

variable [PseudoMetricSpace X]

theorem IsGeodesicSpace.hasApproxSegments (h : IsGeodesicSpace X) : HasApproxSegments X := by
  intro x y a ha hay η hη
  obtain ⟨γ, h0, h1, hγ⟩ := h x y
  refine ⟨γ a, ?_, ?_⟩
  · have := hγ 0 ⟨le_rfl, dist_nonneg⟩ a ⟨ha, hay⟩
    rw [h0] at this
    rw [this, zero_sub, abs_neg, abs_of_nonneg ha]
  · have := hγ a ⟨ha, hay⟩ (dist x y) ⟨dist_nonneg, le_rfl⟩
    rw [h1] at this
    rw [this, abs_of_nonpos (by linarith)]
    linarith

/-- A unit-speed segment of half-length `h` centred at the point at distance `a` from `x` on a
segment from `x` to `y` (`h ≤ a`, `a + h ≤ d(x,y)`). -/
theorem IsGeodesicSpace.exists_centered_segment (hX : IsGeodesicSpace X) (x y : X) {a h : ℝ}
    (h0 : 0 ≤ h) (hha : h ≤ a) (hay : a + h ≤ dist x y) :
    ∃ w, dist x w = a ∧ ∃ γ : ℝ → X, γ 0 = w ∧
      ∀ s ∈ Icc (-h) h, ∀ t ∈ Icc (-h) h, dist (γ s) (γ t) = |s - t| := by
  obtain ⟨γ, hγ0, -, hγ⟩ := hX x y
  refine ⟨γ a, ?_, fun τ => γ (a + τ), by simp, fun s hs t ht => ?_⟩
  · have := hγ 0 ⟨le_rfl, dist_nonneg⟩ a ⟨by linarith, by linarith⟩
    rw [hγ0] at this
    rw [this, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  · have := hγ (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (a + t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [this]
    congr 1; ring

theorem IsLengthSpace.hasApproxSegments (h : IsLengthSpace X) : HasApproxSegments X := by
  intro x y a ha hay η hη
  obtain ⟨z, hz, hzy⟩ := h.exists_dist_eq_le x y ha hay hη
  exact ⟨z, hz.le, hzy⟩

/-- Hopf–Rinow (metric form, proved in `Metric/HopfRinow.lean`): proper length spaces are
geodesic. -/
theorem IsLengthSpace.isGeodesicSpace {X : Type*} [MetricSpace X] [ProperSpace X]
    (h : IsLengthSpace X) : IsGeodesicSpace X :=
  h.exists_shortestPath

theorem hasApproxSegments_of_normedSpace [SeminormedAddCommGroup V] [NormedSpace ℝ V] :
    HasApproxSegments V := by
  intro x y a ha hay η hη
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hD | hD
  · refine ⟨x, by simp [ha], ?_⟩
    have : a = 0 := le_antisymm (hD ▸ hay) ha
    rw [this]; linarith
  · refine ⟨AffineMap.lineMap x y (a / dist x y), ?_, ?_⟩
    · rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hD.le),
        div_mul_cancel₀ _ hD.ne']
    · rw [dist_lineMap_right, Real.norm_eq_abs,
        abs_of_nonneg (by rw [sub_nonneg, div_le_one hD]; exact hay), sub_mul,
        div_mul_cancel₀ _ hD.ne', one_mul]
      linarith

end Segments

section Products

/-! ### `ℓ²` products `WithLp 2 (V × Z)` -/

variable [PseudoMetricSpace V] [PseudoMetricSpace Z]

/-- The `ℓ²` product distance. -/
theorem dist_withLp_two (x y : WithLp 2 (V × Z)) :
    dist x y = √(dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat]
  congr 2 <;> exact Real.rpow_two _

theorem dist_fst_le_withLp_two (x y : WithLp 2 (V × Z)) : dist x.fst y.fst ≤ dist x y := by
  rw [dist_withLp_two]
  calc dist x.fst y.fst = √(dist x.fst y.fst ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist x.snd y.snd)])

theorem dist_snd_le_withLp_two (x y : WithLp 2 (V × Z)) : dist x.snd y.snd ≤ dist x y := by
  rw [dist_withLp_two]
  calc dist x.snd y.snd = √(dist x.snd y.snd ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist x.fst y.fst)])

/-- `|d(x,y) - d(x₁,y₁)| ≤ d(x₂,y₂)` in an `ℓ²` product. -/
theorem abs_dist_sub_dist_fst_le (x y : WithLp 2 (V × Z)) :
    |dist x y - dist x.fst y.fst| ≤ dist x.snd y.snd := by
  have h1 := dist_fst_le_withLp_two x y
  rw [abs_of_nonneg (by linarith)]
  have : dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
    rw [dist_withLp_two, Real.sqrt_le_left (by positivity)]
    nlinarith [dist_nonneg (x := x.fst) (y := y.fst), dist_nonneg (x := x.snd) (y := y.snd)]
  linarith

theorem dist_toLp_same_snd (v v' : V) (z : Z) :
    dist (WithLp.toLp 2 (v, z)) (WithLp.toLp 2 (v', z)) = dist v v' := by
  rw [dist_withLp_two]
  simp [Real.sqrt_sq dist_nonneg]

theorem dist_toLp_same_fst (v : V) (z z' : Z) :
    dist (WithLp.toLp 2 (v, z)) (WithLp.toLp 2 (v, z')) = dist z z' := by
  rw [dist_withLp_two]
  simp [Real.sqrt_sq dist_nonneg]

/-- Minkowski's inequality in `ℝ²`. -/
theorem sqrt_add_sq_add_sq_le (p q r s : ℝ) :
    √((p + q) ^ 2 + (r + s) ^ 2) ≤ √(p ^ 2 + r ^ 2) + √(q ^ 2 + s ^ 2) := by
  have hA := Real.sq_sqrt (show 0 ≤ p ^ 2 + r ^ 2 by positivity)
  have hB := Real.sq_sqrt (show 0 ≤ q ^ 2 + s ^ 2 by positivity)
  have hAB : p * q + r * s ≤ √(p ^ 2 + r ^ 2) * √(q ^ 2 + s ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg (p * s - r * q)]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sqrt_nonneg (p ^ 2 + r ^ 2), Real.sqrt_nonneg (q ^ 2 + s ^ 2)]

/-- Approximate segments are stable under `ℓ²` products. -/
theorem HasApproxSegments.withLp (hV : HasApproxSegments V) (hZ : HasApproxSegments Z) :
    HasApproxSegments (WithLp 2 (V × Z)) := by
  intro x y a ha hay η hη
  set d₁ := dist x.fst y.fst
  set d₂ := dist x.snd y.snd
  have hD : dist x y = √(d₁ ^ 2 + d₂ ^ 2) := dist_withLp_two x y
  have hd₁ : 0 ≤ d₁ := dist_nonneg
  have hd₂ : 0 ≤ d₂ := dist_nonneg
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · refine ⟨x, by simp [ha], ?_⟩
    have : a = 0 := le_antisymm (h0 ▸ hay) ha
    rw [this]; linarith
  set t := a / dist x y with ht
  have ht0 : 0 ≤ t := div_nonneg ha hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).2 hay
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨z₁, hz₁, hz₁'⟩ := hV x.fst y.fst (t * d₁) (mul_nonneg ht0 hd₁)
    (by nlinarith) (η / 2) hη2
  obtain ⟨z₂, hz₂, hz₂'⟩ := hZ x.snd y.snd (t * d₂) (mul_nonneg ht0 hd₂)
    (by nlinarith) (η / 2) hη2
  refine ⟨WithLp.toLp 2 (z₁, z₂), ?_, ?_⟩
  · rw [dist_withLp_two]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    have hta : t * dist x y = a := by rw [ht, div_mul_cancel₀ _ hpos.ne']
    calc √(dist x.fst z₁ ^ 2 + dist x.snd z₂ ^ 2) ≤ √((t * d₁) ^ 2 + (t * d₂) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have := pow_le_pow_left₀ dist_nonneg hz₁ 2
            have := pow_le_pow_left₀ dist_nonneg hz₂ 2
            linarith)
      _ = t * dist x y := by
          rw [hD, ← Real.sqrt_sq ht0, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht0]
          congr 1; ring
      _ = a := hta
  · rw [dist_withLp_two]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    have hta : (1 - t) * dist x y = dist x y - a := by
      rw [sub_mul, one_mul, ht, div_mul_cancel₀ _ hpos.ne']
    have e1 : dist z₁ y.fst ≤ (1 - t) * d₁ + η / 2 := by linarith
    have e2 : dist z₂ y.snd ≤ (1 - t) * d₂ + η / 2 := by linarith
    have h1t : 0 ≤ 1 - t := by linarith
    calc √(dist z₁ y.fst ^ 2 + dist z₂ y.snd ^ 2)
        ≤ √(((1 - t) * d₁ + η / 2) ^ 2 + ((1 - t) * d₂ + η / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have := pow_le_pow_left₀ dist_nonneg e1 2
            have := pow_le_pow_left₀ dist_nonneg e2 2
            linarith)
      _ ≤ √(((1 - t) * d₁) ^ 2 + ((1 - t) * d₂) ^ 2) + √((η / 2) ^ 2 + (η / 2) ^ 2) :=
          sqrt_add_sq_add_sq_le _ _ _ _
      _ ≤ (1 - t) * dist x y + η := by
          gcongr
          · rw [hD, ← Real.sqrt_sq h1t, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1t]
            exact le_of_eq (by congr 1; ring)
          · rw [Real.sqrt_le_left hη.le]; nlinarith
      _ = dist x y - a + η := by rw [hta]

/-- The second-factor embedding `Z → V × Z`, `w ↦ (v₀, w)`, is a pointed `0`-approximation
(isometric and onto the ball) when `V` is a single point. Used for "every ball is
`(0,ε)`-split" (`Z ≅ ℝ⁰ × Z`). -/
theorem isPointedApprox_toLp_subsingleton [Subsingleton V] (v₀ : V) (z : Z) (T ε : ℝ)
    (hε : 0 ≤ ε) :
    IsPointedApprox (fun w : Z => WithLp.toLp 2 (v₀, w)) z (WithLp.toLp 2 (v₀, z)) T ε where
  mapsTo w hw := by
    rw [mem_closedBall, dist_toLp_same_fst]; exact hw
  map_base := rfl
  distortion w _ w' _ := by
    rw [dist_toLp_same_fst, sub_self, abs_zero]; exact hε
  dense y hy := by
    have hy' : y = WithLp.toLp 2 (v₀, y.snd) := by
      rw [WithLp.ext_iff]; exact Prod.ext (Subsingleton.elim _ _) rfl
    refine ⟨y.snd, ?_, ?_⟩
    · rw [mem_closedBall] at hy ⊢
      rw [hy', dist_toLp_same_fst] at hy; exact hy
    · rw [← hy', dist_self]; exact hε

/-- Blueprint C.7.1(i): `|√(a² + b²) - √(a² + c²)| ≤ |b - c|` for `b, c ≥ 0`. -/
theorem abs_sqrt_sq_add_sq_sub_le (a : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |√(a ^ 2 + b ^ 2) - √(a ^ 2 + c ^ 2)| ≤ |b - c| := by
  have key : ∀ b c : ℝ, 0 ≤ c → c ≤ b →
      √(a ^ 2 + b ^ 2) ≤ √(a ^ 2 + c ^ 2) + (b - c) ∧ √(a ^ 2 + c ^ 2) ≤ √(a ^ 2 + b ^ 2) := by
    intro b c hc hcb
    refine ⟨?_, Real.sqrt_le_sqrt (by nlinarith)⟩
    have := sqrt_add_sq_add_sq_le a 0 c (b - c)
    simp only [add_zero, zero_pow two_ne_zero, zero_add, add_sub_cancel] at this
    rwa [Real.sqrt_sq (by linarith)] at this
  rcases le_total c b with h | h
  · obtain ⟨h1, h2⟩ := key b c hc h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨h1, h2⟩ := key c b hb h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- **Product approximation** (blueprint C.7.5): if `g` is a pointed `ε`-approximation
`B̄_T(z) → B̄_T(z')`, then `P(v, w) = (v, g w)` on `V × Z` (`ℓ²`) satisfies `P(v₀, z) = (v₀, z')`,
has distortion `≤ ε` on `B̄_T((v₀, z))`, and every point of `B̄_{T - 2ε}((v₀, z'))` is within `ε`
of `P(B̄_T((v₀, z)))`. -/
theorem IsPointedApprox.prodMap {Z' : Type*} [PseudoMetricSpace Z'] {g : Z → Z'} {z : Z} {z' : Z'}
    {T ε : ℝ} (hg : IsPointedApprox g z z' T ε) (hε : 0 ≤ ε) (v₀ : V) :
    (fun x : WithLp 2 (V × Z) => WithLp.toLp 2 (x.fst, g x.snd)) (WithLp.toLp 2 (v₀, z)) =
        WithLp.toLp 2 (v₀, z') ∧
      DistortionLE (fun x : WithLp 2 (V × Z) => WithLp.toLp 2 (x.fst, g x.snd))
        (closedBall (WithLp.toLp 2 (v₀, z)) T) ε ∧
      ∀ y ∈ closedBall (WithLp.toLp 2 (v₀, z')) (T - 2 * ε),
        ∃ x ∈ closedBall (WithLp.toLp 2 (v₀, z)) T,
          dist (WithLp.toLp 2 (x.fst, g x.snd)) y ≤ ε := by
  have hsnd : ∀ x ∈ closedBall (WithLp.toLp 2 (v₀, z)) T, x.snd ∈ closedBall z T := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    have := dist_snd_le_withLp_two x (WithLp.toLp 2 (v₀, z))
    simp only [WithLp.toLp_snd] at this
    linarith
  refine ⟨by simp [hg.map_base], fun x hx x' hx' => ?_, fun y hy => ?_⟩
  · rw [dist_withLp_two, dist_withLp_two x x']
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    exact (abs_sqrt_sq_add_sq_sub_le _ dist_nonneg dist_nonneg).trans
      (hg.distortion _ (hsnd x hx) _ (hsnd x' hx'))
  · rw [mem_closedBall, dist_withLp_two] at hy
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hy
    have hT2 : 0 ≤ T - 2 * ε := le_trans (Real.sqrt_nonneg _) hy
    have hw' : y.snd ∈ closedBall z' T := by
      rw [mem_closedBall]
      have : dist y.snd z' ≤ √(dist y.fst v₀ ^ 2 + dist y.snd z' ^ 2) := by
        calc dist y.snd z' = √(dist y.snd z' ^ 2) := (Real.sqrt_sq dist_nonneg).symm
          _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist y.fst v₀)])
      linarith
    obtain ⟨w, hw, hgw⟩ := hg.dense _ hw'
    refine ⟨WithLp.toLp 2 (y.fst, w), ?_, ?_⟩
    · rw [mem_closedBall, dist_withLp_two]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      have h1 : dist w z ≤ dist y.snd z' + 2 * ε := by
        have := hg.distortion.dist_le hw (mem_closedBall_self (by
          linarith [dist_nonneg (x := w) (y := z), mem_closedBall.1 hw]))
        rw [hg.map_base] at this
        linarith [dist_triangle (g w) y.snd z']
      calc √(dist y.fst v₀ ^ 2 + dist w z ^ 2)
          ≤ √((dist y.fst v₀ + 0) ^ 2 + (dist y.snd z' + 2 * ε) ^ 2) :=
            Real.sqrt_le_sqrt (by
              have := pow_le_pow_left₀ dist_nonneg h1 2
              simp only [add_zero]; linarith)
        _ ≤ √(dist y.fst v₀ ^ 2 + dist y.snd z' ^ 2) + √(0 ^ 2 + (2 * ε) ^ 2) :=
            sqrt_add_sq_add_sq_le _ _ _ _
        _ ≤ T := by
            rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]; linarith
    · rw [dist_withLp_two]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self]
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq dist_nonneg]
      exact hgw

end Products

section Recenter

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- **Restriction and recentering** (the constant `C₁ = 6` of Proposition 4.5).
Let `f` be `GHClose` at `(a, b)`, radius `T`, error `ε`, with target having approximate
segments. If `q ∈ B̄_T(a)`, `d(f q, c) ≤ ε`, `0 ≤ S` and `d(b, c) + S + 3ε ≤ T`, then `f` is
`GHClose` at `(q, c)`, radius `S`, error `6ε = recenterConst * ε`, and `d(q, a) ≤ d(b, c) + 3ε`. -/
theorem GHClose.recenter (hY : HasApproxSegments Y) {f : X → Y} {a q : X} {b c : Y} {T S ε : ℝ}
    (hf : GHClose f a b T ε) (hq : q ∈ closedBall a T) (hqc : dist (f q) c ≤ ε) (hS : 0 ≤ S)
    (hmargin : dist b c + S + 3 * ε ≤ T) :
    GHClose f q c S (recenterConst * ε) ∧ dist q a ≤ dist b c + 3 * ε := by
  have hε : 0 ≤ ε := hf.nonneg
  have hT : 0 ≤ T := by linarith [dist_nonneg (x := b) (y := c)]
  have ha : a ∈ closedBall a T := mem_closedBall_self hT
  -- distance of the new centre from the old one
  have hqa : dist q a ≤ dist b c + 3 * ε := by
    have h1 := hf.distortion.dist_le hq ha
    have h2 : dist (f q) (f a) ≤ dist (f q) c + dist c b + dist b (f a) := dist_triangle4 _ _ _ _
    have h3 := hf.dist_base
    rw [dist_comm b (f a), dist_comm c b] at h2
    linarith
  -- the new ball lies in the old one
  have hsub : closedBall q S ⊆ closedBall a T := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    linarith [dist_triangle x q a]
  refine ⟨⟨by unfold recenterConst; linarith, hf.distortion.mono hsub
    (by unfold recenterConst; linarith), ?_⟩, hqa⟩
  intro y hy
  rw [mem_closedBall] at hy
  set D := dist y c with hDdef
  have hyb : y ∈ closedBall b T := by
    rw [mem_closedBall]; linarith [dist_triangle y c b, dist_comm c b]
  unfold recenterConst
  by_cases hA : D + 3 * ε ≤ S
  · -- direct: the preimage already lies in the new ball
    obtain ⟨x, hx, hxy⟩ := hf.dense y hyb
    refine ⟨x, ?_, by linarith⟩
    rw [mem_closedBall]
    have h1 := hf.distortion.dist_le hx hq
    have h2 : dist (f x) (f q) ≤ dist (f x) y + dist y c + dist c (f q) := dist_triangle4 _ _ _ _
    rw [dist_comm c (f q)] at h2
    linarith
  push Not at hA
  have hεpos : 0 < ε := by linarith
  by_cases hB : D ≤ 5 * ε
  · refine ⟨q, mem_closedBall_self hS, ?_⟩
    linarith [dist_triangle (f q) c y, dist_comm c y]
  push Not at hB
  -- pull `y` back towards `c` along an approximate segment
  obtain ⟨y', hy'1, hy'2⟩ := hY c y (D - 4 * ε) (by linarith)
    (by rw [dist_comm]; linarith) ε hεpos
  rw [dist_comm c y] at hy'2
  have hy'b : y' ∈ closedBall b T := by
    rw [mem_closedBall]
    linarith [dist_triangle y' c b, dist_comm c b, dist_comm c y']
  obtain ⟨x, hx, hxy'⟩ := hf.dense y' hy'b
  refine ⟨x, ?_, ?_⟩
  · rw [mem_closedBall]
    have h1 := hf.distortion.dist_le hx hq
    have h2 : dist (f x) (f q) ≤ dist (f x) y' + dist y' c + dist c (f q) :=
      dist_triangle4 _ _ _ _
    rw [dist_comm c (f q), dist_comm y' c] at h2
    linarith
  · linarith [dist_triangle (f x) y' y]

/-- **Concentric restriction**: `GHClose` at radius `T` with error `ε` gives `GHClose` at every
radius `0 ≤ S ≤ T - 3ε` with error `6ε`. -/
theorem GHClose.restrict (hY : HasApproxSegments Y) {f : X → Y} {a : X} {b : Y} {T S ε : ℝ}
    (hf : GHClose f a b T ε) (hS : 0 ≤ S) (hST : S + 3 * ε ≤ T) :
    GHClose f a b S (recenterConst * ε) := by
  have hε := hf.nonneg
  refine (hf.recenter hY (q := a) (c := b) (S := S) (mem_closedBall_self (by linarith))
    hf.dist_base hS (by rw [dist_self]; linarith)).1

end Recenter

section Projection

variable [PseudoMetricSpace X] [PseudoMetricSpace V] [PseudoMetricSpace Z]

/-- **Projection onto the first factor.** If `f : X → V × Z` (`ℓ²`) is `GHClose` at
`(a, (v₀, z))` and the second components of `f(B̄_T(a))` stay within `ρ` of `z`, then
`pr₁ ∘ f` is `GHClose` at `(a, v₀)` with error `ε + 2ρ`. -/
theorem GHClose.fst {f : X → WithLp 2 (V × Z)} {a : X} {v₀ : V} {z : Z} {T ε ρ : ℝ}
    (hf : GHClose f a (WithLp.toLp 2 (v₀, z)) T ε) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ x ∈ closedBall a T, dist (f x).snd z ≤ ρ) :
    GHClose (fun x => (f x).fst) a v₀ T (ε + 2 * ρ) where
  dist_base := by
    have := dist_fst_le_withLp_two (f a) (WithLp.toLp 2 (v₀, z))
    simp only [WithLp.toLp_fst] at this
    linarith [hf.dist_base]
  distortion x hx x' hx' := by
    have h1 := abs_dist_sub_dist_fst_le (f x) (f x')
    have h2 := hf.distortion x hx x' hx'
    have h3 : dist (f x).snd (f x').snd ≤ 2 * ρ := by
      linarith [dist_triangle (f x).snd z (f x').snd, hρ x hx, hρ x' hx',
        dist_comm (f x').snd z]
    calc |dist (f x).fst (f x').fst - dist x x'|
        ≤ |dist (f x) (f x') - dist (f x).fst (f x').fst| + |dist (f x) (f x') - dist x x'| := by
          rw [abs_sub_comm (dist (f x) (f x'))]
          have := abs_add_le (dist (f x).fst (f x').fst - dist (f x) (f x'))
            (dist (f x) (f x') - dist x x')
          simpa using this
      _ ≤ ε + 2 * ρ := by linarith
  dense v hv := by
    have hv' : WithLp.toLp 2 (v, z) ∈ closedBall (WithLp.toLp 2 (v₀, z)) T := by
      rw [mem_closedBall, dist_toLp_same_snd]; exact hv
    obtain ⟨x, hx, hxv⟩ := hf.dense _ hv'
    refine ⟨x, hx, ?_⟩
    have := dist_fst_le_withLp_two (f x) (WithLp.toLp 2 (v, z))
    simp only [WithLp.toLp_fst] at this
    linarith

end Projection

end IntermediateCurvature
