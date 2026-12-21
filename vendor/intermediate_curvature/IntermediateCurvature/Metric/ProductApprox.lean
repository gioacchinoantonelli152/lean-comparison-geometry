module

public import IntermediateCurvature.Metric.GromovApprox

/-!
# Quasi-inverses, margins and product compositions of pointed approximations

* `IsPointedApprox.exists_quasiInverse`: a pointed `ε`-approximation
  `B̄_T(a) → B̄_T(b)` has a pointed `3ε`-approximation `B̄_T(b) → B̄_T(a)` as quasi-inverse, with
  `d(f(g y), y) ≤ ε` and `d(g(f x), x) ≤ 2ε` on the balls.
* `GHClose.exists_isPointedApprox`: for a geodesic target, `GHClose` at radius `T` gives a pointed
  `7ε`-approximation at every radius `0 ≤ R ≤ T`, within `2ε` of `f`.
* `ghClose_of_margin`: the **margin form of concentric restriction**. If `d(f a, b) ≤ η`, the
  distortion on `B̄_T(a)` is `≤ η` and every point of `B̄_{T-θ}(b)` is `η`-close to `f(B̄_T(a))`,
  then `f` is `GHClose` at radius `S` with error `6η` whenever `S + 3η ≤ T - θ` (target with
  approximate segments).
* `GHClose.prodMap_comp`: composition of a `GHClose` map `f : X → V × Z` (`ℓ²`) with
  `id × g`, `g` a pointed approximation `B̄_{T'}(z) → B̄_{T'}(z')` (no `mapsTo` is
  needed). The first component is unchanged (`prodMap_fst`).
* `hasApproxSegments_withLp_of_isGeodesicSpace`: `ℓ²` products of a normed space and a geodesic
  space have approximate segments.
-/

@[expose] public section

open Set Metric

noncomputable section

namespace IntermediateCurvature

variable {X Y V Z Z' : Type*}

section QuasiInverse

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- **Quasi-inverse** (blueprint C.3.4(b)). -/
theorem IsPointedApprox.exists_quasiInverse {f : X → Y} {a : X} {b : Y} {T ε : ℝ}
    (h : IsPointedApprox f a b T ε) :
    ∃ g : Y → X, IsPointedApprox g b a T (3 * ε) ∧
      (∀ y ∈ closedBall b T, dist (f (g y)) y ≤ ε) ∧
      ∀ x ∈ closedBall a T, dist (g (f x)) x ≤ 2 * ε := by
  classical
  let g : Y → X := fun y =>
    if hy : y ∈ closedBall b T ∧ y ≠ b then (h.dense y hy.1).choose else a
  have hg1 : ∀ y ∈ closedBall b T, g y ∈ closedBall a T ∧ dist (f (g y)) y ≤ ε := by
    intro y hy
    have hT : 0 ≤ T := le_trans dist_nonneg (mem_closedBall.1 hy)
    have hε : 0 ≤ ε := h.nonneg hT
    by_cases hyb : y = b
    · have : g y = a := by simp only [g]; rw [dite_eq_right]; exact fun h' => h'.2 hyb
      rw [this, h.map_base, hyb, dist_self]
      exact ⟨mem_closedBall_self hT, hε⟩
    · have hy' : y ∈ closedBall b T ∧ y ≠ b := ⟨hy, hyb⟩
      have : g y = (h.dense y hy).choose := by simp only [g]; rw [dite_eq_left hy']
      rw [this]
      exact (h.dense y hy).choose_spec
  have hgb : g b = a := by simp only [g]; rw [dite_eq_right]; exact fun h' => h'.2 rfl
  refine ⟨g, ⟨fun y hy => (hg1 y hy).1, hgb, fun y hy y' hy' => ?_, fun x hx => ?_⟩,
    fun y hy => (hg1 y hy).2, fun x hx => ?_⟩
  · have k1 := h.distortion _ (hg1 y hy).1 _ (hg1 y' hy').1
    have k2 := (hg1 y hy).2
    have k3 := (hg1 y' hy').2
    have t1 := dist_triangle4 (f (g y)) y y' (f (g y'))
    have t2 := dist_triangle4 y (f (g y)) (f (g y')) y'
    rw [abs_le] at k1 ⊢
    constructor <;> linarith [dist_comm y (f (g y)), dist_comm y' (f (g y'))]
  · have hε : 0 ≤ ε := h.nonneg (le_trans dist_nonneg (mem_closedBall.1 hx))
    refine ⟨f x, h.mapsTo hx, ?_⟩
    have k1 := (hg1 (f x) (h.mapsTo hx)).2
    have k2 := h.distortion.dist_le (hg1 (f x) (h.mapsTo hx)).1 hx
    linarith
  · have k1 := (hg1 (f x) (h.mapsTo hx)).2
    have k2 := h.distortion.dist_le (hg1 (f x) (h.mapsTo hx)).1 hx
    linarith

/-- For a geodesic target, `GHClose` at radius `T` gives a pointed `7ε`-approximation at every
radius `0 ≤ R ≤ T`, moving `f` by at most `2ε` (Lemma C.4.1 with `θ = 0`). -/
theorem GHClose.exists_isPointedApprox (hY : IsGeodesicSpace Y) {f : X → Y} {a : X} {b : Y}
    {T ε R : ℝ} (h : GHClose f a b T ε) (hR : 0 ≤ R) (hRT : R ≤ T) :
    ∃ g : X → Y, IsPointedApprox g a b R (7 * ε) ∧
      ∀ x ∈ closedBall a R, dist (g x) (f x) ≤ 2 * ε :=
  isPointedApprox_of_margin hY h.dist_base h.distortion (by simpa using h.dense) le_rfl hR
    (by linarith)

/-- **Concentric restriction with a margin.** -/
theorem ghClose_of_margin (hY : HasApproxSegments Y) {f : X → Y} {a : X} {b : Y} {T θ η S : ℝ}
    (h1 : dist (f a) b ≤ η) (h2 : DistortionLE f (closedBall a T) η)
    (h3 : ∀ y ∈ closedBall b (T - θ), ∃ x ∈ closedBall a T, dist (f x) y ≤ η)
    (hθ : 0 ≤ θ) (hS : 0 ≤ S) (hST : S + 3 * η ≤ T - θ) : GHClose f a b S (6 * η) := by
  have hη : 0 ≤ η := dist_nonneg.trans h1
  have hT : 0 ≤ T := by linarith
  have ha : a ∈ closedBall a T := mem_closedBall_self hT
  have hsub : closedBall a S ⊆ closedBall a T := closedBall_subset_closedBall (by linarith)
  refine ⟨by linarith, h2.mono hsub (by linarith), fun y hy => ?_⟩
  rw [mem_closedBall] at hy
  set D := dist y b with hDdef
  by_cases hA : D + 3 * η ≤ S
  · obtain ⟨x, hx, hxy⟩ := h3 y (by rw [mem_closedBall]; linarith)
    refine ⟨x, ?_, by linarith⟩
    rw [mem_closedBall]
    have k1 := h2.dist_le hx ha
    have k2 := dist_triangle4 (f x) y b (f a)
    linarith [dist_comm b (f a)]
  push Not at hA
  have hηpos : 0 < η := by linarith
  by_cases hB : D ≤ 5 * η
  · refine ⟨a, mem_closedBall_self hS, ?_⟩
    linarith [dist_triangle (f a) b y, dist_comm b y]
  push Not at hB
  obtain ⟨y', hy'1, hy'2⟩ := hY b y (D - 4 * η) (by linarith) (by rw [dist_comm]; linarith)
    η hηpos
  rw [dist_comm b y] at hy'2
  obtain ⟨x, hx, hxy'⟩ := h3 y' (by rw [mem_closedBall, dist_comm]; linarith)
  refine ⟨x, ?_, by linarith [dist_triangle (f x) y' y]⟩
  rw [mem_closedBall]
  have k1 := h2.dist_le hx ha
  have k2 := dist_triangle4 (f x) y' b (f a)
  linarith [dist_comm b (f a), dist_comm y' b]

end QuasiInverse

section Products

variable [PseudoMetricSpace X] [PseudoMetricSpace V] [PseudoMetricSpace Z] [PseudoMetricSpace Z']

/-- The map `id × g` on an `ℓ²` product. -/
def prodMapSnd (g : Z → Z') (p : WithLp 2 (V × Z)) : WithLp 2 (V × Z') :=
  WithLp.toLp 2 (p.fst, g p.snd)

omit [PseudoMetricSpace V] [PseudoMetricSpace Z] [PseudoMetricSpace Z'] in
@[simp] theorem prodMap_fst (g : Z → Z') (p : WithLp 2 (V × Z)) :
    (prodMapSnd g p).fst = p.fst := rfl

omit [PseudoMetricSpace V] [PseudoMetricSpace Z] [PseudoMetricSpace Z'] in
@[simp] theorem prodMap_snd (g : Z → Z') (p : WithLp 2 (V × Z)) :
    (prodMapSnd g p).snd = g p.snd := rfl

/-- `id × g` changes distances by at most the distortion of `g`. -/
theorem abs_dist_prodMapSnd_sub_le {g : Z → Z'} {S : Set Z} {ε : ℝ} (hg : DistortionLE g S ε)
    {p p' : WithLp 2 (V × Z)} (hp : p.snd ∈ S) (hp' : p'.snd ∈ S) :
    |dist (prodMapSnd g p) (prodMapSnd g p') - dist p p'| ≤ ε := by
  rw [dist_withLp_two, dist_withLp_two p p']
  simp only [prodMap_fst, prodMap_snd]
  exact (abs_sqrt_sq_add_sq_sub_le _ dist_nonneg dist_nonneg).trans (hg _ hp _ hp')

/-- **Composition with `id × g`**. Let `f : X → V × Z` be `GHClose` at
`(a, (v₀, z))`, radius `T`, error `ε₁`, and `g` a pointed `ε₂`-approximation
`B̄_{T'}(z) → B̄_{T'}(z')` with `T + 2ε₁ ≤ T'`. Then `(id × g) ∘ f` is `GHClose` at
`(a, (v₀, z'))` with error `6(ε₁ + 2ε₂)` at every radius `S ≥ 0` with
`S + 6ε₁ + 8ε₂ ≤ T` (and `T ≥ 0`). -/
theorem GHClose.prodMap_comp (hV : HasApproxSegments V) (hZ' : HasApproxSegments Z')
    {f : X → WithLp 2 (V × Z)} {a : X} {v₀ : V} {z : Z} {T ε₁ : ℝ}
    (hf : GHClose f a (WithLp.toLp 2 (v₀, z)) T ε₁) {g : Z → Z'} {z' : Z'} {T' ε₂ : ℝ}
    (hg : IsPointedApprox g z z' T' ε₂) (hT' : T + 2 * ε₁ ≤ T') {S : ℝ} (hS : 0 ≤ S)
    (hST : S + 6 * ε₁ + 8 * ε₂ ≤ T) (hT0 : 0 ≤ T) :
    GHClose (fun x => prodMapSnd g (f x)) a (WithLp.toLp 2 (v₀, z')) S (6 * (ε₁ + 2 * ε₂)) := by
  have hε₁ : 0 ≤ ε₁ := hf.nonneg
  have hT'0 : 0 ≤ T' := by linarith
  have hε₂ : 0 ≤ ε₂ := hg.nonneg hT'0
  set b₀ : WithLp 2 (V × Z) := WithLp.toLp 2 (v₀, z)
  have hPb : prodMapSnd g b₀ = WithLp.toLp 2 (v₀, z') := by
    simp [prodMapSnd, b₀, hg.map_base]
  -- second components of `f(B̄_T(a))` stay in `B̄_{T'}(z)`
  have hsnd : ∀ p : WithLp 2 (V × Z), dist p b₀ ≤ T' → p.snd ∈ closedBall z T' := by
    intro p hp
    have := dist_snd_le_withLp_two p b₀
    rw [mem_closedBall]; exact this.trans hp
  have hfx : ∀ x ∈ closedBall a T, dist (f x) b₀ ≤ T' := by
    intro x hx
    have k1 := hf.distortion.dist_map_le hx (mem_closedBall_self hT0)
    have k2 := dist_triangle (f x) (f a) b₀
    have k3 := hf.dist_base
    rw [mem_closedBall] at hx
    linarith
  have hb₀ : b₀.snd ∈ closedBall z T' := mem_closedBall_self hT'0
  refine ghClose_of_margin (hV.withLp hZ') (θ := 3 * ε₁ + 2 * ε₂) (T := T) ?_ ?_ ?_
    (by positivity) hS (by linarith)
  · rw [← hPb]
    have := abs_dist_prodMapSnd_sub_le hg.distortion (hsnd _ (hfx a (mem_closedBall_self hT0)))
      hb₀
    rw [abs_le] at this
    linarith [hf.dist_base]
  · intro x hx x' hx'
    have k1 := abs_dist_prodMapSnd_sub_le hg.distortion (hsnd _ (hfx x hx)) (hsnd _ (hfx x' hx'))
    have k2 := hf.distortion x hx x' hx'
    calc |dist (prodMapSnd g (f x)) (prodMapSnd g (f x')) - dist x x'|
        ≤ |dist (prodMapSnd g (f x)) (prodMapSnd g (f x')) - dist (f x) (f x')| +
            |dist (f x) (f x') - dist x x'| := by
          have := abs_add_le (dist (prodMapSnd g (f x)) (prodMapSnd g (f x')) - dist (f x) (f x'))
            (dist (f x) (f x') - dist x x')
          simpa using this
      _ ≤ ε₁ + 2 * ε₂ := by linarith
  · intro y hy
    rw [mem_closedBall, dist_withLp_two] at hy
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hy
    set w' := y.snd
    have hyw : dist w' z' ≤ T - (3 * ε₁ + 2 * ε₂) := by
      refine le_trans ?_ hy
      calc dist w' z' = √(dist w' z' ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist y.fst v₀)])
    obtain ⟨w, hw, hgw⟩ := hg.dense w' (by rw [mem_closedBall]; linarith)
    have hwz : dist w z ≤ dist w' z' + 2 * ε₂ := by
      have := hg.distortion.dist_le hw (mem_closedBall_self hT'0)
      rw [hg.map_base] at this
      linarith [dist_triangle (g w) w' z']
    set p : WithLp 2 (V × Z) := WithLp.toLp 2 (y.fst, w)
    have hp : p ∈ closedBall b₀ T := by
      rw [mem_closedBall, dist_withLp_two]
      simp only [p, b₀, WithLp.toLp_fst, WithLp.toLp_snd]
      calc √(dist y.fst v₀ ^ 2 + dist w z ^ 2)
          ≤ √((dist y.fst v₀ + 0) ^ 2 + (dist w' z' + 2 * ε₂) ^ 2) :=
            Real.sqrt_le_sqrt (by
              have := pow_le_pow_left₀ dist_nonneg hwz 2
              simp only [add_zero]; linarith)
        _ ≤ √(dist y.fst v₀ ^ 2 + dist w' z' ^ 2) + √(0 ^ 2 + (2 * ε₂) ^ 2) :=
            sqrt_add_sq_add_sq_le _ _ _ _
        _ ≤ T := by
            rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]; linarith
    obtain ⟨x, hx, hxp⟩ := hf.dense p hp
    refine ⟨x, hx, ?_⟩
    have hpw : p.snd ∈ closedBall z T' := hw
    have k1 := abs_dist_prodMapSnd_sub_le hg.distortion (hsnd _ (hfx x hx)) hpw
    rw [abs_le] at k1
    have k2 : dist (prodMapSnd g p) y = dist (g w) w' := by
      have hy' : y = WithLp.toLp 2 (y.fst, w') := rfl
      rw [hy']
      exact dist_toLp_same_fst _ _ _
    have := dist_triangle (prodMapSnd g (f x)) (prodMapSnd g p) y
    linarith

/-- `ℓ²` products of a normed space and a geodesic space have approximate segments. -/
theorem hasApproxSegments_withLp_of_isGeodesicSpace {V Y : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [PseudoMetricSpace Y] (hY : IsGeodesicSpace Y) :
    HasApproxSegments (WithLp 2 (V × Y)) :=
  hasApproxSegments_of_normedSpace.withLp hY.hasApproxSegments

end Products

end IntermediateCurvature
