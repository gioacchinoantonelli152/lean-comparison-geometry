module

public import IntermediateCurvature.Metric.Rescale
public import IntermediateCurvature.Paper.Split

/-!
# Rescaling metric spaces and pointed Gromov–Hausdorff approximations (blueprint C.10.2)

* `ScaledMetric c Y` (`c > 0`): the metric space `(Y, c · d)`, with the uniformity (hence topology)
  of `Y`. It is proper, geodesic, or a length space whenever `Y` is
  (`instProperSpace`, `isGeodesicSpace_scaled`, `isLengthSpace_scaled`).
* `GHClose.scale`, `IsPointedApprox.scale`: if the distances of the source and the target are
  multiplied by the same `c > 0` (along surjections), a `GHClose`/`IsPointedApprox` witness at
  radius `T` and error `ε` becomes one at radius `c T` and error `c ε`.
* The scale maps used by the paper's rescalings: `MetricOf (Rescale c M) ↔ MetricOf M`
  (`dist_metricOf_rescale`), `v ↦ c v` on a normed space, and
  `prodScale c : ℝᵏ × Y → ℝᵏ × (Y, c d)`, `(v, y) ↦ (c v, y)` (`ℓ²` product, `dist_prodScale`).
* Packaged transfers for the shapes in `Conditional/Inputs.lean`:
  `exists_ghClose_euclid_rescale` (hypothesis of Prop 4.4),
  `exists_ghClose_prod_rescale`, `exists_ghClose_prod_unrescale` (conclusion of Prop 4.4,
  hypothesis of Lemma 4.1), `isSplitBall_of_rescale` (conclusion of Lemma 4.1),
  `exists_segment_scaled` (segment hypothesis of Lemma 4.1).
-/

@[expose] public section

open Set Metric Filter
open scoped ENNReal NNReal Topology Uniformity

noncomputable section

universe u v

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Scaled metric spaces -/

/-- The type synonym of a metric space `Y` carrying the distance `c · d`. -/
def ScaledMetric (c : ℝ) (Y : Type u) : Type u := Y

namespace ScaledMetric

variable {c : ℝ} {Y : Type u}

/-- The identity `Y → ScaledMetric c Y`. -/
def toScaled (c : ℝ) (y : Y) : ScaledMetric c Y := y

/-- The identity `ScaledMetric c Y → Y`. -/
def ofScaled (y : ScaledMetric c Y) : Y := y

@[simp] theorem toScaled_ofScaled (y : ScaledMetric c Y) : toScaled c (ofScaled y) = y := rfl

@[simp] theorem ofScaled_toScaled (y : Y) : ofScaled (toScaled c y) = y := rfl

theorem toScaled_surjective : Function.Surjective (toScaled (Y := Y) c) :=
  fun y ↦ ⟨ofScaled y, rfl⟩

variable [hc : Fact (0 < c)] [MetricSpace Y]

variable (c Y) in
theorem uniformity_eq_scaled :
    𝓤 Y = ⨅ ε > 0, 𝓟 {p : Y × Y | c * dist p.1 p.2 < ε} := by
  rw [PseudoMetricSpace.uniformity_dist]
  refine le_antisymm (le_iInf₂ fun ε hε ↦ ?_) (le_iInf₂ fun ε hε ↦ ?_)
  · refine iInf₂_le_of_le (ε / c) (div_pos hε hc.out) (principal_mono.2 fun p hp ↦ ?_)
    simp only [mem_ofPred_eq] at hp ⊢
    rw [lt_div_iff₀ hc.out] at hp
    linarith
  · refine iInf₂_le_of_le (c * ε) (mul_pos hc.out hε) (principal_mono.2 fun p hp ↦ ?_)
    simp only [mem_ofPred_eq] at hp ⊢
    exact lt_of_mul_lt_mul_left hp hc.out.le

instance : MetricSpace (ScaledMetric c Y) where
  dist x y := c * dist (ofScaled x) (ofScaled y)
  dist_self x := by rw [dist_self (ofScaled x), mul_zero]
  dist_comm x y := by rw [dist_comm (ofScaled x)]
  dist_triangle x y z := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hc.out.le
  toUniformSpace := (inferInstance : UniformSpace Y)
  uniformity_dist := uniformity_eq_scaled c Y
  eq_of_dist_eq_zero {x y} h :=
    (eq_of_dist_eq_zero ((mul_eq_zero.1 h).resolve_left hc.out.ne') : ofScaled x = ofScaled y)

theorem dist_toScaled (x y : Y) : dist (toScaled c x) (toScaled c y) = c * dist x y := rfl

theorem dist_scaled (x y : ScaledMetric c Y) : dist x y = c * dist (ofScaled x) (ofScaled y) :=
  rfl

theorem edist_scaled (x y : ScaledMetric c Y) :
    edist x y = ENNReal.ofReal c * edist (ofScaled x) (ofScaled y) := by
  rw [edist_dist, edist_dist, dist_scaled, ENNReal.ofReal_mul hc.out.le]

theorem closedBall_scaled (x : ScaledMetric c Y) (R : ℝ) :
    closedBall x R = toScaled c '' closedBall (ofScaled x) (R / c) := by
  ext z
  simp only [mem_closedBall, mem_image]
  constructor
  · intro hz
    refine ⟨ofScaled z, ?_, rfl⟩
    rw [le_div_iff₀ hc.out, mul_comm]; exact hz
  · rintro ⟨w, hw, rfl⟩
    rw [le_div_iff₀ hc.out, mul_comm] at hw; exact hw

theorem continuous_toScaled : Continuous (toScaled (Y := Y) c) := continuous_id

theorem continuous_ofScaled : Continuous (ofScaled (c := c) (Y := Y)) := continuous_id

instance [ProperSpace Y] : ProperSpace (ScaledMetric c Y) :=
  ⟨fun x R ↦ by
    rw [closedBall_scaled]
    exact (isCompact_closedBall (ofScaled x) (R / c)).image continuous_toScaled⟩

/-- Geodesic spaces are stable under scaling. -/
theorem isGeodesicSpace_scaled (h : IsGeodesicSpace Y) : IsGeodesicSpace (ScaledMetric c Y) := by
  intro x y
  obtain ⟨γ, h0, h1, hγ⟩ := h (ofScaled x) (ofScaled y)
  have hc0 : c ≠ 0 := hc.out.ne'
  refine ⟨fun s ↦ toScaled c (γ (s / c)), ?_, ?_, fun s hs t ht ↦ ?_⟩
  · show toScaled c (γ (0 / c)) = x
    rw [zero_div, h0]; rfl
  · show toScaled c (γ (c * dist (ofScaled x) (ofScaled y) / c)) = y
    rw [mul_div_cancel_left₀ _ hc0, h1]; rfl
  · have hmem : ∀ s ∈ Icc 0 (dist x y), s / c ∈ Icc 0 (dist (ofScaled x) (ofScaled y)) := by
      intro s hs
      rw [dist_scaled] at hs
      exact ⟨div_nonneg hs.1 hc.out.le, (div_le_iff₀ hc.out).2 (by linarith [hs.2])⟩
    rw [dist_toScaled, hγ _ (hmem s hs) _ (hmem t ht), ← sub_div, abs_div,
      abs_of_pos hc.out, mul_div_cancel₀ _ hc0]

theorem eVariationOn_scaled (γ : ℝ → ScaledMetric c Y) (s : Set ℝ) :
    eVariationOn γ s = ENNReal.ofReal c * eVariationOn (fun t ↦ ofScaled (γ t)) s := by
  simp only [eVariationOn, edist_scaled, ← Finset.mul_sum, ENNReal.mul_iSup]

/-- Length spaces are stable under scaling. -/
theorem isLengthSpace_scaled (h : IsLengthSpace Y) : IsLengthSpace (ScaledMetric c Y) := by
  have h0 : ENNReal.ofReal c ≠ 0 := by simpa using hc.out
  intro x y
  rw [edist_scaled, h (ofScaled x) (ofScaled y)]
  simp only [eVariationOn_scaled, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  rfl

/-- Segments scale: a unit-speed segment `[-L, L] → Y` through `z` gives the unit-speed segment
`t ↦ γ(t/c)` on `[-cL, cL]` in `(Y, c d)`. -/
theorem exists_segment_scaled {z : Y} {L : ℝ}
    (h : ∃ γ : ℝ → Y, γ 0 = z ∧ ∀ a ∈ Icc (-L) L, ∀ b ∈ Icc (-L) L, dist (γ a) (γ b) = |a - b|) :
    ∃ γ : ℝ → ScaledMetric c Y, γ 0 = toScaled c z ∧
      ∀ a ∈ Icc (-(c * L)) (c * L), ∀ b ∈ Icc (-(c * L)) (c * L), dist (γ a) (γ b) = |a - b| := by
  obtain ⟨γ, h0, hγ⟩ := h
  have hc0 : c ≠ 0 := hc.out.ne'
  have hmem : ∀ a ∈ Icc (-(c * L)) (c * L), a / c ∈ Icc (-L) L := by
    intro a ha
    refine ⟨?_, (div_le_iff₀ hc.out).2 (by linarith [ha.2])⟩
    rw [le_div_iff₀ hc.out]; linarith [ha.1]
  refine ⟨fun t ↦ toScaled c (γ (t / c)), by simp [h0], fun a ha b hb ↦ ?_⟩
  rw [dist_toScaled, hγ _ (hmem a ha) _ (hmem b hb), ← sub_div, abs_div, abs_of_pos hc.out,
    mul_div_cancel₀ _ hc0]

end ScaledMetric

/-! ### Scaling of pointed approximations -/

section Scale

variable {X Y X' Y' : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace X']
  [PseudoMetricSpace Y'] {c : ℝ}

/-- Points of a ball of radius `cT` go to the ball of radius `T` under a `c⁻¹`-scaling. -/
theorem mem_closedBall_of_scale (hc : 0 < c) {φ : X' → X}
    (hφ : ∀ a b, dist a b = c * dist (φ a) (φ b)) {a x : X'} {T : ℝ}
    (hx : x ∈ closedBall a (c * T)) : φ x ∈ closedBall (φ a) T := by
  rw [mem_closedBall, hφ] at hx
  exact le_of_mul_le_mul_left hx hc

/-- **Scaling of `GHClose`.** If `d_{X'} = c · d_X ∘ φ` and `d_{Y'} ∘ ψ = c · d_Y` (`φ, ψ`
surjective), then `GHClose f (φ a) b T ε` gives `GHClose (ψ ∘ f ∘ φ) a (ψ b) (c T) (c ε)`. -/
theorem GHClose.scale (hc : 0 < c) {φ : X' → X} (hφs : Function.Surjective φ)
    (hφ : ∀ a b, dist a b = c * dist (φ a) (φ b)) {ψ : Y → Y'} (hψs : Function.Surjective ψ)
    (hψ : ∀ a b, dist (ψ a) (ψ b) = c * dist a b) {f : X → Y} {a : X'} {b : Y} {T ε : ℝ}
    (h : GHClose f (φ a) b T ε) : GHClose (fun x ↦ ψ (f (φ x))) a (ψ b) (c * T) (c * ε) where
  dist_base := by
    rw [hψ]; exact mul_le_mul_of_nonneg_left h.dist_base hc.le
  distortion x hx x' hx' := by
    have := h.distortion _ (mem_closedBall_of_scale hc hφ hx) _ (mem_closedBall_of_scale hc hφ hx')
    rw [hψ, hφ x x', ← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left this hc.le
  dense y' hy' := by
    obtain ⟨y, rfl⟩ := hψs y'
    have hy : y ∈ closedBall b T := by
      rw [mem_closedBall, ← mul_le_mul_iff_of_pos_left hc, ← hψ]; exact hy'
    obtain ⟨x, hx, hxy⟩ := h.dense y hy
    obtain ⟨x', rfl⟩ := hφs x
    refine ⟨x', ?_, ?_⟩
    · rw [mem_closedBall, hφ]; exact mul_le_mul_of_nonneg_left hx hc.le
    · rw [hψ]; exact mul_le_mul_of_nonneg_left hxy hc.le

/-- **Scaling of `IsPointedApprox`** (same hypotheses as `GHClose.scale`). -/
theorem IsPointedApprox.scale (hc : 0 < c) {φ : X' → X} (hφs : Function.Surjective φ)
    (hφ : ∀ a b, dist a b = c * dist (φ a) (φ b)) {ψ : Y → Y'} (hψs : Function.Surjective ψ)
    (hψ : ∀ a b, dist (ψ a) (ψ b) = c * dist a b) {f : X → Y} {a : X'} {b : Y} {T ε : ℝ}
    (h : IsPointedApprox f (φ a) b T ε) :
    IsPointedApprox (fun x ↦ ψ (f (φ x))) a (ψ b) (c * T) (c * ε) where
  mapsTo x hx := by
    have := h.mapsTo (mem_closedBall_of_scale hc hφ hx)
    rw [mem_closedBall] at this ⊢
    rw [hψ]; exact mul_le_mul_of_nonneg_left this hc.le
  map_base := by rw [h.map_base]
  distortion x hx x' hx' := by
    have := h.distortion _ (mem_closedBall_of_scale hc hφ hx) _ (mem_closedBall_of_scale hc hφ hx')
    rw [hψ, hφ x x', ← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left this hc.le
  dense y' hy' := by
    obtain ⟨y, rfl⟩ := hψs y'
    have hy : y ∈ closedBall b T := by
      rw [mem_closedBall, ← mul_le_mul_iff_of_pos_left hc, ← hψ]; exact hy'
    obtain ⟨x, hx, hxy⟩ := h.dense y hy
    obtain ⟨x', rfl⟩ := hφs x
    refine ⟨x', ?_, ?_⟩
    · rw [mem_closedBall, hφ]; exact mul_le_mul_of_nonneg_left hx hc.le
    · rw [hψ]; exact mul_le_mul_of_nonneg_left hxy hc.le

end Scale

/-! ### The scale maps of the paper's rescalings -/

section Maps

/-- `v ↦ c v` multiplies distances by `c ≥ 0`. -/
theorem dist_smul_of_nonneg {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {c : ℝ}
    (hc : 0 ≤ c) (v w : V) : dist (c • v) (c • w) = c * dist v w := by
  rw [dist_smul₀, Real.norm_of_nonneg hc]

theorem smul_surjective_of_ne {V : Type*} [AddCommGroup V] [Module ℝ V] {c : ℝ} (hc : c ≠ 0) :
    Function.Surjective (fun v : V ↦ c • v) :=
  fun w ↦ ⟨c⁻¹ • w, by simp [smul_smul, mul_inv_cancel₀ hc]⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type u} [MetricSpace Y]

/-- `(v, y) ↦ (c v, y)`, from `V × Y` to `V × (Y, c d)` (`ℓ²` products). -/
def prodScale (c : ℝ) (p : WithLp 2 (V × Y)) : WithLp 2 (V × ScaledMetric c Y) :=
  WithLp.toLp 2 (c • p.fst, ScaledMetric.toScaled c p.snd)

theorem prodScale_toLp (c : ℝ) (v : V) (y : Y) :
    prodScale c (WithLp.toLp 2 (v, y)) = WithLp.toLp 2 (c • v, ScaledMetric.toScaled c y) := rfl

variable {c : ℝ} [hc : Fact (0 < c)]

theorem dist_prodScale (p q : WithLp 2 (V × Y)) :
    dist (prodScale c p) (prodScale c q) = c * dist p q := by
  rw [dist_withLp_two, dist_withLp_two]
  show √(dist (c • p.fst) (c • q.fst) ^ 2 + (c * dist p.snd q.snd) ^ 2) = _
  rw [dist_smul_of_nonneg hc.out.le, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.out.le]

theorem prodScale_surjective : Function.Surjective (prodScale (V := V) (Y := Y) c) := by
  intro p
  refine ⟨WithLp.toLp 2 (c⁻¹ • p.fst, ScaledMetric.ofScaled p.snd), ?_⟩
  rw [prodScale_toLp, smul_smul, mul_inv_cancel₀ hc.out.ne', one_smul]
  rfl

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M]

/-- The identity `MetricOf (Rescale c M) → MetricOf M`. -/
def metricOfUnrescale (x : MetricOf (Rescale c M)) : MetricOf M :=
  toMetricOf (Rescale.ofRescale (ofMetricOf x))

/-- The identity `MetricOf M → MetricOf (Rescale c M)`. -/
def metricOfRescale (c : ℝ) (x : MetricOf M) : MetricOf (Rescale c M) :=
  toMetricOf (Rescale.toRescale c (ofMetricOf x))

theorem dist_metricOf_rescale (x y : MetricOf (Rescale c M)) :
    dist x y = c * dist (metricOfUnrescale x) (metricOfUnrescale y) := by
  show (edist (ofMetricOf x) (ofMetricOf y)).toReal = c * (edist _ _).toReal
  rw [Rescale.edist_rescale, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.out.le]
  rfl

theorem dist_metricOf_unrescale (x y : MetricOf M) :
    dist x y = c⁻¹ * dist (metricOfRescale c x) (metricOfRescale c y) := by
  rw [dist_metricOf_rescale, inv_mul_cancel_left₀ hc.out.ne']
  rfl

theorem metricOfUnrescale_surjective :
    Function.Surjective (metricOfUnrescale (c := c) (M := M)) :=
  fun x ↦ ⟨metricOfRescale c x, rfl⟩

theorem metricOfRescale_surjective :
    Function.Surjective (metricOfRescale (M := M) c) :=
  fun x ↦ ⟨metricOfUnrescale x, rfl⟩

end Maps

/-! ### Packaged transfers for the named inputs -/

section Transfers

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M] {c : ℝ} [hc : Fact (0 < c)]

/-- **Prop 4.4 hypothesis**: `d_GH(B̄_T(p), B̄^{ℝᵏ}_T(0)) ≤ ε` for `g` gives the same at radius
`c T`, error `c ε` for `c² g`. -/
theorem exists_ghClose_euclid_rescale {k : ℕ} {p : M} {T ε : ℝ}
    (h : ∃ f : MetricOf M → 𝔼 k, GHClose f (toMetricOf p) 0 T ε) :
    ∃ f : MetricOf (Rescale c M) → 𝔼 k,
      GHClose f (toMetricOf (Rescale.toRescale c p)) 0 (c * T) (c * ε) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x ↦ c • f (metricOfUnrescale x), ?_⟩
  have := hf.scale (c := c) hc.out (φ := metricOfUnrescale) metricOfUnrescale_surjective
    dist_metricOf_rescale (ψ := fun v : 𝔼 k ↦ c • v) (smul_surjective_of_ne hc.out.ne')
    (dist_smul_of_nonneg hc.out.le) (a := toMetricOf (Rescale.toRescale c p))
  simpa using this

/-- **Product targets, `g → c² g`** (hypothesis of Lemma 4.1): `B̄_T(q) ≈ B̄_T((0,z)) ⊂ ℝᵏ × Z`
for `g` gives `B̄_{cT}(q) ≈ B̄_{cT}((0,z)) ⊂ ℝᵏ × (Z, c d)` for `c² g`, error `c ε`. -/
theorem exists_ghClose_prod_rescale {k : ℕ} {Z : Type u} [MetricSpace Z] {q : M} {z : Z}
    {T ε : ℝ}
    (h : ∃ f : MetricOf M → WithLp 2 ((𝔼 k) × Z),
      GHClose f (toMetricOf q) (WithLp.toLp 2 (0, z)) T ε) :
    ∃ f : MetricOf (Rescale c M) → WithLp 2 ((𝔼 k) × ScaledMetric c Z),
      GHClose f (toMetricOf (Rescale.toRescale c q))
        (WithLp.toLp 2 (0, ScaledMetric.toScaled c z)) (c * T) (c * ε) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x ↦ prodScale c (f (metricOfUnrescale x)), ?_⟩
  have := hf.scale (c := c) hc.out (φ := metricOfUnrescale) metricOfUnrescale_surjective
    dist_metricOf_rescale (ψ := prodScale c) prodScale_surjective dist_prodScale
    (a := toMetricOf (Rescale.toRescale c q))
  rwa [prodScale_toLp, smul_zero] at this

/-- **Product targets, `c² g → g`** (conclusion of Prop 4.4): `B̄_T(q) ≈ B̄_T((0,y)) ⊂ ℝᵏ × Y`
for `c² g` gives `B̄_{T/c}(q) ≈ B̄_{T/c}((0,y)) ⊂ ℝᵏ × (Y, c⁻¹ d)` for `g`, error `ε / c`. -/
theorem exists_ghClose_prod_unrescale {k : ℕ} {Y : Type u} [MetricSpace Y] {q : M} {y : Y}
    {T ε : ℝ}
    (h : ∃ f : MetricOf (Rescale c M) → WithLp 2 ((𝔼 k) × Y),
      GHClose f (toMetricOf (Rescale.toRescale c q)) (WithLp.toLp 2 (0, y)) T ε) :
    haveI : Fact (0 < c⁻¹) := ⟨inv_pos.2 hc.out⟩
    ∃ f : MetricOf M → WithLp 2 ((𝔼 k) × ScaledMetric c⁻¹ Y),
      GHClose f (toMetricOf q) (WithLp.toLp 2 (0, ScaledMetric.toScaled c⁻¹ y))
        (c⁻¹ * T) (c⁻¹ * ε) := by
  haveI : Fact (0 < c⁻¹) := ⟨inv_pos.2 hc.out⟩
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x ↦ prodScale c⁻¹ (f (metricOfRescale c x)), ?_⟩
  have := hf.scale (c := c⁻¹) (inv_pos.2 hc.out) (φ := metricOfRescale c)
    metricOfRescale_surjective dist_metricOf_unrescale (ψ := prodScale c⁻¹)
    prodScale_surjective dist_prodScale (a := toMetricOf q)
  rwa [prodScale_toLp, smul_zero] at this

/-- **Split balls, `c² g → g`** (conclusion of Lemma 4.1): if `B^{c²g}_r(x)` is `(k,ε)`-split then
`B^g_{r/c}(x)` is `(k,ε)`-split. -/
theorem isSplitBall_of_rescale {k : ℕ} {ε r : ℝ} {x : M}
    (h : IsSplitBall k ε r (Rescale.toRescale c x)) : IsSplitBall k ε (c⁻¹ * r) x := by
  haveI : Fact (0 < c⁻¹) := ⟨inv_pos.2 hc.out⟩
  obtain ⟨Z, _, hZp, hZl, z, f, hf⟩ := h
  refine ⟨ScaledMetric c⁻¹ Z, inferInstance, inferInstance,
    ScaledMetric.isLengthSpace_scaled hZl, ScaledMetric.toScaled c⁻¹ z,
    fun p ↦ prodScale c⁻¹ (f (metricOfRescale c p)), ?_⟩
  have := hf.scale (c := c⁻¹) (inv_pos.2 hc.out) (φ := metricOfRescale c)
    metricOfRescale_surjective dist_metricOf_unrescale (ψ := prodScale c⁻¹)
    prodScale_surjective dist_prodScale (a := toMetricOf x)
  rw [prodScale_toLp, smul_zero, show c⁻¹ * (ε⁻¹ * r) = ε⁻¹ * (c⁻¹ * r) by ring,
    show c⁻¹ * (ε * r) = ε * (c⁻¹ * r) by ring] at this
  exact this

end Transfers

end IntermediateCurvature
