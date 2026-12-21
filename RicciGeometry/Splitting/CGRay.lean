module

public import RicciGeometry.GromovHausdorff.Ray
public import IntermediateCurvature.Analysis.HessGeodesic
public import IntermediateCurvature.Paper.Split
public import IntermediateCurvature.Geometry.GeodesicReverse

/-!
# Rays and lines on a Riemannian manifold (lecture notes, Definition 12.3, p. 64)

Printed: "A unit-speed geodesic `γ : [0, ∞) → M` is a ray if `d(γ(t), γ(0)) = t` for every
`t ≥ 0`. Together with the unit-speed condition, this implies `d(γ(t), γ(s)) = |t - s|`. A
unit-speed geodesic `γ : ℝ → M` is a line if `d(γ(t), γ(s)) = |t - s|` for all `s, t`."

* `IsGeodesicRay`, `IsGeodesicLine` — the printed notions (unit-speed maximal geodesic of the
  pinned `geodesic`, distance condition through `edist`); `[0, ∞)` is `ℝ≥0` as in `IsRay`.
* `IsGeodesicRay.edist_eq` — the printed remark `d(γ s, γ t) = |s - t|` (complete `M`).
* `isGeodesicRay_iff`, `isGeodesicLine_iff` — on a complete connected `M`, the printed notion is
  the metric reading (`IsRay`, `IsLine` on `MetricOf M`).
* `IsGeodesicLine.isGeodesicRay_pos`, `IsGeodesicLine.isGeodesicRay_neg` — the two halves.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Ray** (Definition 12.3, p. 64): a unit-speed geodesic `γ : [0, ∞) → M` with
`d(γ(t), γ(0)) = t` for every `t ≥ 0`. -/
def IsGeodesicRay (γ : ℝ≥0 → M) : Prop :=
  (∃ v : TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0),
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ v v = 1 ∧
    ∀ t : ℝ≥0, (t : ℝ) ∈ geodesicDomain (γ 0) v ∧ γ t = geodesic (γ 0) v t) ∧
  ∀ t : ℝ≥0, edist (γ t) (γ 0) = ENNReal.ofReal t

/-- **Line** (Definition 12.3, p. 64): a unit-speed geodesic `γ : ℝ → M` with
`d(γ(t), γ(s)) = |t - s|` for all `s, t`. -/
def IsGeodesicLine (γ : ℝ → M) : Prop :=
  (∃ v : TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0),
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ v v = 1 ∧
    ∀ t : ℝ, t ∈ geodesicDomain (γ 0) v ∧ γ t = geodesic (γ 0) v t) ∧
  ∀ s t : ℝ, edist (γ t) (γ s) = ENNReal.ofReal |t - s|

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- A vector has unit inner square iff it has unit norm. -/
theorem cgInner_self_eq_one_iff (p : M) (v : 𝔼 n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v v = 1 ↔
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v = 1 := by
  rw [@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ v]
  exact pow_eq_one_iff_of_nonneg (@norm_nonneg (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ v) two_ne_zero

section Riem

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
/-- Two unit vectors with the same radial exponentials on `(0, δ]` coincide (`exp_p` is injective
on a normal ball). -/
theorem cg_eq_of_expMap_eq {p : M} {θ θ' : 𝔼 n}
    (hθ : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ = 1)
    (hθ' : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ' = 1) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ τ ∈ Ioc 0 δ, expMap (E := 𝔼 n) p (τ • θ : 𝔼 n) = expMap (E := 𝔼 n) p (τ • θ' : 𝔼 n)) :
    θ = θ' := by
  obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := 𝔼 n) p
  set τ := min δ (r / 2) with hτdef
  have hτ : 0 < τ := lt_min hδ (half_pos hr)
  have hmem : ∀ θ : 𝔼 n, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ θ = 1 →
      (τ • θ : 𝔼 n) ∈ tangentBall (𝔼 n) p r := fun θ hθ ↦ by
    refine mem_tangentBall_iff_norm.mpr ?_
    rw [tnorm_unit_smul p hθ hτ.le]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have := he.injOn_expMap (hmem θ hθ) (hmem θ' hθ') (h τ ⟨hτ, min_le_left _ _⟩)
  exact smul_right_injective _ hτ.ne' this

/-- A map `γ : [0, ∞) → M` with `d(γ s, γ t) = |s - t|` is a radial geodesic with a unit
initial vector. -/
theorem exists_unit_expMap_of_edist_ray {γ : ℝ≥0 → M}
    (h : ∀ s t : ℝ≥0, edist (γ s) (γ t) = ENNReal.ofReal |(s : ℝ) - t|) :
    ∃ v : 𝔼 n, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ v = 1 ∧
      ∀ t : ℝ≥0, expMap (E := 𝔼 n) (γ 0) ((t : ℝ) • v : 𝔼 n) = γ t := by
  set g : ℝ → M := fun s ↦ γ s.toNNReal with hgdef
  have hg : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      edist (g s) (g t) = ENNReal.ofReal |s - t| := by
    intro s hs t ht
    simp only [hgdef]
    rw [h, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht]
  have g0 : g 0 = γ 0 := by simp [hgdef]
  have key : ∀ T : ℝ, 0 < T → ∃ θ : 𝔼 n, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ θ = 1 ∧
      ∀ τ ∈ Icc 0 T, expMap (E := 𝔼 n) (γ 0) (τ • θ : 𝔼 n) = g τ := by
    intro T hT
    have hD : (edist (γ 0) (g T)).toReal = T := by
      have := hg 0 le_rfl T hT.le
      rw [g0] at this
      rw [this, zero_sub, abs_neg, abs_of_pos hT, ENNReal.toReal_ofReal hT.le]
    have hseg : IsUnitSegment (γ 0) (g T) g := by
      refine ⟨g0, ?_, ?_⟩
      · rw [hD]
      · rw [hD]
        intro s hs t ht
        exact hg s hs.1 t ht.1
    obtain ⟨θ, hθ, -, hrep⟩ := IsUnitSegment.exists_eq_expMap (E := 𝔼 n) hseg (by rw [hD]; exact hT)
    exact ⟨θ, hθ, fun τ hτ ↦ (hrep τ (by rwa [hD])).symm⟩
  obtain ⟨v, hv, hv1⟩ := key 1 one_pos
  refine ⟨v, hv, fun t ↦ ?_⟩
  obtain ⟨θ, hθ, hθT⟩ := key (max (t : ℝ) 1) (lt_max_of_lt_right one_pos)
  have hvθ : v = θ := cg_eq_of_expMap_eq hv hθ (δ := 1) one_pos fun τ hτ ↦
    (hv1 τ ⟨hτ.1.le, hτ.2⟩).trans
      (hθT τ ⟨hτ.1.le, hτ.2.trans (le_max_right _ _)⟩).symm
  subst hvθ
  rw [hθT t ⟨t.2, le_max_left _ _⟩]
  simp [hgdef]

/-- **Lines are radial geodesics**: a map `γ : ℝ → M` with `d(γ t, γ s) = |t - s|` is a radial
geodesic through `γ 0` with a unit initial vector. -/
theorem exists_unit_expMap_of_edist_line {γ : ℝ → M}
    (h : ∀ s t : ℝ, edist (γ t) (γ s) = ENNReal.ofReal |t - s|) :
    ∃ v : 𝔼 n, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ v = 1 ∧
      ∀ t : ℝ, expMap (E := 𝔼 n) (γ 0) (t • v : 𝔼 n) = γ t := by
  have step : ∀ T : ℝ, 0 < T → ∃ u : 𝔼 n,
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ u = 1 ∧
      ∀ τ : ℝ, -T ≤ τ → geodesic (γ 0) u τ = γ τ := by
    intro T hT
    set ρ : ℝ≥0 → M := fun s ↦ γ ((s : ℝ) - T) with hρdef
    have hρ : ∀ s t : ℝ≥0, edist (ρ s) (ρ t) = ENNReal.ofReal |(s : ℝ) - t| := by
      intro s t
      change edist (γ ((s : ℝ) - T)) (γ ((t : ℝ) - T)) = _
      rw [edist_comm, h, show (t : ℝ) - T - ((s : ℝ) - T) = t - s by ring, abs_sub_comm]
    obtain ⟨θ, hθ, hexp⟩ := exists_unit_expMap_of_edist_ray (n := n) hρ
    have hρ0 : ρ 0 = γ (-T) := by simp [hρdef]
    rw [hρ0] at hθ hexp
    set x := γ (-T) with hx
    have hdom : ∀ s : ℝ, s ∈ geodesicDomain x θ := fun s ↦ mem_geodesicDomain_of_complete x θ s
    have hgeo : ∀ s : ℝ, 0 ≤ s → geodesic x θ s = γ (s - T) := fun s hs ↦
      (expMap_smul (hdom s)).symm.trans (hexp ⟨s, hs⟩)
    set q : TangentBundle 𝓘(ℝ, 𝔼 n) M := ⟨x, θ⟩ with hq
    have hP : (geodesicFlow q T).1 = γ 0 := by
      change geodesic x θ T = γ 0
      rw [hgeo T hT.le, sub_self]
    refine ⟨((geodesicFlow q T).2 : 𝔼 n), ?_, ?_⟩
    · have := tnorm_geodesicFlow (E := 𝔼 n) x θ T
      rw [hθ] at this
      rw [← hP]
      exact this
    · intro τ hτ
      have h1 := geodesic_geodesicFlow (E := 𝔼 n) (q := q) (s := T) (τ := τ) (hdom T)
        (hdom (T + τ))
      have h2 : geodesic q.1 q.2 (T + τ) = γ τ := by
        change geodesic x θ (T + τ) = γ τ
        rw [hgeo (T + τ) (by linarith), add_sub_cancel_left]
      rw [h2] at h1
      rw [← hP]
      exact h1
  obtain ⟨v, hv, hv1⟩ := step 1 one_pos
  refine ⟨v, hv, fun t ↦ ?_⟩
  obtain ⟨u, hu, huT⟩ := step (|t| + 1) (by positivity)
  have huv : v = u := cg_eq_of_expMap_eq hv hu (δ := 1) one_pos fun τ hτ ↦
    ((expMap_smul (mem_geodesicDomain_of_complete (γ 0) v τ)).trans
      ((hv1 τ (by linarith [hτ.1])).trans
        (huT τ (by linarith [hτ.1, abs_nonneg t])).symm)).trans
      (expMap_smul (mem_geodesicDomain_of_complete (γ 0) u τ)).symm
  subst huv
  exact (expMap_smul (mem_geodesicDomain_of_complete (γ 0) v t)).trans
    (huT t (by linarith [neg_abs_le t]))

/-! ### The printed remark and the bridge to the metric reading -/

/-- A function with this distance identity is a ray in the printed sense. -/
theorem isGeodesicRay_of_edist_eq [CompleteSpace M] {γ : ℝ≥0 → M}
    (h : ∀ s t : ℝ≥0, edist (γ s) (γ t) = ENNReal.ofReal |(s : ℝ) - t|) :
    IsGeodesicRay (n := n) γ := by
  obtain ⟨v, hv, hexp⟩ := exists_unit_expMap_of_edist_ray (n := n) h
  refine ⟨⟨v, (cgInner_self_eq_one_iff _ v).2 hv, fun t ↦ ⟨mem_geodesicDomain_of_complete _ v t, ?_⟩⟩,
    fun t ↦ ?_⟩
  · exact (hexp t).symm.trans (expMap_smul (mem_geodesicDomain_of_complete (γ 0) v t))
  · rw [h]; simp

/-- **The printed remark of Definition 12.3**: for a ray, `d(γ s, γ t) = |s - t|`. -/
theorem IsGeodesicRay.edist_eq {γ : ℝ≥0 → M} (h : IsGeodesicRay (n := n) γ) (s t : ℝ≥0) :
    edist (γ s) (γ t) = ENNReal.ofReal |(s : ℝ) - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [edist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
  obtain ⟨⟨v, hv, hg⟩, hd⟩ := h
  have hv' := (cgInner_self_eq_one_iff _ v).1 hv
  have hγ : ∀ t : ℝ≥0, γ t = expMap (E := 𝔼 n) (γ 0) ((t : ℝ) • v : 𝔼 n) := fun t ↦
    (hg t).2.trans (expMap_smul (hg t).1).symm
  have hle : (s : ℝ) ≤ t := by exact_mod_cast hst
  rw [abs_of_nonpos (by linarith)]
  apply le_antisymm
  · rw [hγ s, hγ t]
    have := edist_expMap_smul_le (E := 𝔼 n) (γ 0) v hle
    rw [hv', one_mul] at this
    rwa [neg_sub]
  · rw [neg_sub, edist_comm, ENNReal.ofReal_sub _ s.coe_nonneg]
    have htri : edist (γ t) (γ 0) ≤ edist (γ t) (γ s) + edist (γ s) (γ 0) := edist_triangle _ _ _
    rw [hd t, hd s] at htri
    exact tsub_le_iff_right.2 htri

end Riem

section Bridge

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Bridge (rays)**: on a complete connected `M`, the printed notion of a ray is the metric
reading on `MetricOf M`. -/
theorem isGeodesicRay_iff {γ : ℝ≥0 → M} :
    IsGeodesicRay (n := n) γ ↔ IsRay (X := MetricOf M) (fun t ↦ toMetricOf (γ t)) := by
  refine ⟨fun h s t ↦ ?_, fun h ↦ isGeodesicRay_of_edist_eq fun s t ↦ ?_⟩
  · rw [dist_toMetricOf, h.edist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
  · have := h s t
    rw [dist_toMetricOf] at this
    rw [← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace (γ s) (γ t)), this]

/-- **Bridge (lines)**: on a complete connected `M`, the printed notion of a line is the metric
reading on `MetricOf M`. -/
theorem isGeodesicLine_iff {γ : ℝ → M} :
    IsGeodesicLine (n := n) γ ↔ IsLine (X := MetricOf M) (fun t ↦ toMetricOf (γ t)) := by
  constructor
  · rintro ⟨-, h⟩ s t
    rw [dist_toMetricOf, edist_comm, h, ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm]
  · intro h
    have h' : ∀ s t : ℝ, edist (γ t) (γ s) = ENNReal.ofReal |t - s| := fun s t ↦ by
      have := h t s
      rw [dist_toMetricOf] at this
      rw [← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace (γ t) (γ s)), this]
    obtain ⟨v, hv, hexp⟩ := exists_unit_expMap_of_edist_line (n := n) h'
    exact ⟨⟨v, (cgInner_self_eq_one_iff _ v).2 hv, fun t ↦
      ⟨mem_geodesicDomain_of_complete _ v t,
        (hexp t).symm.trans (expMap_smul (mem_geodesicDomain_of_complete (γ 0) v t))⟩⟩, h'⟩

end Bridge

section Halves

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- The restriction of a line to `[0, ∞)` is a ray. -/
theorem IsGeodesicLine.isGeodesicRay_pos {γ : ℝ → M} (h : IsGeodesicLine (n := n) γ) :
    IsGeodesicRay (n := n) (fun t : ℝ≥0 ↦ γ t) := by
  obtain ⟨⟨v, hv, hg⟩, hd⟩ := h
  refine ⟨⟨v, hv, fun t ↦ hg t⟩, fun t ↦ ?_⟩
  simpa using hd 0 t

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- The reversed restriction of a line to `(-∞, 0]` is a ray. -/
theorem IsGeodesicLine.isGeodesicRay_neg {γ : ℝ → M} (h : IsGeodesicLine (n := n) γ) :
    IsGeodesicRay (n := n) (fun t : ℝ≥0 ↦ γ (-t)) := by
  refine isGeodesicRay_of_edist_eq fun s t ↦ ?_
  rw [h.2 (-(t : ℝ)) (-(s : ℝ)), show -(s : ℝ) - -(t : ℝ) = t - s by ring, abs_sub_comm]

end Halves

end RicciGeometry
