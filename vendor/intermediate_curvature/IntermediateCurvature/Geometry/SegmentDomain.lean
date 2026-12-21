module

public import IntermediateCurvature.Geometry.HopfRinowRiemannianComplete

/-!
# The segment domain of the exponential map (BG4)

Let `M` be a complete Riemannian manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional) whose
extended distance is the Riemannian distance. For `p : M`:

* `segDom E p = {v ∈ T_pM | d(p, exp_p v) = ‖v‖}` — the **segment domain** (closed,
  star-shaped; `mem_segDom_iff_forall`: the radial geodesic `t ↦ exp_p(t v)`, `t ∈ [0, 1]`, is then
  minimizing);
* `segInt E p = {v | ∃ s > 1, s • v ∈ segDom E p}` — its **radial interior**: the vectors `t θ`
  (`‖θ‖ = 1`) with `t` strictly less than the cut time of `θ` (`smul_mem_segInt_iff`);
* `cutTime p θ = sup {t ≥ 0 | t θ ∈ segDom E p} ∈ [0, ∞]`, the **cut time** of a unit vector `θ`.

Main results:
* `isClosed_segDom`, `measurableSet_segInt` (`segInt` is a countable union of closed sets);
* `exists_mem_segDom_expMap_eq` (`exp_p (segDom) = M`, from Hopf–Rinow);
* `eqOn_of_isShortestPath` (**rigidity of shortest paths**: two metric shortest paths with the
  same initial segment coincide);
* **`injOn_expMap_segInt`**: `exp_p` is injective on the radial interior `segInt` (a broken
  geodesic through two minimizing segments would be a shortest path, hence unbroken);
* `segDom_diff_segInt_ray`: the radial boundary `segDom \ segInt` meets every open ray from `0` in
  at most one point.

Junk-value note: `expMap` is only meaningful on its domain; under `[CompleteSpace M]` the domain is
all of `T_pM` (`mem_expDomain_of_completeSpace`), and every statement below assumes completeness.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace IntermediateCurvature

/-! ### Extended-real arithmetic -/

/-- If `x ≤ a`, `y ≤ b` and `a + b ≤ x + y`, then `x = a` (for a real `b ≥ 0`). -/
theorem eq_ofReal_of_add_le {x y : ℝ≥0∞} {a b : ℝ} (hb : 0 ≤ b)
    (hx : x ≤ ENNReal.ofReal a) (hy : y ≤ ENNReal.ofReal b)
    (h : ENNReal.ofReal (a + b) ≤ x + y) : x = ENNReal.ofReal a := by
  refine le_antisymm hx ?_
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  have hyt : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
  rw [← ENNReal.ofReal_toReal hxt] at hx h ⊢
  rw [← ENNReal.ofReal_toReal hyt] at hy h
  rw [ENNReal.ofReal_le_ofReal_iff hb] at hy
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at h
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- If `x ≤ a` and `b ≤ x + d`, then `b - a ≤ d`. -/
theorem ofReal_sub_le_of_le_add {x d : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a)
    (hx : x ≤ ENNReal.ofReal a) (h : ENNReal.ofReal b ≤ x + d) : ENNReal.ofReal (b - a) ≤ d := by
  rw [ENNReal.ofReal_sub b ha]
  calc ENNReal.ofReal b - ENNReal.ofReal a ≤ ENNReal.ofReal b - x := tsub_le_tsub_left hx _
    _ ≤ d := tsub_le_iff_left.mpr h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Homogeneity of the Riemannian norm of `T_pM`. -/
lemma tnorm_smul (p : M) (t : ℝ) (v : E) :
    @norm (TangentSpace 𝓘(ℝ, E) p) _ (t • v : E) = |t| * @norm (TangentSpace 𝓘(ℝ, E) p) _ v := by
  have := norm_smul (β := TangentSpace 𝓘(ℝ, E) p) t v
  rw [Real.norm_eq_abs] at this
  exact this

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma tnorm_nonneg (p : M) (v : E) : 0 ≤ @norm (TangentSpace 𝓘(ℝ, E) p) _ v :=
  @norm_nonneg (TangentSpace 𝓘(ℝ, E) p) _ v

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma tnorm_eq_zero (p : M) {v : E} : @norm (TangentSpace 𝓘(ℝ, E) p) _ v = 0 ↔ v = 0 :=
  @norm_eq_zero (TangentSpace 𝓘(ℝ, E) p) _ v

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma continuous_tnorm (p : M) : Continuous fun v : E ↦ @norm (TangentSpace 𝓘(ℝ, E) p) _ v :=
  @continuous_norm (TangentSpace 𝓘(ℝ, E) p) _

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma tnorm_unit_smul (p : M) {θ : E} (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {t : ℝ}
    (ht : 0 ≤ t) : @norm (TangentSpace 𝓘(ℝ, E) p) _ (t • θ : E) = t := by
  rw [tnorm_smul, hθ, mul_one, abs_of_nonneg ht]

lemma expMap_zero_smul (p : M) (v : E) : expMap (E := E) p ((0 : ℝ) • v : E) = p := by
  have h : ((0 : ℝ) • v : E) = 0 := zero_smul ℝ v
  exact (congrArg (expMap (E := E) p) h).trans (expMap_zero p)

/-- Under completeness, `exp_p` is continuous on all of `T_pM ≅ E`. -/
theorem continuous_expMap_fiber [CompleteSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] (p : M) :
    Continuous fun v : E ↦ expMap (E := E) p v := by
  have h := (contMDiffOn_expMap_fiber (E := E) p).continuousOn
  have hu : {v : E | (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M} = univ :=
    eq_univ_of_forall fun v ↦ mem_expDomain_of_completeSpace p v
  rw [hu] at h
  exact continuousOn_univ.mp h

variable [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- Distances along radial geodesics are at most `‖v‖` times the parameter length. -/
theorem edist_expMap_smul_le [CompleteSpace M] (p : M) (v : E) {a b : ℝ} (hab : a ≤ b) :
    edist (expMap (E := E) p (a • v : E)) (expMap (E := E) p (b • v : E)) ≤
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v * (b - a)) := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  exact riemannianEDist_expMap_smul_le hab (by rw [geodesicDomain_eq_univ]; trivial)
    (by rw [geodesicDomain_eq_univ]; trivial)

theorem edist_expMap_le [CompleteSpace M] (p : M) (v : E) :
    edist p (expMap (E := E) p v) ≤ ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v) := by
  have h := edist_expMap_smul_le p v zero_le_one
  rw [expMap_zero_smul, sub_zero, mul_one] at h
  have h1 : ((1 : ℝ) • v : E) = v := one_smul ℝ v
  rwa [h1] at h

/-! ### The segment domain -/

variable (E) in
/-- The **segment domain** of `exp_p`: the tangent vectors `v` with `d(p, exp_p v) = ‖v‖`
(the radial geodesic `t ↦ exp_p(t v)`, `t ∈ [0, 1]`, is minimizing, `mem_segDom_iff_forall`). -/
def segDom (p : M) : Set E :=
  {v | edist p (expMap (E := E) p v) = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v)}

variable (E) in
/-- The **radial interior** of the segment domain: the vectors `v` such that the radial geodesic
is minimizing slightly beyond `v`. -/
def segInt (p : M) : Set E :=
  {v | ∃ s > (1 : ℝ), (s • v : E) ∈ segDom E p}

variable {p : M}

/-- **Minimizing rays.** If `θ` is a unit vector and `T θ ∈ segDom`, then
`d(exp_p(a θ), exp_p(b θ)) = |a - b|` for `a, b ∈ [0, T]`. -/
theorem edist_expMap_smul_of_mem_segDom [CompleteSpace M] {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    edist (expMap (E := E) p (a • θ : E)) (expMap (E := E) p (b • θ : E)) =
      ENNReal.ofReal |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [edist_comm, abs_sub_comm]
    exact this hb ha (le_of_not_ge hab)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  have hT0 : 0 ≤ T := ha.1.trans ha.2
  have h1 := edist_expMap_smul_le p θ hab
  rw [hθ, one_mul] at h1
  have h2 := edist_expMap_smul_le p θ ha.1
  rw [hθ, one_mul, sub_zero, expMap_zero_smul] at h2
  have h3 := edist_expMap_smul_le p θ hb.2
  rw [hθ, one_mul] at h3
  have hTd : edist p (expMap (E := E) p (T • θ : E)) = ENNReal.ofReal T := by
    rw [show edist p (expMap (E := E) p (T • θ : E)) = _ from hT, tnorm_unit_smul p hθ hT0]
  have htri : ENNReal.ofReal T ≤ edist p (expMap (E := E) p (a • θ : E)) +
      edist (expMap (E := E) p (a • θ : E)) (expMap (E := E) p (b • θ : E)) +
      edist (expMap (E := E) p (b • θ : E)) (expMap (E := E) p (T • θ : E)) := by
    rw [← hTd, add_assoc]
    exact (edist_triangle _ _ _).trans (add_le_add le_rfl (edist_triangle _ _ _))
  have hy : edist p (expMap (E := E) p (a • θ : E)) +
      edist (expMap (E := E) p (b • θ : E)) (expMap (E := E) p (T • θ : E)) ≤
      ENNReal.ofReal (a + (T - b)) := by
    rw [ENNReal.ofReal_add ha.1 (sub_nonneg.mpr hb.2)]
    exact add_le_add h2 h3
  refine eq_ofReal_of_add_le (by linarith [ha.1, hb.2]) h1 hy ?_
  calc ENNReal.ofReal (b - a + (a + (T - b))) = ENNReal.ofReal T := by ring_nf
    _ ≤ _ := htri
    _ = _ := by ring

/-- Points of a minimizing ray are at distance `t` from `p`. -/
theorem edist_expMap_smul_eq_of_mem_segDom [CompleteSpace M] {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {T : ℝ} (hT : (T • θ : E) ∈ segDom E p)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    edist p (expMap (E := E) p (t • θ : E)) = ENNReal.ofReal t := by
  have h := edist_expMap_smul_of_mem_segDom hθ hT ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rwa [expMap_zero_smul, zero_sub, abs_neg, abs_of_nonneg ht.1] at h

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
theorem zero_mem_segDom (p : M) : (0 : E) ∈ segDom E p := by
  show edist p (expMap (E := E) p (0 : E)) = _
  have h0 : expMap (E := E) p (0 : E) = p := expMap_zero p
  rw [h0, edist_self]
  exact (ENNReal.ofReal_eq_zero.mpr ((tnorm_eq_zero p).mpr rfl).le).symm

/-- `segDom` is star-shaped with respect to `0`. -/
theorem smul_mem_segDom [CompleteSpace M] {v : E} (hv : v ∈ segDom E p) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (t • v : E) ∈ segDom E p := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [smul_zero]
    exact zero_mem_segDom p
  set c := @norm (TangentSpace 𝓘(ℝ, E) p) _ v with hc
  have hcpos : 0 < c := lt_of_le_of_ne (tnorm_nonneg p v) (Ne.symm ((tnorm_eq_zero p).not.mpr hv0))
  set θ : E := c⁻¹ • v with hθdef
  have hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1 := by
    rw [tnorm_smul, abs_of_pos (inv_pos.mpr hcpos), ← hc, inv_mul_cancel₀ hcpos.ne']
  have hvθ : ∀ s : ℝ, (s • v : E) = (s * c) • θ := fun s ↦ by
    rw [hθdef, smul_smul, mul_assoc, mul_inv_cancel₀ hcpos.ne', mul_one]
  have hT : (c • θ : E) ∈ segDom E p := by
    have := hvθ 1
    rw [one_smul, one_mul] at this
    rwa [← this]
  have h := edist_expMap_smul_eq_of_mem_segDom hθ hT (t := t * c)
    ⟨mul_nonneg ht.1 hcpos.le, by nlinarith [ht.2]⟩
  show edist p (expMap (E := E) p (t • v : E)) = _
  rw [hvθ t, h, tnorm_smul, hθ, mul_one, abs_of_nonneg (mul_nonneg ht.1 hcpos.le)]

/-- **The radial geodesic of a vector of `segDom` is minimizing.** -/
theorem mem_segDom_iff_forall [CompleteSpace M] {v : E} :
    v ∈ segDom E p ↔ ∀ t ∈ Icc (0 : ℝ) 1, edist p (expMap (E := E) p (t • v : E)) =
      ENNReal.ofReal (t * @norm (TangentSpace 𝓘(ℝ, E) p) _ v) := by
  constructor
  · intro hv t ht
    have h := smul_mem_segDom hv ht
    rw [show edist p (expMap (E := E) p (t • v : E)) = _ from h, tnorm_smul, abs_of_nonneg ht.1]
  · intro h
    have := h 1 ⟨zero_le_one, le_rfl⟩
    rw [one_mul] at this
    have h1 : ((1 : ℝ) • v : E) = v := one_smul ℝ v
    rw [h1] at this
    exact this

theorem isClosed_segDom [CompleteSpace M] (p : M) : IsClosed (segDom E p) :=
  isClosed_eq (continuous_const.edist (continuous_expMap_fiber p))
    (ENNReal.continuous_ofReal.comp (continuous_tnorm p))

/-- **`exp_p (segDom) = M`** (Hopf–Rinow): every point is `exp_p v` for some `v ∈ segDom`. -/
theorem exists_mem_segDom_expMap_eq [CompleteSpace M] [ConnectedSpace M] (p q : M) :
    ∃ v ∈ segDom E p, expMap (E := E) p v = q := by
  obtain ⟨v, hv, hd, -⟩ := exists_expMap_eq_edist (E := E) p q
  refine ⟨v, ?_, hv⟩
  show edist p (expMap (E := E) p v) = _
  rw [hv, hd]

/-! ### The radial interior -/

theorem segInt_subset_segDom [CompleteSpace M] : segInt E p ⊆ segDom E p := by
  rintro v ⟨s, hs, hsv⟩
  have h := smul_mem_segDom hsv (t := s⁻¹) ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hs.le⟩
  rwa [smul_smul, inv_mul_cancel₀ (by linarith : s ≠ 0), one_smul] at h

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
theorem zero_mem_segInt (p : M) : (0 : E) ∈ segInt E p :=
  ⟨2, by norm_num, by rw [smul_zero]; exact zero_mem_segDom p⟩

/-- `segInt` is star-shaped with respect to `0`. -/
theorem smul_mem_segInt [CompleteSpace M] {v : E} (hv : v ∈ segInt E p) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (t • v : E) ∈ segInt E p := by
  obtain ⟨s, hs, hsv⟩ := hv
  refine ⟨s, hs, ?_⟩
  rw [smul_comm]
  exact smul_mem_segDom hsv ht

/-- Countable description of `segInt`. -/
theorem segInt_eq_iUnion [CompleteSpace M] (p : M) :
    segInt E p = ⋃ k : ℕ, {v : E | ((1 + 1 / ((k : ℝ) + 1)) • v : E) ∈ segDom E p} := by
  ext v
  simp only [mem_iUnion]
  constructor
  · rintro ⟨s, hs, hsv⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
    refine ⟨k, ?_⟩
    have hk1 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hle : (1 + 1 / ((k : ℝ) + 1)) / s ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
    have h := smul_mem_segDom hsv hle
    rwa [smul_smul, div_mul_cancel₀ _ (by linarith : s ≠ 0)] at h
  · rintro ⟨k, hk⟩
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨1 + 1 / ((k : ℝ) + 1), by linarith, hk⟩

theorem measurableSet_segInt [CompleteSpace M] [MeasurableSpace E] [BorelSpace E] (p : M) :
    MeasurableSet (segInt E p) := by
  rw [segInt_eq_iUnion]
  exact MeasurableSet.iUnion fun k ↦
    ((isClosed_segDom p).preimage (continuous_const_smul _)).measurableSet

theorem measurableSet_segDom [CompleteSpace M] [MeasurableSpace E] [BorelSpace E] (p : M) :
    MeasurableSet (segDom E p) :=
  (isClosed_segDom p).measurableSet

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- **The radial boundary meets every open ray in at most one point**: if `v` and `a • v`
(`a > 0`) both lie in `segDom \ segInt`, then `a = 1`. -/
theorem segDom_diff_segInt_ray [CompleteSpace M] {v : E} (hv : v ∈ segDom E p \ segInt E p)
    {a : ℝ} (ha : 0 < a) (hav : (a • v : E) ∈ segDom E p \ segInt E p) : a = 1 := by
  rcases lt_trichotomy a 1 with h | h | h
  · refine absurd ⟨a⁻¹, one_lt_inv₀ ha |>.mpr h, ?_⟩ hav.2
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    exact hv.1
  · exact h
  · exact absurd ⟨a, h, hav.1⟩ hv.2

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
theorem zero_notMem_segDom_diff_segInt (p : M) : (0 : E) ∉ segDom E p \ segInt E p :=
  fun h ↦ h.2 (zero_mem_segInt p)

/-! ### Rigidity of shortest paths -/

variable (E) in
include E in
/-- **Rigidity of shortest paths**: two metric shortest paths on `[0, D]` that agree on an initial
segment `[0, min δ D]`, `δ > 0`, agree on `[0, D]` (both are radial geodesics from the same point,
and `exp` is injective on a normal ball). -/
theorem eqOn_of_isShortestPath [CompleteSpace M] {σ₁ σ₂ : ℝ → M} {D δ : ℝ} (hD : 0 < D)
    (hδ : 0 < δ)
    (h₁ : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, edist (σ₁ s) (σ₁ t) = ENNReal.ofReal |s - t|)
    (h₂ : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, edist (σ₂ s) (σ₂ t) = ENNReal.ofReal |s - t|)
    (heq : ∀ τ ∈ Icc 0 (min δ D), σ₁ τ = σ₂ τ) : EqOn σ₁ σ₂ (Icc 0 D) := by
  obtain ⟨v₁, hv₁⟩ := exists_expMap_smul_eq_of_edist_eq (E := E) hD h₁
  obtain ⟨v₂, hv₂⟩ := exists_expMap_smul_eq_of_edist_eq (E := E) hD h₂
  have h0 : σ₂ 0 = σ₁ 0 := (heq 0 ⟨le_rfl, le_min hδ.le hD.le⟩).symm
  set x := σ₁ 0 with hx
  have hv₂' : ∀ τ ∈ Icc 0 D, expMap (E := E) x (τ • v₂ : E) = σ₂ τ := by
    intro τ hτ
    have := hv₂ τ hτ
    rw [h0] at this
    exact this
  obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := E) x
  set c := @norm (TangentSpace 𝓘(ℝ, E) x) _ v₁ + @norm (TangentSpace 𝓘(ℝ, E) x) _ v₂ + 1
    with hc
  have hc0 : 0 < c := by
    have := tnorm_nonneg x v₁; have := tnorm_nonneg x v₂; linarith
  set τ := min (min δ D) (r / c) / 2 with hτ
  have hτpos : 0 < τ := by positivity
  have hτle : τ ≤ min δ D := by
    have := min_le_left (min δ D) (r / c); linarith
  have hτc : τ * c < r := by
    have h1 : τ ≤ r / c / 2 := by have := min_le_right (min δ D) (r / c); linarith
    have h2 : r / c / 2 * c < r := by
      rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    calc τ * c ≤ r / c / 2 * c := mul_le_mul_of_nonneg_right h1 hc0.le
      _ < r := h2
  have hτD : τ ∈ Icc 0 D := ⟨hτpos.le, hτle.trans (min_le_right _ _)⟩
  have hmem : ∀ w : E, @norm (TangentSpace 𝓘(ℝ, E) x) _ w < c →
      (τ • w : E) ∈ tangentBall E x r := fun w hw ↦ by
    refine mem_tangentBall_iff_norm.mpr ?_
    have : @norm (TangentSpace 𝓘(ℝ, E) x) _ (τ • w : E) = τ * @norm (TangentSpace 𝓘(ℝ, E) x) _ w := by
      rw [tnorm_smul, abs_of_pos hτpos]
    rw [this]
    calc τ * _ ≤ τ * c := mul_le_mul_of_nonneg_left hw.le hτpos.le
      _ < r := hτc
  have hm₁ := hmem v₁ (by have := tnorm_nonneg x v₂; linarith)
  have hm₂ := hmem v₂ (by have := tnorm_nonneg x v₁; linarith)
  have hinj := he.injOn_expMap hm₁ hm₂ (by
    show expMap (E := E) x (τ • v₁ : E) = expMap (E := E) x (τ • v₂ : E)
    rw [hv₁ τ hτD, hv₂' τ hτD]
    exact heq τ ⟨hτpos.le, hτle⟩)
  have hv : v₁ = v₂ := smul_right_injective E hτpos.ne' hinj
  intro t ht
  rw [← hv₁ t ht, ← hv₂' t ht, hv]

/-! ### Injectivity of `exp_p` on the radial interior -/

/-- **`exp_p` is injective on the radial interior of the segment domain.** If `v₁, v₂ ∈ segInt`
have the same image `q`, then `‖v₁‖ = ‖v₂‖ = d(p, q)`; the broken curve following `v₂` up to `q`
and then continuing along `v₁` beyond `q` is a metric shortest path, hence (rigidity, applied to the
reversed curves) it is the unbroken minimizing geodesic in direction `v₁`, so `v₁ = v₂`. -/
theorem injOn_expMap_segInt [CompleteSpace M] (p : M) :
    InjOn (fun v : E ↦ expMap (E := E) p v) (segInt E p) := by
  intro v₁ h₁ v₂ h₂ heq
  simp only at heq
  have hd₁ : edist p (expMap (E := E) p v₁) = _ := segInt_subset_segDom h₁
  have hd₂ : edist p (expMap (E := E) p v₂) = _ := segInt_subset_segDom h₂
  rw [heq, hd₂] at hd₁
  have hn : @norm (TangentSpace 𝓘(ℝ, E) p) _ v₁ = @norm (TangentSpace 𝓘(ℝ, E) p) _ v₂ :=
    ((ENNReal.ofReal_eq_ofReal_iff (tnorm_nonneg p v₂) (tnorm_nonneg p v₁)).mp hd₁).symm
  set D := @norm (TangentSpace 𝓘(ℝ, E) p) _ v₁ with hD
  rcases (tnorm_nonneg p v₁).lt_or_eq with hDpos | hD0
  swap
  · have e1 : v₁ = 0 := (tnorm_eq_zero p).mp hD0.symm
    have e2 : v₂ = 0 := (tnorm_eq_zero p).mp (hn ▸ hD0.symm)
    rw [e1, e2]
  -- unit directions
  set θ₁ : E := D⁻¹ • v₁ with hθ₁
  set θ₂ : E := D⁻¹ • v₂ with hθ₂
  have hθn : ∀ w : E, @norm (TangentSpace 𝓘(ℝ, E) p) _ w = D →
      @norm (TangentSpace 𝓘(ℝ, E) p) _ (D⁻¹ • w : E) = 1 := fun w hw ↦ by
    rw [tnorm_smul, abs_of_pos (inv_pos.mpr hDpos), hw, inv_mul_cancel₀ hDpos.ne']
  have hu₁ := hθn v₁ rfl
  have hu₂ := hθn v₂ hn.symm
  have hvθ : ∀ w : E, (D • (D⁻¹ • w) : E) = w := fun w ↦ by
    rw [smul_smul, mul_inv_cancel₀ hDpos.ne', one_smul]
  have hv₁θ : v₁ = D • θ₁ := (hvθ v₁).symm
  have hv₂θ : v₂ = D • θ₂ := (hvθ v₂).symm
  obtain ⟨s, hs, hsv⟩ := h₁
  set D' := s * D with hD'
  have hDD' : D < D' := by rw [hD']; nlinarith
  have hT₁ : (D' • θ₁ : E) ∈ segDom E p := by
    rw [hD', ← smul_smul, ← hv₁θ]; exact hsv
  have hT₂ : (D • θ₂ : E) ∈ segDom E p := by rw [← hv₂θ]; exact segInt_subset_segDom h₂
  have hq : expMap (E := E) p (D • θ₁ : E) = expMap (E := E) p (D • θ₂ : E) := by
    rw [← hv₁θ, ← hv₂θ]; exact heq
  -- the broken curve
  set σ : ℝ → M := fun τ ↦ if τ ≤ D then expMap (E := E) p (τ • θ₂ : E)
    else expMap (E := E) p (τ • θ₁ : E) with hσ
  have hσ₂ : ∀ τ, τ ≤ D → σ τ = expMap (E := E) p (τ • θ₂ : E) := fun τ hτ ↦ by
    simp only [hσ, hτ, ↓reduceIte]
  have hσ₁ : ∀ τ, D ≤ τ → σ τ = expMap (E := E) p (τ • θ₁ : E) := fun τ hτ ↦ by
    rcases hτ.lt_or_eq with h | h
    · simp only [hσ, not_le.mpr h, ↓reduceIte]
    · rw [← h, hσ₂ D le_rfl, hq]
  have ray₁ := fun {a b : ℝ} (ha : a ∈ Icc 0 D') (hb : b ∈ Icc 0 D') ↦
    edist_expMap_smul_of_mem_segDom hu₁ hT₁ ha hb
  have ray₂ := fun {a b : ℝ} (ha : a ∈ Icc 0 D) (hb : b ∈ Icc 0 D) ↦
    edist_expMap_smul_of_mem_segDom hu₂ hT₂ ha hb
  have hσsp : ∀ a ∈ Icc 0 D', ∀ b ∈ Icc 0 D', edist (σ a) (σ b) = ENNReal.ofReal |a - b| := by
    intro a ha b hb
    wlog hab : a ≤ b generalizing a b
    · rw [edist_comm, abs_sub_comm]
      exact this b hb a ha (le_of_not_ge hab)
    by_cases hbD : b ≤ D
    · rw [hσ₂ a (hab.trans hbD), hσ₂ b hbD]
      exact ray₂ ⟨ha.1, hab.trans hbD⟩ ⟨ha.1.trans hab, hbD⟩
    by_cases haD : D ≤ a
    · rw [hσ₁ a haD, hσ₁ b (haD.trans hab)]
      exact ray₁ ha hb
    push Not at hbD haD
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hqa : edist (σ a) (σ D) = ENNReal.ofReal (D - a) := by
      rw [hσ₂ a haD.le, hσ₂ D le_rfl, ray₂ ⟨ha.1, haD.le⟩ ⟨hDpos.le, le_rfl⟩,
        abs_sub_comm, abs_of_nonneg (by linarith)]
    have hqb : edist (σ D) (σ b) = ENNReal.ofReal (b - D) := by
      rw [hσ₁ D le_rfl, hσ₁ b hbD.le, ray₁ ⟨hDpos.le, hDD'.le⟩ hb,
        abs_sub_comm, abs_of_nonneg (by linarith)]
    have hpa : edist p (σ a) = ENNReal.ofReal a := by
      rw [hσ₂ a haD.le]
      exact edist_expMap_smul_eq_of_mem_segDom hu₂ hT₂ ⟨ha.1, haD.le⟩
    have hpb : edist p (σ b) = ENNReal.ofReal b := by
      rw [hσ₁ b hbD.le]
      exact edist_expMap_smul_eq_of_mem_segDom hu₁ hT₁ hb
    refine le_antisymm ?_ ?_
    · calc edist (σ a) (σ b) ≤ edist (σ a) (σ D) + edist (σ D) (σ b) := edist_triangle _ _ _
        _ = ENNReal.ofReal (b - a) := by
          rw [hqa, hqb, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          ring_nf
    · refine ofReal_sub_le_of_le_add ha.1 hpa.le ?_
      rw [← hpb]
      exact edist_triangle _ _ _
  -- reversed curves
  have hρsp : ∀ a ∈ Icc 0 D', ∀ b ∈ Icc 0 D',
      edist (expMap (E := E) p ((D' - a) • θ₁ : E)) (expMap (E := E) p ((D' - b) • θ₁ : E)) =
        ENNReal.ofReal |a - b| := by
    intro a ha b hb
    rw [ray₁ ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩]
    congr 1
    rw [show D' - a - (D' - b) = -(a - b) by ring, abs_neg]
  have hσrsp : ∀ a ∈ Icc 0 D', ∀ b ∈ Icc 0 D', edist (σ (D' - a)) (σ (D' - b)) =
      ENNReal.ofReal |a - b| := by
    intro a ha b hb
    rw [hσsp _ ⟨by linarith [ha.2], by linarith [ha.1]⟩ _ ⟨by linarith [hb.2], by linarith [hb.1]⟩]
    congr 1
    rw [show D' - a - (D' - b) = -(a - b) by ring, abs_neg]
  have hagree := eqOn_of_isShortestPath E (hDpos.trans hDD') (sub_pos.mpr hDD') hσrsp hρsp
    (fun τ hτ ↦ hσ₁ _ (by linarith [hτ.2.trans (min_le_left _ _)]))
  have hray : ∀ τ ∈ Icc 0 D, expMap (E := E) p (τ • θ₂ : E) = expMap (E := E) p (τ • θ₁ : E) := by
    intro τ hτ
    have := hagree (show D' - τ ∈ Icc 0 D' from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    simp only [sub_sub_cancel] at this
    rw [← hσ₂ τ hτ.2]
    exact this
  -- injectivity in a normal ball at `p`
  obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := E) p
  set τ := min D (r / 2) with hτ
  have hτpos : 0 < τ := lt_min hDpos (by positivity)
  have hτr : τ < r := (min_le_right _ _).trans_lt (by linarith)
  have hmem : ∀ θ : E, @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1 → (τ • θ : E) ∈ tangentBall E p r :=
    fun θ hθ ↦ mem_tangentBall_iff_norm.mpr (by rw [tnorm_unit_smul p hθ hτpos.le]; exact hτr)
  have hinj := he.injOn_expMap (hmem θ₁ hu₁) (hmem θ₂ hu₂)
    (hray τ ⟨hτpos.le, min_le_left _ _⟩).symm
  have hθ : θ₁ = θ₂ := smul_right_injective E hτpos.ne' hinj
  rw [hv₁θ, hv₂θ, hθ]

/-! ### The cut time -/

/-- The **cut time** of `θ ∈ T_pM`: the supremum of the times `t ≥ 0` up to which the radial
geodesic `s ↦ exp_p(s θ)` is minimizing (`t θ ∈ segDom`), in `[0, ∞]`. -/
def cutTime (p : M) (θ : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 ≤ t ∧ (t • θ : E) ∈ segDom E p), ENNReal.ofReal t

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- **Characterization of the radial interior by the cut time**: for `t > 0`,
`t θ ∈ segInt ↔ t < c(θ)`. -/
theorem smul_mem_segInt_iff [CompleteSpace M] {θ : E} {t : ℝ} (ht : 0 < t) :
    (t • θ : E) ∈ segInt E p ↔ ENNReal.ofReal t < cutTime p θ := by
  constructor
  · rintro ⟨s, hs, hsv⟩
    rw [smul_smul] at hsv
    have hst : 0 < s * t := mul_pos (by linarith) ht
    have h1 : ENNReal.ofReal t < ENNReal.ofReal (s * t) :=
      (ENNReal.ofReal_lt_ofReal_iff hst).mpr (lt_mul_left ht hs)
    have h2 : ENNReal.ofReal (s * t) ≤ cutTime p θ :=
      le_iSup₂ (f := fun (t : ℝ) (_ : 0 ≤ t ∧ (t • θ : E) ∈ segDom E p) ↦ ENNReal.ofReal t)
        (s * t) ⟨hst.le, hsv⟩
    exact h1.trans_le h2
  · intro h
    obtain ⟨t', ht'⟩ := lt_iSup_iff.mp h
    obtain ⟨⟨ht'0, ht'm⟩, hlt⟩ := lt_iSup_iff.mp ht'
    have htt' : t < t' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp hlt
    refine ⟨t' / t, (one_lt_div ht).mpr htt', ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ ht.ne']
    exact ht'm

end IntermediateCurvature
