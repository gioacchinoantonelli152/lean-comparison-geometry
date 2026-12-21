module

public import IntermediateCurvature.Conditional.Inputs
public import IntermediateCurvature.Metric.RescaleCurvature
public import IntermediateCurvature.Metric.RescaleGH

/-!
# CONDITIONAL: Proposition 4.4 at every scale from the `r = 1` statement

The paper proves Proposition 4.4 at `r = 1` ("it is enough to prove … `r = 1`"); the conditional
chain consumes it at every scale `r` (`Prop44Input`). This file proves
`prop44Input_of_unit : Prop44InputUnit δc c c₀ C → Prop44Input δc c c₀ C` (same constants) by the
rescaling `g ↦ r⁻²g` of `Metric/Rescale*.lean` (blueprint C.10.2): with `c = r⁻¹`,

* `Ric_g ≥ -δ_c r⁻²` becomes `Ric_{c²g} ≥ -δ_c` (`ricciGE_rescale_iff`);
* the GH hypothesis at radius `δ_c⁻¹ r`, error `δ_c r` becomes radius `δ_c⁻¹`, error `δ_c`
  (`exists_ghClose_euclid_rescale`);
* `cⁿ μ` is the Riemannian volume of `c²g` (`isRiemannianVolume_rescale`);
* the conclusion is pulled back along the identity `M → Rescale c M`: sets by preimage (Borel
  measurability is preserved), balls `B^{c²g}_s = B^g_{rs}`, volumes scale by `cⁿ` (cancelling in
  (i)), scales `t_j ↦ r t_j`, residual spaces `Y_j ↦ (Y_j, r d)` (`exists_ghClose_prod_unrescale`).

`prop44InputUnit_of_prop44Input` is the converse (specialisation to `r = 1`), certifying that
`Prop44InputUnit` is exactly the `r = 1` case of `Prop44Input`.

To keep the kernel from unfolding the instance views of `M` and `Rescale r⁻¹ M` against each other,
the transfers are split into small lemmas (`residualAt_of_rescale`, `ghClose_euclid_unit_of_scale`,
`ricciGE_rescale_unit`, `prop44Concl_of_rescale`).
-/

@[expose] public section

open Set Metric Bundle Manifold MeasureTheory
open scoped ENNReal Manifold ContDiff

noncomputable section

universe u

namespace IntermediateCurvature.Conditional

open Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### The shapes of the statement -/

/-- Clause (iii) of Proposition 4.4 for one cell: a pointed proper geodesic `(Y, y)`, `a ∈ Y` with
`d(y,a) ≥ c₀ t` and `d_GH(B̄_{A t}(q), B̄_{A t}((0,y))) ≤ η t` (weak reading).

The `[ConnectedSpace M]` binder is unused by the body (kept so that the premise definitions stay
unchanged; it only restricts the instances at which the predicate is formed). -/
def ResidualAt (k : ℕ) (A η c0 : ℝ) (M : Type u) [EMetricSpace M] [ConnectedSpace M] (q : M)
    (t : ℝ) : Prop :=
  ∃ (Y : Type u) (_ : MetricSpace Y), ProperSpace Y ∧ IsGeodesicSpace Y ∧
    ∃ y a : Y, c0 * t ≤ dist y a ∧
      ∃ f : MetricOf M → WithLp 2 ((𝔼 k) × Y),
        GHClose f (toMetricOf q) (WithLp.toLp 2 (0, y)) (A * t) (η * t)

/-- The conclusion of `Prop44Input` at scale `r` (constants `cn = c(n)`, `c0 = c₀(n)`,
`Cnk = C(n,k)`).

The `[ConnectedSpace M]` binder is unused by the body (kept so that the premise definitions stay
unchanged; it only restricts the instances at which the predicate is formed). -/
def Prop44Concl (k : ℕ) (A η cn c0 Cnk : ℝ) (M : Type u) [EMetricSpace M] [ConnectedSpace M]
    [MeasurableSpace M] (μ : Measure M) (p : M) (r : ℝ) : Prop :=
  ∃ (N : ℕ) (G : Set M) (q : Fin N → M) (t : Fin N → ℝ) (E : Fin N → Set M),
    1 ≤ N ∧ MeasurableSet G ∧ G ⊆ Metric.eball p (ENNReal.ofReal (r / 4)) ∧
    (∀ j, MeasurableSet (E j)) ∧ Pairwise (Function.onFun Disjoint E) ∧ G = ⋃ j, E j ∧
    ENNReal.ofReal cn * μ (Metric.eball p (ENNReal.ofReal r)) ≤ μ G ∧
    ∑ j, t j ^ k ≤ Cnk * r ^ k ∧
    ∀ j, q j ∈ Metric.eball p (ENNReal.ofReal (r / 4)) ∧ 0 < t j ∧ t j ≤ r ∧
      E j ⊆ Metric.eball (q j) (ENNReal.ofReal (Cnk * t j)) ∧ ResidualAt k A η c0 M (q j) (t j)

/-- The conclusion of `Prop44InputUnit` (scale `1`).

The `[ConnectedSpace M]` binder is unused by the body (kept so that the premise definitions stay
unchanged; it only restricts the instances at which the predicate is formed). -/
def Prop44ConclUnit (k : ℕ) (A η cn c0 Cnk : ℝ) (M : Type u) [EMetricSpace M] [ConnectedSpace M]
    [MeasurableSpace M] (μ : Measure M) (p : M) : Prop :=
  ∃ (N : ℕ) (G : Set M) (q : Fin N → M) (t : Fin N → ℝ) (E : Fin N → Set M),
    1 ≤ N ∧ MeasurableSet G ∧ G ⊆ Metric.eball p (ENNReal.ofReal (1 / 4)) ∧
    (∀ j, MeasurableSet (E j)) ∧ Pairwise (Function.onFun Disjoint E) ∧ G = ⋃ j, E j ∧
    ENNReal.ofReal cn * μ (Metric.eball p 1) ≤ μ G ∧
    ∑ j, t j ^ k ≤ Cnk ∧
    ∀ j, q j ∈ Metric.eball p (ENNReal.ofReal (1 / 4)) ∧ 0 < t j ∧ t j ≤ 1 ∧
      E j ⊆ Metric.eball (q j) (ENNReal.ofReal (Cnk * t j)) ∧ ResidualAt k A η c0 M (q j) (t j)

/-- The geometric part of `Prop44InputUnit` for fixed `n, k, A, η` (`δ = δ_c(n,k,A,η)`). -/
def Prop44UnitStatement (n k : ℕ) (A η δ cn c0 Cnk : ℝ) : Prop :=
  ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    [CompleteSpace M],
    ∀ μ : Measure M, IsRiemannianVolume n M μ →
    ∀ p : M, RicciGE n M (-δ) →
    (∃ f : MetricOf M → 𝔼 k, GHClose f (toMetricOf p) 0 δ⁻¹ δ) →
    Prop44ConclUnit k A η cn c0 Cnk M μ p

/-! ### Metric transfers (no manifold structure involved) -/

section Metric

variable {M : Type u} [EMetricSpace M] [ConnectedSpace M] {r : ℝ}

omit [ConnectedSpace M] in
/-- Balls: `B^{r⁻²g}_s(p) = B^g_{r s}(p)`. -/
theorem preimage_eball_rescale_inv (hr : 0 < r) [Fact (0 < r⁻¹)] (p : M) (s : ℝ) :
    toRescale r⁻¹ ⁻¹' Metric.eball (toRescale r⁻¹ p) (ENNReal.ofReal s) =
      Metric.eball p (ENNReal.ofReal (r * s)) := by
  have h := toRescale_preimage_eball_ofReal (c := r⁻¹) p (r * s)
  rwa [inv_mul_cancel_left₀ hr.ne'] at h

/-- Residual spaces: clause (iii) for `r⁻²g` at scale `t` gives clause (iii) for `g` at scale
`r t`, with `Y ↦ (Y, r d)`. -/
theorem residualAt_of_rescale (hr : 0 < r) [Fact (0 < r⁻¹)] {k : ℕ} {A η c0 : ℝ} {q : M} {t : ℝ}
    (h : ResidualAt k A η c0 (Rescale r⁻¹ M) (toRescale r⁻¹ q) t) :
    ResidualAt k A η c0 M q (r * t) := by
  obtain ⟨Y, _, hYp, hYg, y, a, hya, f, hf⟩ := h
  have : Fact (0 < (r⁻¹)⁻¹) := ⟨inv_pos.2 (inv_pos.2 hr)⟩
  obtain ⟨g, hg⟩ := exists_ghClose_prod_unrescale (c := r⁻¹) (q := q) ⟨f, hf⟩
  have e1 : (r⁻¹)⁻¹ * (A * t) = A * (r * t) := by rw [inv_inv]; ring
  have e2 : (r⁻¹)⁻¹ * (η * t) = η * (r * t) := by rw [inv_inv]; ring
  rw [e1, e2] at hg
  refine ⟨ScaledMetric (r⁻¹)⁻¹ Y, inferInstance, inferInstance,
    ScaledMetric.isGeodesicSpace_scaled hYg, ScaledMetric.toScaled _ y,
    ScaledMetric.toScaled _ a, ?_, g, hg⟩
  rw [ScaledMetric.dist_toScaled, inv_inv]
  calc c0 * (r * t) = r * (c0 * t) := by ring
    _ ≤ r * dist y a := mul_le_mul_of_nonneg_left hya hr.le

/-- The GH hypothesis at scale `r` becomes the GH hypothesis at scale `1` for `r⁻²g`. -/
theorem ghClose_euclid_unit_of_scale (hr : 0 < r) [Fact (0 < r⁻¹)] {k : ℕ} {δ : ℝ} {p : M}
    (h : ∃ f : MetricOf M → 𝔼 k, GHClose f (toMetricOf p) 0 (δ⁻¹ * r) (δ * r)) :
    ∃ f : MetricOf (Rescale r⁻¹ M) → 𝔼 k,
      GHClose f (toMetricOf (toRescale r⁻¹ p)) 0 δ⁻¹ δ := by
  have h' := exists_ghClose_euclid_rescale (c := r⁻¹) h
  rwa [mul_comm δ⁻¹ r, mul_comm δ r, inv_mul_cancel_left₀ hr.ne',
    inv_mul_cancel_left₀ hr.ne'] at h'

end Metric

/-! ### Curvature and volume transfers -/

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {r : ℝ}

/-- `Ric_g ≥ -δ r⁻²` gives `Ric_{r⁻²g} ≥ -δ`. -/
theorem ricciGE_rescale_unit (hr : 0 < r) [Fact (0 < r⁻¹)] {δ : ℝ}
    (h : RicciGE n M (-(δ / r ^ 2))) : RicciGE n (Rescale r⁻¹ M) (-δ) := by
  have h' := (ricciGE_rescale_iff (c := r⁻¹) (-(δ / r ^ 2))).2 h
  have e : -(δ / r ^ 2) / r⁻¹ ^ 2 = -δ := by field_simp
  rwa [e] at h'

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- **Pull-back of the conclusion**: the `r = 1` conclusion for `(Rescale r⁻¹ M, r⁻ⁿ μ, p)` gives
the scale-`r` conclusion for `(M, μ, p)`. -/
theorem prop44Concl_of_rescale (hr : 0 < r) [Fact (0 < r⁻¹)] {k : ℕ} {A η cn c0 Cnk : ℝ}
    {μ : Measure M} {p : M}
    (h : Prop44ConclUnit k A η cn c0 Cnk (Rescale r⁻¹ M) (rescaleMeasure n r⁻¹ μ)
      (toRescale r⁻¹ p)) :
    Prop44Concl k A η cn c0 Cnk M μ p r := by
  obtain ⟨N, G, q, t, E, hN, hG, hGp, hE, hdisj, hGE, hvol, hsum, hj⟩ := h
  have hr4 : r / 4 = r * (1 / 4) := by ring
  refine ⟨N, toRescale r⁻¹ ⁻¹' G, fun j ↦ ofRescale (q j), fun j ↦ r * t j,
    fun j ↦ toRescale r⁻¹ ⁻¹' E j, hN, measurable_toRescale hG, ?_,
    fun j ↦ measurable_toRescale (hE j), fun i j hij ↦ (hdisj hij).preimage _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hr4, ← preimage_eball_rescale_inv hr]
    exact hGp hx
  · rw [hGE, preimage_iUnion]
  · have hB : rescaleMeasure n r⁻¹ μ (Metric.eball (toRescale r⁻¹ p) 1) =
        ENNReal.ofReal (r⁻¹ ^ n) * μ (Metric.eball p (ENNReal.ofReal r)) := by
      have h' := rescaleMeasure_eball (n := n) (c := r⁻¹) μ p r
      rwa [inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one] at h'
    rw [hB, rescaleMeasure_apply (n := n) (c := r⁻¹) μ hG, mul_left_comm] at hvol
    exact (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.2 (pow_pos (inv_pos.2 hr) n)).ne' ENNReal.ofReal_ne_top).1 hvol
  · simp_rw [mul_pow]
    rw [← Finset.mul_sum, mul_comm Cnk]
    exact mul_le_mul_of_nonneg_left hsum (pow_nonneg hr.le k)
  · intro j
    obtain ⟨hq, ht, ht1, hEq, hY⟩ := hj j
    refine ⟨?_, mul_pos hr ht, mul_le_of_le_one_right hr.le ht1, ?_,
      residualAt_of_rescale hr (q := ofRescale (q j)) hY⟩
    · rw [hr4, ← preimage_eball_rescale_inv hr]
      exact hq
    · intro x hx
      have hx' := hEq (mem_preimage.1 hx)
      rw [show Cnk * (r * t j) = r * (Cnk * t j) by ring, ← preimage_eball_rescale_inv hr]
      exact hx'

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **One scale step**: the `r = 1` statement, applied to `(Rescale r⁻¹ M, r⁻ⁿ μ)`, gives the
scale-`r` conclusion on `M`. -/
theorem prop44Concl_of_unitStatement {k : ℕ} {A η δ cn c0 Cnk : ℝ}
    (h : Prop44UnitStatement.{u} n k A η δ cn c0 Cnk) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) (hr : 0 < r) (hRic : RicciGE n M (-(δ / r ^ 2)))
    (hGH : ∃ f : MetricOf M → 𝔼 k, GHClose f (toMetricOf p) 0 (δ⁻¹ * r) (δ * r)) :
    Prop44Concl k A η cn c0 Cnk M μ p r := by
  have : Fact (0 < r⁻¹) := ⟨inv_pos.2 hr⟩
  exact prop44Concl_of_rescale hr (h (Rescale r⁻¹ M) (rescaleMeasure n r⁻¹ μ)
    (isRiemannianVolume_rescale hμ) (toRescale r⁻¹ p) (ricciGE_rescale_unit hr hRic)
    (ghClose_euclid_unit_of_scale hr hGH))

end Manifold

/-! ### Proposition 4.4: `r = 1` suffices -/

/-- CONDITIONAL (reduction). **Proposition 4.4 at every scale from the paper's `r = 1`
statement**, with the same constants (the paper's "it is enough to prove … `r = 1`"). -/
theorem prop44Input_of_unit {δc : ℕ → ℕ → ℝ → ℝ → ℝ} {c c₀ : ℕ → ℝ} {C : ℕ → ℕ → ℝ}
    (h : Prop44InputUnit.{u} δc c c₀ C) : Prop44Input.{u} δc c c₀ C := by
  intro n k hn hkn A η hA hη hη1
  obtain ⟨h1, h2, h3, h4, h5, hM⟩ := h n k hn hkn A η hA hη hη1
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hμ p r hr hRic hGH
  exact prop44Concl_of_unitStatement (A := A) (η := η) (cn := c n) (c0 := c₀ n) (Cnk := C n k)
    hM hμ p hr hRic hGH

/-- The converse: `Prop44Input` specialised to `r = 1` is `Prop44InputUnit` (certifies that the
latter is exactly the `r = 1` case). -/
theorem prop44InputUnit_of_prop44Input {δc : ℕ → ℕ → ℝ → ℝ → ℝ} {c c₀ : ℕ → ℝ}
    {C : ℕ → ℕ → ℝ} (h : Prop44Input.{u} δc c c₀ C) : Prop44InputUnit.{u} δc c c₀ C := by
  intro n k hn hkn A η hA hη hη1
  obtain ⟨h1, h2, h3, h4, h5, hM⟩ := h n k hn hkn A η hA hη hη1
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ μ hμ p hRic hGH
  have h' : Prop44Concl k A η (c n) (c₀ n) (C n k) M μ p 1 :=
    hM M μ hμ p 1 one_pos (by rwa [one_pow, div_one]) (by rwa [mul_one, mul_one])
  show Prop44ConclUnit k A η (c n) (c₀ n) (C n k) M μ p
  unfold Prop44Concl at h'
  unfold Prop44ConclUnit
  simpa only [ENNReal.ofReal_one, one_pow, mul_one] using h'

end IntermediateCurvature.Conditional
