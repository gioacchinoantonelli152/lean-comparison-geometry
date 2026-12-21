module

public import RicciGeometry.Analysis.Segment
public import RicciGeometry.Analysis.SegmentInequality
public import RicciGeometry.Comparison.ComponentReduction
public import IntermediateCurvature.Splitting.Polarization

/-!
# The local (1,1)-Poincaré inequality (lecture notes, Corollary 14.3, pp. 83–84)

Setting: `M` modelled on `𝔼 n`, `n ≥ 1`, complete, extended distance = Riemannian distance,
`μ` the Riemannian volume (`IsRiemannianVolume`), `Ric ≥ (n − 1)k` written
`RicciGE n M ((n − 1) * k)` (no factor `n − 1` in `RicciGE`), `k ≤ 0`, open balls
`B_r(p) = eball p (ofReal r)`, `|∇u| = ‖rgrad u‖`, `⨍` the average for `μ`. `M` is **not** assumed
connected: the segment inequality is applied on the connected component
of `p`, which contains `B_{2R}(p)`, and transported back.

* `poincareConst n a = 2 · segConst (n − 1) a · 2ⁿ cosh(√(−4a))ⁿ⁻¹` (explicit; evaluated at
  `a = k R²`; at `k = 0` it depends only on `n`);
* `lintegral_lintegral_abs_sub_le`: `∫_B ∫_B |u(x) − u(y)| ≤ segConst · R · 2|B| · ∫_{B_{2R}} |∇u|`
  (`B = B_R(p)`; the first display of the proof on p. 84);
* **`poincare_one_one`** (Corollary 14.3): `⨍_{B_R(p)} |u − ⨍_{B_R(p)} u| ≤ C(n, kR²) R ⨍_{B_{2R}(p)} |∇u|`.

Auxiliary: closed balls of finite radius are compact without connectedness
(`isCompact_closedEBall_of_complete`), gradients and integrals on the component of `p`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset TopologicalSpace

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Euclidean space is locally connected (a shortcut for instance search on the model space). -/
local instance instLocallyConnectedSpaceEuclidean' (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

/-- The explicit constant of Corollary 14.3, as a function of `n` and `a = k R²`:
`C(n, a) = 2 · segConst (n − 1) a · 2ⁿ cosh(√(−4a))ⁿ⁻¹`. -/
def poincareConst (n : ℕ) (a : ℝ) : ℝ :=
  2 * segConst (n - 1) a * (2 ^ n * Real.cosh √(-4 * a) ^ (n - 1))

theorem poincareConst_pos (n : ℕ) (a : ℝ) : 0 < poincareConst n a := by
  unfold poincareConst
  have := segConst_pos (n - 1) a
  have := Real.cosh_pos √(-4 * a)
  positivity

theorem doublingConst_eq (n : ℕ) (k R : ℝ) :
    doublingConst n k R = 2 ^ n * Real.cosh √(-4 * (k * R ^ 2)) ^ (n - 1) := by
  unfold doublingConst
  rw [show -k * (2 * R) ^ 2 = -4 * (k * R ^ 2) by ring]

section Component

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

variable (n) in
include n in
omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- On a complete Riemannian manifold (not necessarily connected), closed balls of finite radius
are compact. -/
theorem isCompact_closedEBall_of_complete [CompleteSpace M] (x : M) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    IsCompact (closedEBall x r) := by
  have h := isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n)
    (⟨x, mem_componentOpens _ x⟩ : componentOpens (𝔼 n) x) hr
  rw [← image_closedEBall_component _ 𝓘(ℝ, 𝔼 n) x hr]
  exact h.image continuous_subtype_val

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- The gradient norm of the restriction to an open subset is the gradient norm on `M`. -/
theorem norm_rgrad_comp_subtypeVal {U : Opens M} {f : M → ℝ} (x : U)
    (hf : MDiffAt f (x : M)) :
    ‖rgrad (E := 𝔼 n) (fun y : U ↦ f y) x‖ = ‖rgrad (E := 𝔼 n) f x‖ := by
  refine le_antisymm (norm_rgrad_le_of_forall (norm_nonneg _) fun w ↦ ?_)
    (norm_rgrad_le_of_forall (norm_nonneg _) fun w ↦ ?_)
  · rw [mvfderiv_comp_subtypeVal x hf, norm_eq x w]
    exact abs_mvfderiv_le_norm_rgrad f (x : M) w
  · have h := abs_mvfderiv_le_norm_rgrad (E := 𝔼 n) (fun y : U ↦ f y) x w
    rwa [mvfderiv_comp_subtypeVal x hf, norm_eq x w] at h

variable [MeasurableSpace M] [BorelSpace M]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Set integrals over a ball of the component of `p` are set integrals over the ball of `M`. -/
theorem setLIntegral_eball_component (μ : Measure M) (p : M) (r : ℝ≥0∞) (g : M → ℝ≥0∞) :
    ∫⁻ x in eball (⟨p, mem_componentOpens _ p⟩ : componentOpens (𝔼 n) p) r, g x
        ∂(μ.comap Subtype.val) =
      ∫⁻ y in eball p r, g y ∂μ := by
  have h := setLIntegral_subtype (μ := μ) (componentOpens (𝔼 n) p).isOpen.measurableSet
    (eball (⟨p, mem_componentOpens _ p⟩ : componentOpens (𝔼 n) p) r) g
  rw [image_eball_component _ 𝓘(ℝ, 𝔼 n)] at h
  exact h

end Component

section Poincare

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- `|∇u|` is continuous for smooth `u`. -/
theorem continuous_norm_rgrad {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) :
    Continuous fun y ↦ ‖rgrad (E := 𝔼 n) u y‖ := by
  have h := (continuousOn_norm_rgrad_sq isOpen_univ hu.contMDiffOn).sqrt
  rw [continuousOn_univ] at h
  refine h.congr fun y ↦ ?_
  exact Real.sqrt_sq (norm_nonneg _)

/-- **The double integral bound** in the proof of Corollary 14.3 (p. 84), connected `M`, model
`𝔼 (m + 1)`: `∫_B ∫_B |u(x) − u(y)| ≤ segConst m (κR²) · R · (|B| + |B|) · ∫_{B_{2R}(p)} |∇u|`. -/
theorem lintegral_lintegral_abs_sub_le_of_connected {m : ℕ} {M : Type u} [EMetricSpace M]
    [ChartedSpace (𝔼 (m + 1)) M] [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, ℝ) ∞ u) (p : M) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in eball p (ENNReal.ofReal R), ∫⁻ y in eball p (ENNReal.ofReal R),
        ENNReal.ofReal |u x - u y| ∂μ ∂μ ≤
      ENNReal.ofReal (segConst m (κ * R ^ 2) * R) *
        (μ (eball p (ENNReal.ofReal R)) + μ (eball p (ENNReal.ofReal R))) *
        ∫⁻ y in eball p (ENNReal.ofReal (2 * R)), ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) u y‖ ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 (m + 1)) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set B := eball p (ENNReal.ofReal R) with hB
  have hseg := segment_inequality_of_continuous_all hμ hκ hRic (continuous_norm_rgrad hu) p hR
    isOpen_eball.measurableSet isOpen_eball.measurableSet subset_rfl subset_rfl
  refine le_trans (le_of_eq ?_) ((setLIntegral_mono' (isOpen_eball.measurableSet.prod
    isOpen_eball.measurableSet) fun z _ ↦
      ofReal_abs_sub_le_segmentIntegral (hu.of_le (by simp)) z.1 z.2).trans hseg)
  have hmeas : Measurable fun z : M × M ↦ ENNReal.ofReal |u z.1 - u z.2| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hu.continuous.measurable.comp measurable_fst).sub
        (hu.continuous.measurable.comp measurable_snd)))
  rw [← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]

/-- **The double integral bound** in the proof of Corollary 14.3 (p. 84), `M` not necessarily
connected: `∫_B ∫_B |u(x) − u(y)| ≤ segConst m (κR²) · R · (|B| + |B|) · ∫_{B_{2R}(p)} |∇u|`. -/
theorem lintegral_lintegral_abs_sub_le {m : ℕ} {M : Type u} [EMetricSpace M]
    [ChartedSpace (𝔼 (m + 1)) M] [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume (m + 1) M μ) {κ : ℝ} (hκ : κ ≤ 0)
    (hRic : RicciGE (m + 1) M (m * κ)) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, ℝ) ∞ u) (p : M) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in eball p (ENNReal.ofReal R), ∫⁻ y in eball p (ENNReal.ofReal R),
        ENNReal.ofReal |u x - u y| ∂μ ∂μ ≤
      ENNReal.ofReal (segConst m (κ * R ^ 2) * R) *
        (μ (eball p (ENNReal.ofReal R)) + μ (eball p (ENNReal.ofReal R))) *
        ∫⁻ y in eball p (ENNReal.ofReal (2 * R)), ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) u y‖ ∂μ := by
  set U := componentOpens (𝔼 (m + 1)) p
  set p' : U := ⟨p, mem_componentOpens _ p⟩
  have h := lintegral_lintegral_abs_sub_le_of_connected (isRiemannianVolume_comap U hμ) hκ
    (ricciGE_restrict U hRic) (u := fun y : U ↦ u y) (hu.comp contMDiff_subtype_val) p' hR
  have hgrad : ∀ y : U, ‖rgrad (E := 𝔼 (m + 1)) (fun y : U ↦ u y) y‖ =
      ‖rgrad (E := 𝔼 (m + 1)) u y‖ := fun y ↦
    norm_rgrad_comp_subtypeVal y ((hu _).mdifferentiableAt (by simp))
  simp_rw [hgrad] at h
  rw [setLIntegral_eball_component μ p _ (fun y ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 (m + 1)) u y‖),
    comap_eball_component _ 𝓘(ℝ, 𝔼 (m + 1))] at h
  have hin : ∀ x : U, ∫⁻ y in eball p' (ENNReal.ofReal R), ENNReal.ofReal |u x - u y|
      ∂(μ.comap Subtype.val) =
      ∫⁻ y in eball p (ENNReal.ofReal R), ENNReal.ofReal |u x - u y| ∂μ := fun x ↦
    setLIntegral_eball_component μ p _ (fun y ↦ ENNReal.ofReal |u x - u y|)
  simp_rw [hin] at h
  rwa [setLIntegral_eball_component μ p _
    (fun x ↦ ∫⁻ y in eball p (ENNReal.ofReal R), ENNReal.ofReal |u x - u y| ∂μ)] at h

/-- **Corollary 14.3 (local (1,1)-Poincaré inequality)** (lecture notes, pp. 83–84). Let `(Mⁿ, g)`,
`n ≥ 1`, be complete with `Ric ≥ (n − 1)k`, `k ≤ 0`, let `μ` be its Riemannian volume, let
`u : M → ℝ` be smooth and `R > 0`. Then for every `p`,
`⨍_{B_R(p)} |u − ⨍_{B_R(p)} u dμ| dμ ≤ C R ⨍_{B_{2R}(p)} |∇u| dμ`, with
`C = poincareConst n (k R²)` depending only on `n` and `k R²` (only on `n` if `k = 0`). -/
theorem poincare_one_one [CompleteSpace M] (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ u) (p : M) {R : ℝ} (hR : 0 < R) :
    ⨍ x in eball p (ENNReal.ofReal R), |u x - ⨍ y in eball p (ENNReal.ofReal R), u y ∂μ| ∂μ ≤
      poincareConst n (k * R ^ 2) * R *
        ⨍ x in eball p (ENNReal.ofReal (2 * R)), ‖rgrad (E := 𝔼 n) u x‖ ∂μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set B := eball p (ENNReal.ofReal R) with hB
  set B₂ := eball p (ENNReal.ofReal (2 * R)) with hB₂
  set S := segConst (n - 1) (k * R ^ 2) with hS
  set D := doublingConst n k R with hD
  have hS0 : 0 < S := segConst_pos _ _
  have hD0 : 0 < D := doublingConst_pos _ _ _
  have hBB₂ : B ⊆ B₂ := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  -- finiteness and integrability on balls
  have hcpt : ∀ r : ℝ, IsCompact (closedEBall p (ENNReal.ofReal r)) := fun r ↦
    isCompact_closedEBall_of_complete n p ENNReal.ofReal_ne_top
  have hfin : ∀ r : ℝ, μ (eball p (ENNReal.ofReal r)) < ⊤ := fun r ↦
    (measure_mono eball_subset_closedEBall).trans_lt (hcpt r).measure_lt_top
  have hintu : IntegrableOn u B μ :=
    (hu.continuous.continuousOn.integrableOn_compact (hcpt R)).mono_set eball_subset_closedEBall
  have hintg : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖) B₂ μ :=
    ((continuous_norm_rgrad hu).continuousOn.integrableOn_compact (hcpt (2 * R))).mono_set
      eball_subset_closedEBall
  set J := ∫ x in B₂, ‖rgrad (E := 𝔼 n) u x‖ ∂μ with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg isOpen_eball.measurableSet fun _ _ ↦ norm_nonneg _
  have hJe : ∫⁻ y in B₂, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u y‖ ∂μ = ENNReal.ofReal J :=
    (ofReal_integral_eq_lintegral_ofReal hintg (Filter.Eventually.of_forall fun _ ↦
      norm_nonneg _)).symm
  -- the double integral bound
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hRic' : RicciGE (m + 1) M (m * k) := by
    have e : (((m + 1 : ℕ) : ℝ) - 1) * k = m * k := by push_cast; ring
    rwa [e] at hRic
  have hdouble := lintegral_lintegral_abs_sub_le hμ hk hRic' hu p hR
  rw [hJe] at hdouble
  simp only [Nat.add_sub_cancel] at hS
  rw [← hS] at hdouble
  -- doubling
  have hdbl := measure_eball_two_mul_le hn hk hRic hμ p hR le_rfl
  rw [← hB, ← hB₂, ← hD] at hdbl
  set a := μ.real B with ha
  set b := μ.real B₂ with hb
  have hab : b ≤ D * a := by
    rw [hb, ha, measureReal_def, measureReal_def]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin R).ne) hdbl
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD0.le] at this
  rcases (measureReal_nonneg : 0 ≤ a).eq_or_lt with ha0 | ha0
  · -- `μ(B) = 0`: the left side vanishes
    have hB0 : μ B = 0 := by
      rw [measureReal_def] at ha0
      exact ((ENNReal.toReal_eq_zero_iff _).1 ha0.symm).resolve_right (hfin R).ne
    rw [setAverage_eq, Measure.restrict_eq_zero.2 hB0, integral_zero_measure, smul_zero]
    have : 0 ≤ ⨍ x in B₂, ‖rgrad (E := 𝔼 (m + 1)) u x‖ ∂μ := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) hJ0
    exact mul_nonneg (mul_nonneg (poincareConst_pos _ _).le hR.le) this
  have hb0 : 0 < b := ha0.trans_le (measureReal_mono hBB₂ (hfin (2 * R)).ne)
  have ha0' : a ≠ 0 := ha0.ne'
  have huc : Continuous u := hu.continuous
  set c := ⨍ y in B, u y ∂μ with hc
  -- pointwise: `|u x − c| ≤ a⁻¹ ∫_B |u x − u y| dy`
  have hpt : ∀ x, ENNReal.ofReal |u x - c| ≤
      ENNReal.ofReal a⁻¹ * ∫⁻ y in B, ENNReal.ofReal |u x - u y| ∂μ := by
    intro x
    have e : u x - c = a⁻¹ * ∫ y in B, (u x - u y) ∂μ := by
      rw [integral_sub (integrableOn_const (hfin R).ne) hintu, setIntegral_const, smul_eq_mul,
        hc, setAverage_eq, smul_eq_mul, ← ha, mul_sub, ← mul_assoc, inv_mul_cancel₀ ha0', one_mul]
    rw [e, ← Real.enorm_eq_ofReal_abs, enorm_mul, Real.enorm_of_nonneg (inv_nonneg.2 ha0.le)]
    gcongr
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    simp only [Real.enorm_eq_ofReal_abs]
  have hL : ∫⁻ x in B, ENNReal.ofReal |u x - c| ∂μ ≤
      ENNReal.ofReal a⁻¹ * (ENNReal.ofReal (S * R) * (μ B + μ B) * ENNReal.ofReal J) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
  have hμB : μ B = ENNReal.ofReal a := by rw [ha, measureReal_def, ENNReal.ofReal_toReal (hfin R).ne]
  rw [hμB, ← ENNReal.ofReal_add ha0.le ha0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hL
  have hLr : ∫ x in B, |u x - c| ∂μ ≤ a⁻¹ * (S * R * (a + a) * J) := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ |u x - c|)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Continuous.aestronglyMeasurable (by fun_prop))]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hL
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← ha, ← hb, ← hJ]
  calc a⁻¹ * ∫ x in B, |u x - c| ∂μ ≤ a⁻¹ * (a⁻¹ * (S * R * (a + a) * J)) := by gcongr
    _ = 2 * S * R * J / a := by field_simp; ring
    _ ≤ 2 * S * R * J / (b / D) := by
        gcongr
        rw [div_le_iff₀ hD0]
        linarith
    _ = poincareConst (m + 1) (k * R ^ 2) * R * (b⁻¹ * J) := by
        have hDe : D = 2 ^ (m + 1) * Real.cosh √(-4 * (k * R ^ 2)) ^ m := by
          rw [hD, doublingConst_eq, Nat.add_sub_cancel]
        rw [poincareConst, Nat.add_sub_cancel, ← hS, ← hDe]
        field_simp
