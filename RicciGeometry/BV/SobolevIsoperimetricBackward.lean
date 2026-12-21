module

public import RicciGeometry.Analysis.SobolevDensity
public import RicciGeometry.Analysis.LayerCake
public import RicciGeometry.BV.CoareaLipschitz

/-!
# Exercise 15.11, direction "isoperimetric ⇒ Sobolev"

If `P(E) ≥ C⁻¹ |E|^{(n-1)/n}` for every set `E ⋐ M` of finite perimeter, then
`(∫ |f|^{n/(n-1)})^{(n-1)/n} ≤ C ∫ |∇f|` for all `f ∈ C_c^∞(M)` (`sobolev_of_isoperimetric`).
No curvature and no completeness (only connectedness).

Proof: `g = |f|` is Lipschitz with compact support and `‖∇g‖ ≤ ‖∇f‖`
(`norm_rgrad_abs_le`); for `t > 0` the set `{g > t}` is open with compact closure, so the
hypothesis (in `[0,∞]` form, `ofReal_inv_mul_rpow_le_perimeter`) bounds `μ{g>t}^{1/q}` by
`C P({g>t})`; the layer-cake inequality (`lintegral_ofReal_rpow_le_lintegral_meas_rpow`) and the coarea
inequality (`lintegral_perimeter_levelSets_le`) conclude.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `‖∇|f|‖ ≤ ‖∇f‖` at every point, for continuous `f`. -/
theorem norm_rgrad_abs_le {f : M → ℝ} (hf : Continuous f) (x : M) :
    ‖rgrad (E := 𝔼 n) (fun z ↦ |f z|) x‖ ≤ ‖rgrad (E := 𝔼 n) f x‖ := by
  rcases lt_trichotomy (f x) 0 with h | h | h
  · have hev : (fun z ↦ |f z|) =ᶠ[𝓝 x] fun z ↦ -f z :=
      (hf.continuousAt.eventually (gt_mem_nhds h)).mono fun z hz ↦ abs_of_neg hz
    rw [rgrad_congr hev, rgrad_neg, norm_neg]
  · have hmin : IsLocalMin (fun z ↦ |f z|) x :=
      Filter.Eventually.of_forall fun z ↦ by simp [h]
    rw [rgrad_eq_zero_of_isLocalMin' hmin, norm_zero]
    exact norm_nonneg _
  · have hev : (fun z ↦ |f z|) =ᶠ[𝓝 x] f :=
      (hf.continuousAt.eventually (lt_mem_nhds h)).mono fun z hz ↦ abs_of_pos hz
    rw [rgrad_congr hev]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The isoperimetric hypothesis in `[0,∞]` form, for every measurable `E` with compact closure
(`P(E) = ∞` is trivial). -/
theorem ofReal_inv_mul_rpow_le_perimeter (hμ : IsRiemannianVolume n M μ) {C r : ℝ} (hC : 0 < C)
    (hr0 : 0 ≤ r)
    (hiso : ∀ E : Set M, HasFinitePerimeter n μ E → IsCompact (closure E) →
      C⁻¹ * μ.real E ^ r ≤ (perimeter n μ E).toReal)
    {E : Set M} (hEm : MeasurableSet E) (hEc : IsCompact (closure E)) :
    ENNReal.ofReal C⁻¹ * μ E ^ r ≤ perimeter n μ E := by
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hμE : μ E ≠ ⊤ := ((measure_mono subset_closure).trans_lt hEc.measure_lt_top).ne
  by_cases hP : perimeter n μ E = ⊤
  · rw [hP]; exact le_top
  have hFP : HasFinitePerimeter n μ E :=
    hasFinitePerimeter_iff.2 ⟨hEm, lt_top_iff_ne_top.2 hμE, lt_top_iff_ne_top.2 hP⟩
  have h := hiso E hFP hEc
  have e : μ E ^ r = ENNReal.ofReal (μ.real E ^ r) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hr0, Measure.real,
      ENNReal.ofReal_toReal hμE]
  rw [e, ← ENNReal.ofReal_mul (inv_nonneg.2 hC.le), ← ENNReal.ofReal_toReal hP]
  exact ENNReal.ofReal_le_ofReal h

/-- **Exercise 15.11, "isoperimetric ⇒ Sobolev"** (`C̃ = C⁻¹`). -/
theorem sobolev_of_isoperimetric [ConnectedSpace M] (hn : 2 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {C : ℝ} (hC : 0 < C)
    (hiso : ∀ E : Set M, HasFinitePerimeter n μ E → IsCompact (closure E) →
      C⁻¹ * μ.real E ^ (((n : ℝ) - 1) / n) ≤ (perimeter n μ E).toReal) :
    ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      (∫ x, |f x| ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤
        C * ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ := by
  intro f hf hfc
  classical
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SigmaFinite μ := inferInstance
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq1 : (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hq0 : 0 < (n : ℝ) / ((n : ℝ) - 1) := by linarith
  set q := (n : ℝ) / ((n : ℝ) - 1) with hqd
  set r := ((n : ℝ) - 1) / n with hrd
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr : 1 / q = r := by rw [hqd, hrd, one_div_div]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contMDiff hf hfc
  have hgL : LipschitzWith K (fun x ↦ |f x|) := by
    have := (lipschitzWith_one_norm (E := ℝ)).comp hK
    simpa [Function.comp_def, Real.norm_eq_abs] using this
  have hg_loc : LocallyLipschitzOn univ (fun x ↦ |f x|) :=
    hgL.locallyLipschitz.locallyLipschitzOn
  have hfcont : Continuous f := hf.continuous
  have hgc : Continuous fun x ↦ |f x| := hfcont.abs
  have hgm : Measurable fun x ↦ |f x| := hgc.measurable
  -- the level sets
  have hEo : ∀ t : ℝ, IsOpen {x | t < |f x|} := fun t ↦ isOpen_lt continuous_const hgc
  have hEcl : ∀ t : ℝ, 0 < t → IsCompact (closure {x | t < |f x|}) := fun t ht ↦ by
    refine hfc.of_isClosed_subset isClosed_closure (closure_minimal ?_ (isClosed_tsupport f))
    intro x hx
    refine subset_tsupport f ?_
    rw [Function.mem_support]
    intro h0
    have : t < |f x| := hx
    rw [h0, abs_zero] at this
    linarith
  have hiso' : ∀ t : ℝ, 0 < t → ENNReal.ofReal C⁻¹ * μ {x | t < |f x|} ^ r ≤
      perimeterIn n μ {x | t < |f x|} univ := fun t ht ↦
    ofReal_inv_mul_rpow_le_perimeter hμ hC hr0 hiso (hEo t).measurableSet (hEcl t ht)
  -- layer cake
  have hqcs : HasCompactSupport fun x ↦ |f x| ^ q :=
    hfc.comp_left (g := fun y : ℝ ↦ |y| ^ q) (by simp [Real.zero_rpow hq0.ne'])
  have hq_int : Integrable (fun x ↦ |f x| ^ q) μ :=
    (hgc.rpow_const fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport hqcs
  have hJ0 : 0 ≤ ∫ x, |f x| ^ q ∂μ := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIeq : ∫⁻ x, ENNReal.ofReal |f x| ^ q ∂μ = ENNReal.ofReal (∫ x, |f x| ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hq_int
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  have hIfin : ∫⁻ x, ENNReal.ofReal |f x| ^ q ∂μ ≠ ⊤ := by rw [hIeq]; exact ENNReal.ofReal_ne_top
  have hLC := lintegral_ofReal_rpow_le_lintegral_meas_rpow hq1 hgm hIfin
  rw [hr] at hLC
  -- the gradient of `f`
  have hgcs : HasCompactSupport fun x ↦ ‖rgrad (E := 𝔼 n) f x‖ :=
    HasCompactSupport.intro hfc fun x hx ↦ by
      rw [PDE.rgrad_eq_zero_of_notMem_tsupport hx, norm_zero]
  have hgrad_int : Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) μ :=
    (continuous_norm_rgrad hf).integrable_of_hasCompactSupport hgcs
  have hZ0 : 0 ≤ ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hchain : ENNReal.ofReal C⁻¹ * (∫⁻ x, ENNReal.ofReal |f x| ^ q ∂μ) ^ r ≤
      ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ := by
    calc ENNReal.ofReal C⁻¹ * (∫⁻ x, ENNReal.ofReal |f x| ^ q ∂μ) ^ r
        ≤ ENNReal.ofReal C⁻¹ * ∫⁻ t in Ioi (0 : ℝ), μ {x | t < |f x|} ^ r :=
          mul_le_mul' le_rfl hLC
      _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal C⁻¹ * μ {x | t < |f x|} ^ r :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), perimeterIn n μ {x | t < |f x|} univ :=
          setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hiso' t ht
      _ ≤ ∫⁻ t : ℝ, perimeterIn n μ {x | t < |f x|} univ := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ x in univ, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (fun z ↦ |f z|) x‖ ∂μ :=
          lintegral_perimeter_levelSets_le hμ isOpen_univ hg_loc
      _ ≤ ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) f x‖ ∂μ := by
          rw [Measure.restrict_univ]
          exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (norm_rgrad_abs_le hfcont x)
  rw [hIeq, ← ofReal_integral_eq_lintegral_ofReal hgrad_int
    (Eventually.of_forall fun _ ↦ norm_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg hJ0 hr0, ← ENNReal.ofReal_mul (inv_nonneg.2 hC.le),
    ENNReal.ofReal_le_ofReal_iff hZ0] at hchain
  exact (inv_mul_le_iff₀ hC).1 hchain

end RicciGeometry
