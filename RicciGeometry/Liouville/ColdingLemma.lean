module

public import RicciGeometry.Liouville.Measure
public import RicciGeometry.Liouville.GeodesicFlow
public import IntermediateCurvature.Analysis.HessNormContinuous
public import IntermediateCurvature.Analysis.ChartIntegral
public import IntermediateCurvature.Foundations.RiemannianVolumeCover

/-!
# Lemma 17.4 (Colding 1997), conditional on Liouville's theorem

Lecture notes, Lemma 17.4 (p. 108; proof p. 109). Formal reading: `n ≥ 1`, `|∇²f|` the Hilbert–Schmidt norm (`hessNormE`), lower Lebesgue
integrals, `M` complete, balls `B_r(p) = eball p (ofReal r)`, `SB_r(p) = π⁻¹ B_r(p)`,
`γ_w(s) = exp_{π w}(s w)`, `λ` the Liouville measure (`liouvilleMeasure`).

The proof of the notes uses the invariance of `λ` under the geodesic flow ("we recall that `λ` is
the Liouville measure, which is preserved by the geodesic flow"). This file proves the lemma from
that invariance, stated as the explicit input `LiouvilleInvarianceInput` (theorem-shaped
hypothesis: the results here are **conditional**).

* `sigmaFinite_liouvilleMeasure`: `λ` is σ-finite when `μ` is;
* `lintegral_comp_proj_flow`: under the input, `∫ G(π φ_s w) dλ(w) = ∫_M G dμ` (`n ≥ 1`);
* `lintegral_sphereBall_le`: `∫_{SB_r(p)} |A| dλ ≤ 2ℓ ∫_{B_{r+ℓ}(p)} |∇²f| dμ`;
* **`lemma_17_4_of_invariance`** (printed normalized form, second countable `M`) and
  **`lemma_17_4_of_invariance_of_connected`** (connected `M`, second countability derived).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold IntermediateCurvature Filter
open scoped ENNReal Manifold ContDiff Topology

namespace RicciGeometry

open scoped Liouville

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A connected (extended) metric manifold is second countable. -/
theorem secondCountableTopology_of_connected {n : ℕ} (M : Type*) [EMetricSpace M]
    [ChartedSpace (𝔼 n) M] [ConnectedSpace M] : SecondCountableTopology M := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  exact EMetric.secondCountable_of_sigmaCompact M

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- `λ` is σ-finite when `μ` is (`n ≥ 1`). -/
theorem sigmaFinite_liouvilleMeasure [SecondCountableTopology M] (hn : n ≠ 0) (μ : Measure M)
    [SigmaFinite μ] : SigmaFinite (liouvilleMeasure n μ) :=
  ⟨⟨{ set := fun i ↦ UnitTangentBundle.proj ⁻¹' spanningSets μ i
      set_mem := fun _ ↦ trivial
      finite := fun i ↦ by
        rw [liouvilleMeasure_proj_preimage hn μ (measurableSet_spanningSets μ i)]
        exact measure_spanningSets_lt_top μ i
      spanning := by rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ] }⟩⟩

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

variable (n M) in
/-- **Liouville's theorem** (input): the Liouville measure is invariant under the geodesic flow,
`λ ∘ φ_t⁻¹ = λ` for all `t`. -/
def LiouvilleInvarianceInput [SecondCountableTopology M] (μ : Measure M) : Prop :=
  ∀ t : ℝ, (liouvilleMeasure n μ).map (UnitTangentBundle.flow t) = liouvilleMeasure n μ

/-- Under Liouville invariance, `∫ G(γ_w(s)) dλ(w) = ∫_M G dμ` for measurable `G ≥ 0`
(`n ≥ 1`). -/
theorem lintegral_comp_geodesic_eq [SecondCountableTopology M] (hn : n ≠ 0) {μ : Measure M}
    (hinv : LiouvilleInvarianceInput n M μ) {G : M → ℝ≥0∞} (hG : Measurable G) (s : ℝ) :
    ∫⁻ w, G (w.geodesic s) ∂liouvilleMeasure n μ = ∫⁻ q, G q ∂μ := by
  have hGp : Measurable (fun u : UnitTangentBundle n M ↦ G u.proj) :=
    hG.comp UnitTangentBundle.continuous_proj.measurable
  calc ∫⁻ w, G (w.geodesic s) ∂liouvilleMeasure n μ
      = ∫⁻ w, G (UnitTangentBundle.flow s w).proj ∂liouvilleMeasure n μ := by
        simp_rw [UnitTangentBundle.proj_flow]
    _ = ∫⁻ u, G u.proj ∂(liouvilleMeasure n μ).map (UnitTangentBundle.flow s) :=
        (lintegral_map hGp (UnitTangentBundle.measurable_flow s)).symm
    _ = ∫⁻ u, G u.proj ∂liouvilleMeasure n μ := by rw [hinv s]
    _ = ∫⁻ q, ∫⁻ v, G q ∂fibreSphereMeasure n q ∂μ := lintegral_liouvilleMeasure μ hGp
    _ = ∫⁻ q, G q ∂μ := by
        refine lintegral_congr fun q ↦ ?_
        rw [lintegral_const, fibreSphereMeasure_univ hn, mul_one]

/-- **Core estimate of Lemma 17.4**: `∫_{SB_r(p)} |A| dλ ≤ 2ℓ ∫_{B_{r+ℓ}(p)} |∇²f| dμ`. -/
theorem lintegral_sphereBall_le [SecondCountableTopology M] (hn : n ≠ 0) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (hinv : LiouvilleInvarianceInput n M μ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (p : M) {ℓ r t : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r)
    (ht : t ∈ Icc 0 ℓ) :
    ∫⁻ w in sphereBall n p (ENNReal.ofReal r),
        ENNReal.ofReal |deriv (fun s ↦ f (w.geodesic s)) t -
          (f (w.geodesic ℓ) - f (w.geodesic 0)) / ℓ| ∂liouvilleMeasure n μ ≤
      ENNReal.ofReal (2 * ℓ) *
        ∫⁻ y in eball p (ENNReal.ofReal (r + ℓ)), hessNormE (𝔼 n) f y ∂μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : SigmaFinite (liouvilleMeasure n μ) := sigmaFinite_liouvilleMeasure hn μ
  set H := hessNormE (𝔼 n) f with hH
  have hHc : Continuous H := continuous_hessNormE (hf.of_le (by simp))
  set B := eball p (ENNReal.ofReal (r + ℓ)) with hB
  set G := B.indicator H with hGdef
  have hGm : Measurable G := hHc.measurable.indicator isOpen_eball.measurableSet
  have hSB : MeasurableSet (sphereBall n p (ENNReal.ofReal r)) :=
    UnitTangentBundle.continuous_proj.measurable isOpen_eball.measurableSet
  -- pointwise bound on `SB_r(p)`
  have hpt : ∀ w ∈ sphereBall n p (ENNReal.ofReal r),
      ENNReal.ofReal |deriv (fun s ↦ f (w.geodesic s)) t -
        (f (w.geodesic ℓ) - f (w.geodesic 0)) / ℓ| ≤
      2 * ∫⁻ s in Ioo 0 ℓ, G (w.geodesic s) := by
    intro w hw
    refine (UnitTangentBundle.ofReal_abs_deriv_sub_slope_le_hessNormE hf w hℓ ht).trans ?_
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_) 2
    have hmem : w.geodesic s ∈ B := by
      have h1 : edist w.proj (w.geodesic s) ≤ ENNReal.ofReal s := by
        have h := edist_expMap_le (E := 𝔼 n) w.proj (s • w.val.2 : 𝔼 n)
        refine h.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
        have hw1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) w.proj) _ w.val.2 = 1 := w.norm_val
        exact (tnorm_smul (E := 𝔼 n) w.proj s w.val.2).trans
          (by rw [hw1, mul_one, abs_of_pos hs.1])
      have h2 : edist w.proj p < ENNReal.ofReal r := hw
      show edist (w.geodesic s) p < ENNReal.ofReal (r + ℓ)
      calc edist (w.geodesic s) p ≤ edist (w.geodesic s) w.proj + edist w.proj p :=
            edist_triangle _ _ _
        _ < ENNReal.ofReal s + ENNReal.ofReal r := by
            rw [edist_comm]
            exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
              h1 h2
        _ = ENNReal.ofReal (s + r) := (ENNReal.ofReal_add hs.1.le hr.le).symm
        _ ≤ ENNReal.ofReal (r + ℓ) := ENNReal.ofReal_le_ofReal (by linarith [hs.2])
    rw [hGdef, indicator_of_mem hmem]
  calc ∫⁻ w in sphereBall n p (ENNReal.ofReal r),
        ENNReal.ofReal |deriv (fun s ↦ f (w.geodesic s)) t -
          (f (w.geodesic ℓ) - f (w.geodesic 0)) / ℓ| ∂liouvilleMeasure n μ
      ≤ ∫⁻ w in sphereBall n p (ENNReal.ofReal r),
          2 * (∫⁻ s in Ioo 0 ℓ, G (w.geodesic s)) ∂liouvilleMeasure n μ :=
        setLIntegral_mono' hSB hpt
    _ ≤ ∫⁻ w, 2 * (∫⁻ s in Ioo 0 ℓ, G (w.geodesic s)) ∂liouvilleMeasure n μ :=
        setLIntegral_le_lintegral _ _
    _ = 2 * ∫⁻ w, (∫⁻ s in Ioo 0 ℓ, G (w.geodesic s)) ∂liouvilleMeasure n μ :=
        lintegral_const_mul' _ _ (by simp)
    _ = 2 * ∫⁻ s in Ioo 0 ℓ, (∫⁻ w, G (w.geodesic s) ∂liouvilleMeasure n μ) := by
        have hmeas : AEMeasurable
            (Function.uncurry fun (w : UnitTangentBundle n M) (s : ℝ) ↦ G (w.geodesic s))
            ((liouvilleMeasure n μ).prod (volume.restrict (Ioo 0 ℓ))) :=
          (hGm.comp UnitTangentBundle.continuous_geodesic_uncurry.measurable).aemeasurable
        rw [lintegral_lintegral_swap hmeas]
    _ = 2 * ∫⁻ s in Ioo 0 ℓ, (∫⁻ y in B, H y ∂μ) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [lintegral_comp_geodesic_eq hn hinv hGm s, hGdef,
          lintegral_indicator isOpen_eball.measurableSet]
    _ = ENNReal.ofReal (2 * ℓ) * ∫⁻ y in B, H y ∂μ := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
        ring

/-- **Lemma 17.4 (Colding 1997)**, as printed (normalized form), conditional on Liouville's
theorem (`LiouvilleInvarianceInput`): for `p ∈ M`, `f ∈ C^∞(M)`, `ℓ, r > 0`, `0 ≤ t ≤ ℓ`,
`(1/λ(SB_r(p))) ∫_{SB_r(p)} |(f∘γ_w)′(t) − (f(γ_w ℓ) − f(γ_w 0))/ℓ| dλ(w)
  ≤ (2ℓ/Vol(B_r(p))) ∫_{B_{r+ℓ}(p)} |∇²f| dVol`.
Second countable `M` (part of the standard definition of a manifold). -/
theorem lemma_17_4_of_invariance [SecondCountableTopology M] (hn : n ≠ 0) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (hinv : LiouvilleInvarianceInput n M μ) (p : M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) {ℓ r t : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r)
    (ht : t ∈ Icc 0 ℓ) :
    (liouvilleMeasure n μ (sphereBall n p (ENNReal.ofReal r)))⁻¹ *
        ∫⁻ w in sphereBall n p (ENNReal.ofReal r),
          ENNReal.ofReal |deriv (fun s ↦ f (w.geodesic s)) t -
            (f (w.geodesic ℓ) - f (w.geodesic 0)) / ℓ| ∂liouvilleMeasure n μ ≤
      ENNReal.ofReal (2 * ℓ) / μ (eball p (ENNReal.ofReal r)) *
        ∫⁻ y in eball p (ENNReal.ofReal (r + ℓ)), hessNormE (𝔼 n) f y ∂μ := by
  rw [liouvilleMeasure_sphereBall hn, div_eq_mul_inv, mul_comm (ENNReal.ofReal (2 * ℓ)),
    mul_assoc]
  exact mul_le_mul_right (lintegral_sphereBall_le hn hμ hinv hf p hℓ hr ht) _

/-- **Lemma 17.4**, conditional on Liouville's theorem, for **connected** `M` (second
countability, needed for the Liouville measure, is derived). -/
theorem lemma_17_4_of_invariance_of_connected [ConnectedSpace M] (hn : n ≠ 0) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) :
    letI := secondCountableTopology_of_connected (n := n) M
    LiouvilleInvarianceInput n M μ → ∀ (p : M) {f : M → ℝ}, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f →
      ∀ {ℓ r t : ℝ}, 0 < ℓ → 0 < r → t ∈ Icc 0 ℓ →
      (liouvilleMeasure n μ (sphereBall n p (ENNReal.ofReal r)))⁻¹ *
          ∫⁻ w in sphereBall n p (ENNReal.ofReal r),
            ENNReal.ofReal |deriv (fun s ↦ f (w.geodesic s)) t -
              (f (w.geodesic ℓ) - f (w.geodesic 0)) / ℓ| ∂liouvilleMeasure n μ ≤
        ENNReal.ofReal (2 * ℓ) / μ (eball p (ENNReal.ofReal r)) *
          ∫⁻ y in eball p (ENNReal.ofReal (r + ℓ)), hessNormE (𝔼 n) f y ∂μ := by
  have := secondCountableTopology_of_connected (n := n) M
  intro hinv p f hf ℓ r t hℓ hr ht
  exact lemma_17_4_of_invariance hn hμ hinv p hf hℓ hr ht

end RicciGeometry
