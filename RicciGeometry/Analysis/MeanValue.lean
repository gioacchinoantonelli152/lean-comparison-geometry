module

public import RicciGeometry.Analysis.MeanValueLemma
public import RicciGeometry.Splitting.GradientBound
public import RicciGeometry.Splitting.SpacesToMapsComponent
public import IntermediateCurvature.Analysis.ChengYauPoisson

/-!
# The mean-value inequality for nonnegative subsolutions: `MeanValueSubsolInput` is a theorem

The hypothesis-shaped Prop `RicciGeometry.MeanValueSubsolInput Cmv`
(`RicciGeometry/Splitting/GradientBound.lean`) is proved here for the explicit constant
`mvCmv n = max (mvConst n) 1`:

* **`meanValueSubsolInput`**: `MeanValueSubsolInput mvCmv`, i.e. for every `n`, every complete
  Riemannian `n`-manifold `M` (not necessarily connected) with Riemannian volume `μ`, every `p`,
  `r > 0` with `Ric ≥ −r⁻²`, every `f ≥ 0` of class `C²` on `B_r(p)` with `Δf ≥ −A` there
  (`A ≥ 0`), and `y ∈ B_{r/2}(p)`: `f(y) |B_r(p)| ≤ mvCmv n (∫_{B_r(p)} f + A r² |B_r(p)|)`.

Route (an alternative to the notes' heat-kernel sketch of Remark 16.15): Moser iteration
(`RicciGeometry.le_meanValue_of_subsolution`) applied to `F = η f + A r² + δ` (`η` a smooth cutoff,
`η = 1` on `B̄_{3r/4}(p)`), which is a positive `C²` function on `M` with `ΔF ≥ −λF`,
`λ = A/(A r² + δ)`, on `B_{3r/4}(p)`; then `δ → 0`. The non-connected case is reduced to the
connected component of `p`; dimension `0` is trivial (balls are points) and in
dimension `1` the Ricci tensor vanishes (`ricciGE_zero_of_dim_one`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function TopologicalSpace
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The constant of `meanValueSubsolInput`. -/
def mvCmv (n : ℕ) : ℝ := max (mvConst n) 1

section Restrict

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The Hessian on an open subset is the Hessian on `M` (functions `C²` near the point). -/
theorem rhess_comp_subtypeVal_of_two {U : Opens M} {f : M → ℝ} {W : Set M} (hW : IsOpen W)
    (hf2 : ∀ y ∈ W, CMDiffAt 2 f y) (x : U) (hx : (x : M) ∈ W) :
    rhess (𝔼 n) (fun y : U ↦ f y) x = rhess (𝔼 n) f x := by
  have hev : rgrad (E := 𝔼 n) (fun y : U ↦ f y) =ᶠ[𝓝 x]
      restrictSection U (rgrad (E := 𝔼 n) f) := by
    have : (Subtype.val ⁻¹' W : Set U) ∈ 𝓝 x := (hW.preimage continuous_subtype_val).mem_nhds hx
    filter_upwards [this] with y hy
    exact rgrad_comp_subtypeVal' y ((hf2 y hy).mdifferentiableAt (by simp))
  have hcomp : CMDiffAt 2 (fun y : U ↦ f y) x :=
    (hf2 x hx).comp x (contMDiff_subtype_val x)
  have hX : MDiffAt (T% (rgrad (E := 𝔼 n) (fun y : U ↦ f y))) x := mdifferentiableAt_rgrad hcomp
  have hY : MDiffAt (T% (restrictSection U (rgrad (E := 𝔼 n) f))) x :=
    (mdifferentiableAt_restrict_section_iff _ x).2 (mdifferentiableAt_rgrad (hf2 x hx))
  have h1M : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  ext a
  rw [rhess_apply, cov_congr hX hY hev]
  exact leviCivitaConnection_restrictSection x (mdifferentiableAt_rgrad (hf2 x hx)) a

/-- The Laplacian on an open subset is the Laplacian on `M` (functions `C²` near the point). -/
theorem rlap_comp_subtypeVal_of_two {U : Opens M} {f : M → ℝ} {W : Set M} (hW : IsOpen W)
    (hf2 : ∀ y ∈ W, CMDiffAt 2 f y) (x : U) (hx : (x : M) ∈ W) :
    rlap (𝔼 n) (fun y : U ↦ f y) x = rlap (𝔼 n) f x := by
  rw [rlap_eq_trace_rhess, rlap_eq_trace_rhess, rhess_comp_subtypeVal_of_two hW hf2 x hx]
  rfl

end Restrict

section DimOne

variable {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 1) M] [IsManifold 𝓘(ℝ, 𝔼 1) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 1) ∞ (𝔼 1) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 1) x)]

/-- In dimension one the Ricci curvature vanishes: `Ric ≥ 0`. -/
theorem ricciGE_zero_of_dim_one : RicciGE 1 M 0 := by
  intro x e v
  rw [zero_mul, Fin.sum_univ_one, riemannCurvature_eq_curvTensor, curvTensor_apply]
  have hv : v = ⟪e 0, v⟫ • e 0 := by
    have := e.sum_repr' v
    rw [Fin.sum_univ_one] at this
    exact this.symm
  have hskew := inner_curvVec_skew (E := 𝔼 1) v (e 0) (e 0) (e 0)
  have h0 : ⟪curvVec x v (e 0) (e 0), e 0⟫ = 0 := by linarith
  have e : ⟪curvVec x v (e 0) (e 0), v⟫ = ⟪curvVec x v (e 0) (e 0), ⟪e 0, v⟫ • e 0⟫ := by
    rw [← hv]
  rw [e, real_inner_smul_right, h0, mul_zero]

end DimOne

section Connected

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace M] [ConnectedSpace M]

omit [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] [ConnectedSpace M] in
/-- The normalization `Ric ≥ −r⁻² = (n − 1)k` with `k ≤ 0`, `k r² ≥ −1` (`n ≥ 1`). -/
theorem exists_ricciGE_normalized (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hRic : RicciGE n M (-(1 / r ^ 2))) :
    ∃ k : ℝ, k ≤ 0 ∧ RicciGE n M (((n : ℝ) - 1) * k) ∧ -1 ≤ k * r ^ 2 := by
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    refine ⟨0, le_rfl, ?_, by simp⟩
    simpa using (ricciGE_zero_of_dim_one (M := M))
  · have hn1 : (1 : ℝ) < n := by exact_mod_cast h2
    have hn0 : 0 < (n : ℝ) - 1 := by linarith
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    refine ⟨-1 / (((n : ℝ) - 1) * r ^ 2), ?_, ?_, ?_⟩
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    · convert hRic using 1
      field_simp
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_pos hr hr, hn2]

/-- **The mean-value inequality on a connected manifold** (`n ≥ 1`). -/
theorem meanValue_of_connected (hn : 1 ≤ n) {μ : Measure M} (hμ : IsRiemannianVolume n M μ)
    {p : M} {r : ℝ} (hr : 0 < r) (hRic : RicciGE n M (-(1 / r ^ 2))) {f : M → ℝ} {A : ℝ}
    (hA : 0 ≤ A)
    (hf2 : ∀ y ∈ eball p (ENNReal.ofReal r), ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 f y)
    (hf0 : ∀ y ∈ eball p (ENNReal.ofReal r), 0 ≤ f y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal r), -A ≤ rlap (𝔼 n) f y)
    {y : M} (hy : y ∈ eball p (ENNReal.ofReal (r / 2))) :
    ENNReal.ofReal (f y) * μ (eball p (ENNReal.ofReal r)) ≤
      ENNReal.ofReal (mvCmv n) * (∫⁻ z in eball p (ENNReal.ofReal r), ENNReal.ofReal (f z) ∂μ +
        ENNReal.ofReal (A * r ^ 2) * μ (eball p (ENNReal.ofReal r))) := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨k, hk, hRic', hkr⟩ := exists_ricciGE_normalized hn hr hRic
  set B := eball p (ENNReal.ofReal r) with hB
  have hBfin : μ B ≠ ⊤ := measure_eball_lt_top_of_connected hμ p r
  set V := μ.real B with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_eball_pos hμ p hr).ne' hBfin
  set B₃ := eball p (ENNReal.ofReal (3 * r / 4)) with hB₃
  have hB₃B : B₃ ⊆ B := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hyB₃ : y ∈ B₃ := eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hy
  have hyB : y ∈ B := hB₃B hyB₃
  -- the cutoff
  obtain ⟨η, hηs, hη01, hη1, hηsupp, -, -⟩ :=
    exists_smooth_cutoff_between (E := 𝔼 n) p (a := 3 * r / 4) (b := 7 * r / 8) (by positivity)
      (by linarith)
  have hηB : tsupport η ⊆ B :=
    hηsupp.trans (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)))
  -- `f` on `B₃`
  have hcl : closedEBall p (ENNReal.ofReal (3 * r / 4)) ⊆ B := fun z hz ↦ by
    rw [mem_closedEBall] at hz
    rw [hB, mem_eball]
    exact lt_of_le_of_lt hz (ENNReal.ofReal_lt_ofReal_iff hr |>.2 (by linarith))
  have hfcont : ContinuousOn f (closedEBall p (ENNReal.ofReal (3 * r / 4))) := fun z hz ↦
    (hf2 z (hcl hz)).continuousAt.continuousWithinAt
  have hfint : IntegrableOn f B₃ μ :=
    (hfcont.integrableOn_compact (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p
      ENNReal.ofReal_ne_top)).mono_set eball_subset_closedEBall
  set I₃ := ∫ z in B₃, f z ∂μ with hI₃
  have hI₃0 : 0 ≤ I₃ := setIntegral_nonneg measurableSet_eball fun z hz ↦ hf0 z (hB₃B hz)
  have hC0 := mvConst_nonneg n
  -- the inequality with `δ > 0`
  have hreal : ∀ δ : ℝ, 0 < δ → f y * V ≤ mvConst n * (I₃ + (A * r ^ 2 + δ) * V) := by
    intro δ hδ
    set k₀ := A * r ^ 2 + δ with hk₀d
    have hk₀ : 0 < k₀ := by positivity
    set F : M → ℝ := fun z ↦ η z * f z + k₀ with hFd
    have hηK : ∀ z ∉ B, η z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hz (hηB h)
    have hFs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) 2 F := fun z ↦ by
      by_cases hz : z ∈ B
      · exact (((hηs.of_le (by simp)) z).mul (hf2 z hz)).add contMDiffAt_const
      · have hz' : z ∉ tsupport η := fun h ↦ hz (hηB h)
        have hev : F =ᶠ[𝓝 z] fun _ ↦ k₀ := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hz'] with w hw
          simp [hFd, image_eq_zero_of_notMem_tsupport hw]
        exact contMDiffAt_const.congr_of_eventuallyEq hev
    have hηf : ∀ z, 0 ≤ η z * f z := fun z ↦ by
      by_cases hz : z ∈ B
      · exact mul_nonneg (hη01 z).1 (hf0 z hz)
      · rw [hηK z hz, zero_mul]
    have hFpos : ∀ z, 0 < F z := fun z ↦ by have := hηf z; simp only [hFd]; linarith
    have hFeq : ∀ z ∈ B₃, F =ᶠ[𝓝 z] fun w ↦ f w + k₀ := fun z hz ↦ by
      filter_upwards [isOpen_eball.mem_nhds hz] with w hw
      simp [hFd, hη1 w (eball_subset_closedEBall hw)]
    set lam := A / k₀ with hlamd
    have hlam : 0 ≤ lam := div_nonneg hA hk₀.le
    have hlamr : lam * r ^ 2 ≤ 1 := by
      rw [hlamd, div_mul_eq_mul_div, div_le_one hk₀]; linarith
    have hsub : ∀ z ∈ B₃, -(lam * F z) ≤ rlap (𝔼 n) F z := fun z hz ↦ by
      have hzB : z ∈ B := hB₃B hz
      rw [rlap_congr (g := fun w ↦ f w + k₀) ((hf2 z hzB).add contMDiffAt_const) (hFeq z hz),
        rlap_add_const_of_contMDiffAt k₀ (hf2 z hzB)]
      have hFz : F z = f z + k₀ := (hFeq z hz).eq_of_nhds
      have h2 : A ≤ lam * F z := by
        rw [hFz, hlamd]
        rw [div_mul_eq_mul_div, le_div_iff₀ hk₀]
        nlinarith [hf0 z hzB]
      linarith [hΔ z hzB]
    have hmv := le_meanValue_of_subsolution hn hk hRic' hμ hr hkr hFs hFpos hlam hlamr hsub hy
    have hFy : F y = f y + k₀ := (hFeq y hyB₃).eq_of_nhds
    have hintF : ∫ x in B₃, F x ∂μ ≤ I₃ + k₀ * V := by
      rw [setIntegral_congr_fun measurableSet_eball (fun x hx ↦ (hFeq x hx).eq_of_nhds)]
      show ∫ x in B₃, (f x + k₀) ∂μ ≤ I₃ + k₀ * V
      rw [integral_add hfint (integrableOn_const (ne_top_of_le_ne_top hBfin (measure_mono hB₃B))),
        setIntegral_const, smul_eq_mul]
      have : μ.real B₃ ≤ V := measureReal_mono hB₃B hBfin
      nlinarith
    have h1 : f y + k₀ ≤ mvConst n * ((I₃ + k₀ * V) / V) := by
      rw [← hFy]
      exact hmv.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hintF hV0.le) hC0)
    have h2 : (f y + k₀) * V ≤ mvConst n * (I₃ + k₀ * V) := by
      have := mul_le_mul_of_nonneg_right h1 hV0.le
      rwa [mul_assoc, div_mul_cancel₀ _ hV0.ne'] at this
    nlinarith
  have hreal' : f y * V ≤ mvConst n * (I₃ + A * r ^ 2 * V) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hCV : 0 < (mvConst n + 1) * V := by positivity
    have hC1 : mvConst n + 1 ≠ 0 := by linarith
    have h := hreal (ε / ((mvConst n + 1) * V)) (by positivity)
    have e : mvConst n * (I₃ + (A * r ^ 2 + ε / ((mvConst n + 1) * V)) * V) =
        mvConst n * (I₃ + A * r ^ 2 * V) + mvConst n / (mvConst n + 1) * ε := by
      field_simp
      ring
    have h3 : mvConst n / (mvConst n + 1) * ε ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  -- back to extended reals
  have hI₃e : ENNReal.ofReal I₃ = ∫⁻ z in B₃, ENNReal.ofReal (f z) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfint
      (by filter_upwards [ae_restrict_mem measurableSet_eball] with z hz using hf0 z (hB₃B hz))
  have hμB : μ B = ENNReal.ofReal V := (ENNReal.ofReal_toReal hBfin).symm
  have hCm : mvConst n ≤ mvCmv n := le_max_left _ _
  have hAr : 0 ≤ A * r ^ 2 := by positivity
  calc ENNReal.ofReal (f y) * μ B = ENNReal.ofReal (f y * V) := by
        rw [hμB, ENNReal.ofReal_mul (hf0 y hyB)]
    _ ≤ ENNReal.ofReal (mvConst n * (I₃ + A * r ^ 2 * V)) := ENNReal.ofReal_le_ofReal hreal'
    _ ≤ ENNReal.ofReal (mvCmv n * (I₃ + A * r ^ 2 * V)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCm
          (add_nonneg hI₃0 (mul_nonneg hAr hV0.le)))
    _ = ENNReal.ofReal (mvCmv n) *
          (ENNReal.ofReal I₃ + ENNReal.ofReal (A * r ^ 2) * ENNReal.ofReal V) := by
        rw [ENNReal.ofReal_mul (le_trans hC0 hCm),
          ENNReal.ofReal_add hI₃0 (mul_nonneg hAr hV0.le),
          ENNReal.ofReal_mul hAr]
    _ ≤ ENNReal.ofReal (mvCmv n) * (∫⁻ z in B, ENNReal.ofReal (f z) ∂μ +
          ENNReal.ofReal (A * r ^ 2) * μ B) := by
        rw [hI₃e, hμB]
        gcongr

end Connected

/-- **The mean-value inequality for nonnegative subsolutions** (`MeanValueSubsolInput`) holds with
the constant `mvCmv n`. -/
theorem meanValueSubsolInput : MeanValueSubsolInput.{u} mvCmv := by
  intro n M _ _ _ _ _ _ _ _ _ μ hμ p r hr hRic f A hA hf2 hf0 hΔ y hy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- dimension `0`: balls are points
    have hsingle : ∀ x : M, IsOpen ({x} : Set M) := fun x ↦ by
      have hs : (chartAt (𝔼 0) x).source = {x} := by
        ext z
        constructor
        · intro hz
          exact (chartAt (𝔼 0) x).injOn hz (mem_chart_source (𝔼 0) x)
            (PiLp.ext fun i ↦ i.elim0)
        · rintro rfl; exact mem_chart_source _ _
      rw [← hs]; exact (chartAt (𝔼 0) x).open_source
    have : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.2 hsingle
    have hpt : ∀ z ∈ eball p (ENNReal.ofReal r), z = p := fun z hz ↦ by
      have hne : edist p z ≠ ⊤ := by
        rw [edist_comm]; exact ne_top_of_lt (lt_of_lt_of_le hz le_top)
      have := mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 0)) hne
      rwa [connectedComponent_eq_singleton, mem_singleton_iff] at this
    have hB : eball p (ENNReal.ofReal r) = {p} := by
      ext z
      exact ⟨fun hz ↦ hpt z hz, fun hz ↦ by
        rw [mem_singleton_iff.1 hz]; exact mem_eball_self (ENNReal.ofReal_pos.2 hr)⟩
    have hyp : y = p := hpt y (eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith)) hy)
    rw [hB, hyp, lintegral_singleton]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (mvCmv 0) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    calc ENNReal.ofReal (f p) * μ {p}
        ≤ ENNReal.ofReal (f p) * μ {p} + ENNReal.ofReal (A * r ^ 2) * μ {p} := le_self_add
      _ ≤ ENNReal.ofReal (mvCmv 0) *
            (ENNReal.ofReal (f p) * μ {p} + ENNReal.ofReal (A * r ^ 2) * μ {p}) :=
          le_mul_of_one_le_left zero_le h1
  · -- reduction to the component of `p`
    set U := componentOpens (𝔼 n) p with hU
    set p' : U := ⟨p, mem_componentOpens _ p⟩ with hp'
    have hyU : y ∈ U := by
      have hne : edist p y ≠ ⊤ := by
        rw [edist_comm]; exact ne_top_of_lt (lt_of_lt_of_le hy le_top)
      exact mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 n)) hne
    have hμ' := isRiemannianVolume_comap U hμ
    have hRic' := ricciGE_restrict U hRic
    have hf2' : ∀ z ∈ eball p' (ENNReal.ofReal r),
        ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z : U ↦ f z) z := fun z hz ↦
      (hf2 z.1 hz).comp z ((contMDiff_subtype_val (n := 2)) z)
    have hf0' : ∀ z ∈ eball p' (ENNReal.ofReal r), 0 ≤ (fun z : U ↦ f z) z := fun z hz ↦
      hf0 z.1 hz
    have hΔ' : ∀ z ∈ eball p' (ENNReal.ofReal r), -A ≤ rlap (𝔼 n) (fun z : U ↦ f z) z :=
      fun z hz ↦ by
        rw [rlap_comp_subtypeVal_of_two isOpen_eball hf2 z hz]; exact hΔ z.1 hz
    have h := meanValue_of_connected (M := U) hn hμ' hr hRic' hA hf2' hf0' hΔ'
      (y := ⟨y, hyU⟩) hy
    rwa [comap_eball_component _ 𝓘(ℝ, 𝔼 n),
      setLIntegral_eball_component μ p _ (fun z ↦ ENNReal.ofReal (f z))] at h

end RicciGeometry
