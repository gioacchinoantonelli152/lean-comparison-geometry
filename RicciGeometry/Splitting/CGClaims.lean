module

public import RicciGeometry.Splitting.CGBusemannLaplacian
public import RicciGeometry.Analysis.StrongMaxPrinciple
public import RicciGeometry.Analysis.WeylLemma
public import RicciGeometry.Analysis.WeakLipschitzTest
public import RicciGeometry.Analysis.StrongMaxBarrierAux2
public import RicciGeometry.Cone.AnnulusHessian
public import IntermediateCurvature.Analysis.Prop31Fields
public import IntermediateCurvature.Analysis.ChengYauEstimate

/-!
# Claims 1-4 of the proof of the Cheeger-Gromoll theorem (lecture notes, pp. 66-67)

For a line `γ` on a complete connected `M` with `Ric ≥ 0`, let `b₊ = busemann γ₊`,
`b₋ = busemann γ₋` (`γ₊ t = γ t`, `γ₋ t = γ (-t)`).

* Claim 1: `b₊ + b₋ ≥ 0`, `= 0` on `γ`, and `Δ(b₊ + b₋) ≤ 0` (Theorem 12.12 with `k = 0`);
* Claim 2: the strong maximum principle (Theorem 12.13) gives `b₊ + b₋ ≡ 0`; hence `∫ b₊ Δφ = 0`
  and Weyl's lemma makes `b₊` smooth and harmonic;
* Claim 3: `|∇b₊| ≤ 1` and `|∇b₊| = 1` on `γ`; Bochner gives `Δ|∇b₊|² ≥ 0`;
* Claim 4: the strong maximum principle on `1 - |∇b₊|²` gives `|∇b₊| ≡ 1`.

`cheeger_gromoll_busemann` records the outcome (no measure in the statement).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section CGC

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [CompleteSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] in
/-- `f Δφ` is integrable for continuous `f` and smooth compactly supported `φ`. -/
theorem cgc_integrable_mul_rlap (hμ : IsRiemannianVolume n M μ) {f : M → ℝ} (hf : Continuous f)
    {φ : M → ℝ} (hφ : CMDiff ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun y ↦ f y * rlap (𝔼 n) φ y) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hΔc : Continuous (rlap (𝔼 n) φ) := continuous_rlap (hφ.of_le (by simp))
  have hΔcs : HasCompactSupport (rlap (𝔼 n) φ) :=
    HasCompactSupport.intro hφc.isCompact fun y hy ↦ PDE.rlap_eq_zero_of_notMem_tsupport hy
  exact (hf.mul hΔc).integrable_of_hasCompactSupport (hΔcs.mul_left (f := f))

/-- Theorem 12.12 with `k = 0`: `∫ b_γ Δφ ≤ 0` for `φ ≥ 0`. -/
theorem cgc_integral_busemann_le (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ)
    {γ : ℝ≥0 → M} (hγ : IsGeodesicRay (n := n) γ) {φ : M → ℝ} (hφ : CMDiff ∞ φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, busemann γ x * rlap (𝔼 n) φ x ∂μ ≤ 0 := by
  have h := busemann_laplacian_le (n := n) (k := 0) le_rfl (by simpa using hRic) hμ hγ hφ hφc hφ0
  simpa using h

/-- **Claims 1-4** (pp. 66-67). -/
theorem cgc_claims (hRic : RicciGE n M 0) (hμ : IsRiemannianVolume n M μ) {γ : ℝ → M}
    (hγ : IsGeodesicLine (n := n) γ) :
    (∀ x, busemann (fun t : ℝ≥0 ↦ γ t) x + busemann (fun t : ℝ≥0 ↦ γ (-(t : ℝ))) x = 0) ∧
    CMDiff ∞ (busemann (fun t : ℝ≥0 ↦ γ t)) ∧
    (∀ x, rlap (𝔼 n) (busemann (fun t : ℝ≥0 ↦ γ t)) x = 0) ∧
    ∀ x, ‖rgrad (E := 𝔼 n) (busemann (fun t : ℝ≥0 ↦ γ t)) x‖ = 1 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have hL : IsLine (X := MetricOf M) (fun t ↦ toMetricOf (γ t)) := isGeodesicLine_iff.1 hγ
  set bp : M → ℝ := busemann (fun t : ℝ≥0 ↦ γ t) with hbpdef
  set bm : M → ℝ := busemann (fun t : ℝ≥0 ↦ γ (-(t : ℝ))) with hbmdef
  have hLp : LipschitzWith 1 bp := lipschitzWith_busemann (X := MetricOf M) hL.isRay
  have hLm : LipschitzWith 1 bm := lipschitzWith_busemann (X := MetricOf M) hL.isRay_neg
  have hcp : Continuous bp := hLp.continuous
  have hcm : Continuous bm := hLm.continuous
  have hnonneg : ∀ x, 0 ≤ bp x + bm x := fun x ↦
    busemann_add_busemann_neg_nonneg (X := MetricOf M) hL (toMetricOf x)
  have hline : ∀ s : ℝ, bp (γ s) + bm (γ s) = 0 := fun s ↦
    busemann_add_busemann_neg_line (X := MetricOf M) hL s
  have hlep : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∫ x, bp x * rlap (𝔼 n) φ x ∂μ ≤ 0 := fun φ hφ hφc hφ0 ↦
    cgc_integral_busemann_le hRic hμ hγ.isGeodesicRay_pos hφ hφc hφ0
  have hlem : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∫ x, bm x * rlap (𝔼 n) φ x ∂μ ≤ 0 := fun φ hφ hφc hφ0 ↦
    cgc_integral_busemann_le hRic hμ hγ.isGeodesicRay_neg hφ hφc hφ0
  -- Claims 1 and 2: `b₊ + b₋ = 0`
  have hsum : ∀ x, bp x + bm x = 0 := by
    have hLs : LipschitzWith (1 + 1) (fun x ↦ bp x + bm x) := hLp.add hLm
    refine strong_maximum_principle_lip hμ isOpen_univ isConnected_univ
      (u := fun x ↦ bp x + bm x) hLs.locallyLipschitz.locallyLipschitzOn
      hLs.continuous.continuousOn ?_ (fun x _ ↦ hnonneg x) (mem_univ (γ 0)) (hline 0) |> fun h x ↦
        h x (mem_univ x)
    intro φ hφ hφc _ hφ0
    simp only [add_mul]
    rw [integral_add (cgc_integrable_mul_rlap hμ hcp hφ hφc)
      (cgc_integrable_mul_rlap hμ hcm hφ hφc)]
    exact add_nonpos (hlep φ hφ hφc hφ0) (hlem φ hφ hφc hφ0)
  have hbm : ∀ x, bp x = -bm x := fun x ↦ by linarith [hsum x]
  have hzero : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → ∫ y, bp y * rlap (𝔼 n) φ y ∂μ = 0 := by
    intro φ hφ hφc
    refine integral_mul_rlap_eq_zero_of_two_sided hμ isOpen_univ hLp.locallyLipschitz.locallyLipschitzOn
      (fun ψ hψ hψc _ hψ0 ↦ hlep ψ hψ hψc hψ0) (fun ψ hψ hψc _ hψ0 ↦ ?_) hφ hφc (subset_univ _)
    have : ∫ y, bp y * rlap (𝔼 n) ψ y ∂μ = -∫ y, bm y * rlap (𝔼 n) ψ y ∂μ := by
      rw [← integral_neg]; congr 1; funext y; rw [hbm y]; ring
    rw [this]; exact neg_nonneg.2 (hlem ψ hψ hψc hψ0)
  obtain ⟨hb, hΔ⟩ := weyl_lemma_of_lipschitzWith hμ hLp hzero
  -- Claim 3
  have hmd : ∀ y, MDiffAt bp y := fun y ↦ (hb y).mdifferentiableAt (by simp)
  have hle1 : ∀ x, ‖rgrad (E := 𝔼 n) bp x‖ ≤ 1 := fun x ↦ by
    simpa using norm_rgrad_le_of_lipschitzWith (E := 𝔼 n) hLp x
  have hbγ : ∀ s : ℝ, bp (γ s) = -s := by
    intro s
    rcases le_total 0 s with hs | hs
    · have := busemann_ray (X := MetricOf M) hL.isRay ⟨s, hs⟩
      exact this
    · have h2 : bm (γ (-(-s))) = -(-s) :=
        busemann_ray (X := MetricOf M) hL.isRay_neg ⟨-s, by linarith⟩
      rw [neg_neg] at h2
      linarith [hsum (γ s)]
  have hγ0 : ‖rgrad (E := 𝔼 n) bp (γ 0)‖ = 1 := by
    obtain ⟨v, hv, hexp⟩ := exists_unit_expMap_of_edist_line (n := n) (γ := γ) hγ.2
    have hd := hasDerivAt_comp_expMap_smul (E := 𝔼 n) (p := γ 0) (v := v) (t := 0) (f := bp)
      (hmd _)
    have hfun : (fun s : ℝ ↦ bp (expMap (E := 𝔼 n) (γ 0) (s • v : 𝔼 n))) = fun s ↦ -s := by
      funext s; rw [hexp s, hbγ s]
    rw [hfun] at hd
    have hu := hd.unique (hasDerivAt_neg (0 : ℝ))
    have key : ∀ (y : M) (hy : y = γ 0) (w : TangentSpace 𝓘(ℝ, 𝔼 n) y)
        (hw : w = v), mvfderiv 𝓘(ℝ, 𝔼 n) bp y w = ⟪rgrad (E := 𝔼 n) bp (γ 0), v⟫ := by
      rintro y rfl w rfl
      rw [← inner_rgrad]
    have hin : ⟪rgrad (E := 𝔼 n) bp (γ 0), v⟫ = -1 := by
      rw [← hu]
      symm
      refine key _ (expMap_zero_smul (γ 0) _) _ ?_
      rw [zero_smul]
      exact congrArg (fun L : (𝔼 n) →L[ℝ] (𝔼 n) ↦ L v) (mfderiv_expMap_zero (E := 𝔼 n) (γ 0))
    have h1 := abs_real_inner_le_norm (rgrad (E := 𝔼 n) bp (γ 0)) v
    rw [hin, hv, mul_one] at h1
    simp only [abs_neg, abs_one] at h1
    exact le_antisymm (hle1 _) h1
  -- Claim 4
  have hR : CMDiff ∞ (T% (rgrad (E := 𝔼 n) bp)) := contMDiff_infty.2 (contMDiff_rgrad_nat hb)
  have hQ : CMDiff ∞ (fun z ↦ ⟪rgrad (E := 𝔼 n) bp z, rgrad (E := 𝔼 n) bp z⟫) :=
    fun z ↦ contMDiffAt_inner_two (k := ⊤) (hR z) (hR z)
  set Q : M → ℝ := fun z ↦ ⟪rgrad (E := 𝔼 n) bp z, rgrad (E := 𝔼 n) bp z⟫ with hQdef
  have hw : CMDiff ∞ (fun z ↦ 1 - Q z) := contMDiff_const.sub hQ
  have hQnn : ∀ x, 0 ≤ rlap (𝔼 n) Q x := fun x ↦ by
    have h := two_hsNormSq_le_rlap (κ := 0) (by simpa using hRic) hb (y := x)
      (Eventually.of_forall hΔ)
    have := hsNormSq_nonneg (rhess (𝔼 n) bp x)
    linarith
  have hΔw : ∀ x, rlap (𝔼 n) (fun z ↦ 1 - Q z) x ≤ 0 := fun x ↦ by
    have := rlap_sub_apply (n := n) (f := fun _ : M ↦ (1 : ℝ)) (g := Q) (x := x)
      contMDiffAt_const ((hQ.of_le (by simp)) x)
    rw [this, rlap_const]
    linarith [hQnn x]
  have hwle : ∀ x, 0 ≤ 1 - Q x := fun x ↦ by
    have h := hle1 x
    have : Q x = ‖rgrad (E := 𝔼 n) bp x‖ ^ 2 := real_inner_self_eq_norm_sq _
    have := norm_nonneg (rgrad (E := 𝔼 n) bp x)
    nlinarith
  have hwsup : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ univ →
      (∀ x, 0 ≤ φ x) → ∫ x, (1 - Q x) * rlap (𝔼 n) φ x ∂μ ≤ 0 := by
    intro φ hφ hφc _ hφ0
    have hlipw := locallyLipschitzOn_of_contMDiff (n := n) hw univ
    have e1 := integral_mul_rlap_eq_neg_integral_inner hμ isOpen_univ hlipw hφ hφc (subset_univ _)
    have e2 := integral_mul_rlap (n := n) hμ (f := φ) (h := fun z ↦ 1 - Q z)
      (hφ.of_le (by simp)) (hw.of_le (by simp)) hφc.isCompact
      (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz)
    rw [e1]
    have e3 : ∫ z, ⟪rgrad (E := 𝔼 n) (fun z ↦ 1 - Q z) z, rgrad (E := 𝔼 n) φ z⟫ ∂μ =
        ∫ z, ⟪rgrad (E := 𝔼 n) φ z, rgrad (E := 𝔼 n) (fun z ↦ 1 - Q z) z⟫ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ real_inner_comm _ _)
    rw [e3, ← e2]
    exact integral_nonpos fun z ↦ mul_nonpos_of_nonneg_of_nonpos (hφ0 z) (hΔw z)
  have hQ1 : ∀ x ∈ (univ : Set M), 1 - Q x = 0 :=
    strong_maximum_principle_lip hμ isOpen_univ isConnected_univ
      (locallyLipschitzOn_of_contMDiff (n := n) hw univ) hw.continuous.continuousOn hwsup
      (fun x _ ↦ hwle x) (mem_univ (γ 0)) (by
        have : Q (γ 0) = ‖rgrad (E := 𝔼 n) bp (γ 0)‖ ^ 2 := real_inner_self_eq_norm_sq _
        rw [this, hγ0]; norm_num)
  refine ⟨hsum, hb, hΔ, fun x ↦ ?_⟩
  have h1 : Q x = ‖rgrad (E := 𝔼 n) bp x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have h2 := hQ1 x (mem_univ x)
  have h3 : ‖rgrad (E := 𝔼 n) bp x‖ ^ 2 = 1 := by linarith
  nlinarith [norm_nonneg (rgrad (E := 𝔼 n) bp x)]

end CGC

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Claims 1-4 of the proof of Theorem 12.5** (pp. 66-67; supporting statement).  Let `M` be
complete, connected, with `Ric ≥ 0`, and `γ` a line, `b₊`, `b₋` the Busemann functions of the rays
`t ↦ γ t`, `t ↦ γ (-t)`.  Then `b₊ + b₋ = 0`, `b₊` is smooth, harmonic, and `|∇b₊| = 1`. -/
theorem cheeger_gromoll_busemann [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
    [ConnectedSpace M] (hRic : RicciGE n M 0) {γ : ℝ → M} (hγ : IsGeodesicLine (n := n) γ) :
    (∀ x, busemann (fun t : ℝ≥0 ↦ γ t) x + busemann (fun t : ℝ≥0 ↦ γ (-(t : ℝ))) x = 0) ∧
    CMDiff ∞ (busemann (fun t : ℝ≥0 ↦ γ t)) ∧
    (∀ x, rlap (𝔼 n) (busemann (fun t : ℝ≥0 ↦ γ t)) x = 0) ∧
    ∀ x, ‖rgrad (E := 𝔼 n) (busemann (fun t : ℝ≥0 ↦ γ t)) x‖ = 1 := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  exact cgc_claims hRic hμ hγ

end Main

end RicciGeometry
