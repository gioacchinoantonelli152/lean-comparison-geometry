module

public import RicciGeometry.Cone.AnnulusDirichlet
public import IntermediateCurvature.Analysis.BochnerPointwise
public import IntermediateCurvature.Analysis.Green
public import IntermediateCurvature.Analysis.HessNormContinuous
public import IntermediateCurvature.PDE.Poisson4
public import IntermediateCurvature.Splitting.Polarization

/-!
# The Hessian estimate (a) of Proposition 18.8

Lecture notes, proof of Proposition 18.8, p. 125–126 ("Let us finish with (a)"): using `Δh = 2n`,

  `Δ(|∇h|² − 4h) = 2|∇²h|² + 2 Ric(∇h, ∇h) − 8n ≥ 2|∇²h − 2g|² − 2(n − 1)δ|∇h|²`,

hence `|∇²h − 2g|² ≤ (n − 1)δ|∇h|² + ½ Δ(|∇h|² − 4h)`; multiplying by a cutoff `φ` and
integrating by parts twice, `∫ φ|∇²h − 2g|² ≤ (n − 1)δ ∫ φ|∇h|² + ½ ∫ Δφ (|∇h|² − 4h)`.

`|∇²h − 2g|` is the Hilbert–Schmidt norm of the endomorphism `Hess h − 2 id`;
the pointwise algebra `|A − 2 id|²_HS = |A|²_HS − 4 tr A + 4n` gives `|∇²h|² − 4n` when `Δh = 2n`.
The cutoff (left in the notes "as an exercise: show it exists") is the difference `φ₁ − φ₂` of two
Cheeger–Colding good cutoffs (`IntermediateCurvature.exists_good_cutoff`, ratio 4), equal to `1` on
`{ε ≤ d_p ≤ 1}` and supported in `{ε/4 ≤ d_p ≤ 4}`.

`h` is only smooth on an open set `O`; it is replaced near the support of `φ` by a global smooth
compactly supported function (smooth Urysohn), so that the global Bochner and Green formulas of
`intermediate_curvature` apply.

* `hsNormSq_sub_smul_id` — `|A − c id|²_HS = |A|²_HS − 2c tr A + c² dim`;
* `exists_contMDiff_eqOn_nhds` — global smooth compactly supported replacement near a compact set;
* `exists_annulus_cutoff` — the cutoff of the figure on p. 125;
* `setIntegral_hsNormSq_rhess_sub_le` — the integrated Hessian inequality (`L²` form of (a)).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section HS

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `|A − c id|²_HS = |A|²_HS − 2c tr A + c² dim V`. -/
theorem hsNormSq_sub_smul_id (A : V →L[ℝ] V) (c : ℝ) :
    hsNormSq (A - c • ContinuousLinearMap.id ℝ V) =
      hsNormSq A - 2 * c * LinearMap.trace ℝ V (A : V →ₗ[ℝ] V) +
        c ^ 2 * Module.finrank ℝ V := by
  set b := stdOrthonormalBasis ℝ V
  rw [hsNormSq_eq_sum _ b, hsNormSq_eq_sum _ b, trace_eq_sum_inner' A b]
  have hi : ∀ i, ‖(A - c • ContinuousLinearMap.id ℝ V) (b i)‖ ^ 2 =
      ‖A (b i)‖ ^ 2 - 2 * c * ⟪b i, A (b i)⟫ + c ^ 2 := by
    intro i
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [norm_sub_sq_real, norm_smul, b.orthonormal.1 i, real_inner_smul_right,
      real_inner_comm, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end HS

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `|Hess h − 2 id|²_HS = |Hess h|²_HS − 4 Δh + 4n` at every point. -/
theorem hsNormSq_rhess_sub_two (h : M → ℝ) (y : M) :
    hsNormSq (rhess (𝔼 n) h y - (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y)) =
      hsNormSq (rhess (𝔼 n) h y) - 4 * rlap (𝔼 n) h y + 4 * n := by
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) = n := finrank_euclideanSpace_fin
  rw [hsNormSq_sub_smul_id, hdim, rlap_eq_trace_rhess]
  ring

variable [ConnectedSpace M]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- **Global smooth replacement.** A function smooth on an open `O` agrees, on an open
neighbourhood `W ⊆ O` of a compact `K ⊆ O`, with a smooth compactly supported function. -/
theorem exists_contMDiff_eqOn_nhds {h : M → ℝ} {O : Set M} (hO : IsOpen O)
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h O) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ H : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ H ∧ HasCompactSupport H ∧
      ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧ EqOn H h W := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨V, hVo, hKV, hVO, hVc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨W, hWo, hKW, hWV, -⟩ := exists_open_between_and_isCompact_closure hK hVo hKV
  obtain ⟨ψ, hψ, hψr, hψ0, hψ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, 𝔼 n) hVo.isClosed_compl isClosed_closure
    (Set.disjoint_compl_left_iff_subset.2 hWV)
  have hsupp : support (fun y ↦ ψ y * h y) ⊆ V := fun y hy ↦ by
    by_contra hyV
    exact hy (by simp [(hψ0 y).1 hyV])
  have hts : tsupport (fun y ↦ ψ y * h y) ⊆ closure V := closure_mono hsupp
  refine ⟨fun y ↦ ψ y * h y, contMDiff_of_tsupport fun x hx ↦ ?_,
    hVc.of_isClosed_subset (isClosed_tsupport _) hts, W, hWo, hKW,
    subset_closure.trans (hWV.trans (subset_closure.trans hVO)), fun y hy ↦ ?_⟩
  · have hxO : x ∈ O := hVO (hts hx)
    exact (hψ x).mul (hh.contMDiffAt (hO.mem_nhds hxO))
  · simp [(hψ1 y).1 (subset_closure hy)]

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M]
  [BorelSpace M] [ConnectedSpace M] in
/-- `Δ(f − g) = Δf − Δg` at a point where both are `C²`. -/
theorem rlap_sub_apply {f g : M → ℝ} {x : M} (hf : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 g x) :
    rlap (𝔼 n) (fun z ↦ f z - g z) x = rlap (𝔼 n) f x - rlap (𝔼 n) g x := by
  have e : (fun z ↦ f z - g z) = f + fun z ↦ (-1) * g z := funext fun z ↦ by
    simp only [Pi.add_apply]; ring
  have hg' : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ (-1) * g z) x := contMDiffAt_const.mul hg
  rw [e, PDE.rlap_add_apply hf hg', rlap_const_mul_apply (-1) hg]
  ring

/-- **The cutoff of the figure on p. 125**: for `0 < ε ≤ 1` and `Ric ≥ −κ` with
`κ ≤ gcKappa n`, a smooth compactly supported `φ` with `0 ≤ φ ≤ 1`, `φ = 1` on
`{ε ≤ d_p ≤ 1}`, support in `{ε/4 ≤ d_p ≤ 4}` and `|Δφ| ≤ C(n)(1 + 16/ε²)`. -/
theorem exists_annulus_cutoff (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ gcKappa n) (hRic : RicciGE n M (-κ)) (p : M) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ φ : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
      (∀ y, ε ≤ distFn p y → distFn p y ≤ 1 → φ y = 1) ∧
      tsupport φ ⊆ {y | ε / 4 ≤ distFn p y ∧ distFn p y ≤ 4} ∧
      ∀ y, |rlap (𝔼 n) φ y| ≤ gcConst n + gcConst n / (ε / 4) ^ 2 := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨φ₁, h1s, h1r, h1one, h1t, h1c, -, h1Δ⟩ :=
    exists_good_cutoff (μ := μ) hn hμ one_pos hκ (by simpa using hκ1) hRic p
  have hk2 : κ * (ε / 4) ^ 2 ≤ gcKappa n := by
    have : (ε / 4) ^ 2 ≤ 1 := by
      rw [sq]; nlinarith
    nlinarith
  obtain ⟨φ₂, h2s, h2r, h2one, h2t, h2c, -, h2Δ⟩ :=
    exists_good_cutoff (μ := μ) hn hμ hε4 hκ hk2 hRic p
  have h2ε : (4 * (ε / 4)) = ε := by ring
  rw [h2ε] at h2t
  have h1t' : ∀ y, ¬ distFn p y < 4 → φ₁ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (mem_eball_ofReal_iff.1 (by
      have := h1t h; rwa [show (4 : ℝ) * 1 = 4 by norm_num] at this))
  have h2t' : ∀ y, ¬ distFn p y < ε → φ₂ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (mem_eball_ofReal_iff.1 (h2t h))
  have h1one' : ∀ y, distFn p y ≤ 1 → φ₁ y = 1 := fun y hy ↦
    h1one y ((mem_closedEBall_ofReal_iff zero_le_one).2 hy)
  have h2one' : ∀ y, distFn p y ≤ ε / 4 → φ₂ y = 1 := fun y hy ↦
    h2one y ((mem_closedEBall_ofReal_iff hε4.le).2 hy)
  refine ⟨fun y ↦ φ₁ y - φ₂ y, h1s.sub h2s, h1c.sub h2c, fun y ↦ ?_, fun y hy1 hy2 ↦ ?_,
    ?_, fun y ↦ ?_⟩
  · have a1 := h1r y
    have a2 := h2r y
    refine ⟨?_, show φ₁ y - φ₂ y ≤ 1 by linarith [a1.2, a2.1]⟩
    show 0 ≤ φ₁ y - φ₂ y
    by_cases hy : distFn p y < ε
    · rw [h1one' y (by linarith)]; linarith [a2.2]
    · rw [h2t' y hy]; linarith [a1.1]
  · show φ₁ y - φ₂ y = 1
    rw [h1one' y hy2, h2t' y (not_lt.2 hy1)]; ring
  · refine closure_minimal (fun y hy ↦ ?_) ((isClosed_le continuous_const
      (continuous_distFn p)).inter (isClosed_le (continuous_distFn p) continuous_const))
    constructor
    · by_contra hlt
      exact hy (show φ₁ y - φ₂ y = 0 by
        rw [h1one' y (by linarith [not_le.1 hlt]), h2one' y (not_le.1 hlt).le]; ring)
    · by_contra hlt
      exact hy (show φ₁ y - φ₂ y = 0 by
        rw [h1t' y (by linarith [not_le.1 hlt]), h2t' y (by linarith [not_le.1 hlt])]; ring)
  · rw [rlap_sub_apply ((h1s y).of_le (by simp)) ((h2s y).of_le (by simp))]
    have a1 := h1Δ y
    have a2 := h2Δ y
    rw [one_pow, div_one] at a1
    calc |rlap (𝔼 n) φ₁ y - rlap (𝔼 n) φ₂ y|
        ≤ |rlap (𝔼 n) φ₁ y| + |rlap (𝔼 n) φ₂ y| := abs_sub _ _
      _ ≤ _ := add_le_add a1 a2

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
/-- **The integrated Hessian inequality** (`L²` form of (a), p. 126). Let `h` be smooth on an
open `O` with `Δh = 2n` there, `Ric ≥ −κ` (`κ ≥ 0`), and `φ` a smooth compactly supported cutoff
with `0 ≤ φ ≤ 1`, `tsupport φ ⊆ O` and `|Δφ| ≤ C`. Then for every measurable `S` on which `φ = 1`:
`∫_S |∇²h − 2g|² ≤ (C/2) ∫_{supp φ} ||∇h|² − 4h| + κ ∫_{supp φ} |∇h|²`
(the integrand on `S` is integrable). -/
theorem setIntegral_hsNormSq_rhess_sub_le (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciGE n M (-κ)) {h : M → ℝ} {O : Set M} (hO : IsOpen O)
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h O) (hΔ : ∀ y ∈ O, rlap (𝔼 n) h y = 2 * n)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ O) (hφ01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) {C : ℝ}
    (hC : ∀ y, |rlap (𝔼 n) φ y| ≤ C) {S : Set M} (hSm : MeasurableSet S)
    (hS1 : ∀ y ∈ S, φ y = 1) :
    IntegrableOn (fun y ↦ hsNormSq (rhess (𝔼 n) h y -
        (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y))) S μ ∧
    ∫ y in S, hsNormSq (rhess (𝔼 n) h y -
        (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y)) ∂μ ≤
      C / 2 * ∫ y in tsupport φ, |‖rgrad (E := 𝔼 n) h y‖ ^ 2 - 4 * h y| ∂μ +
        κ * ∫ y in tsupport φ, ‖rgrad (E := 𝔼 n) h y‖ ^ 2 ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  set K := tsupport φ with hKdef
  have hKc : IsCompact K := hφc
  have hKm : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  obtain ⟨H, hH, hHc, W, hWo, hKW, hWO, hHW⟩ := exists_contMDiff_eqOn_nhds hO hh hKc hφO
  have hev : ∀ y ∈ W, h =ᶠ[𝓝 y] H := fun y hy ↦ by
    filter_upwards [hWo.mem_nhds hy] with z hz using (hHW hz).symm
  have hH3 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 3 H := hH.of_le (by simp)
  have hH2 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 H := hH.of_le (by simp)
  -- the squared gradient and `F = |∇H|² − 4H`
  set P : M → ℝ := fun z ↦ ⟪rgrad (E := 𝔼 n) H z, rgrad (E := 𝔼 n) H z⟫ with hP
  have hGr : ContMDiff 𝓘(ℝ, 𝔼 n) (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)) 2
      (T% (rgrad (E := 𝔼 n) H)) := contMDiff_rgrad_of_le (k := 2) (by norm_num) hH3
  have hP2 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 P := fun z ↦
    contMDiffAt_inner_two (k := 2) (hGr z) (hGr z)
  set F : M → ℝ := fun z ↦ P z - 4 * H z with hF
  have hF2 : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 F := hP2.sub (contMDiff_const.mul hH2)
  have hFK : ∀ z ∉ tsupport H, F z = 0 := fun z hz ↦ by
    simp [hF, hP, rgrad_eq_zero_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport hz]
  -- the pointwise inequality on `W`
  set Q : M → ℝ := fun z ↦ hsNormSq (rhess (𝔼 n) H z -
    (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z)) with hQ
  have hpt : ∀ y ∈ W, Q y ≤ rlap (𝔼 n) F y / 2 + κ * P y := by
    intro y hy
    have hyO : y ∈ O := hWO hy
    have hΔH : ∀ z ∈ W, rlap (𝔼 n) H z = 2 * n := fun z hz ↦ by
      rw [← rlap_congr (hH2 z) (hev z hz)]; exact hΔ z (hWO hz)
    have hΔev : rlap (𝔼 n) H =ᶠ[𝓝 y] fun _ ↦ 2 * (n : ℝ) := by
      filter_upwards [hWo.mem_nhds hy] with z hz using hΔH z hz
    have hgΔ : rgrad (E := 𝔼 n) (rlap (𝔼 n) H) y = 0 :=
      (rgrad_congr hΔev).trans (rgrad_const _ y)
    have hB := rlap_inner_rgrad_self hH3 y
    rw [hgΔ, inner_zero_right, mul_zero, add_zero] at hB
    have hFy : rlap (𝔼 n) F y = rlap (𝔼 n) P y - 4 * rlap (𝔼 n) H y := by
      have hH4 : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun z ↦ 4 * H z) y :=
        contMDiffAt_const.mul (hH2 y)
      have e := rlap_sub_apply (f := P) (g := fun z ↦ 4 * H z) (hP2 y) hH4
      beta_reduce at e
      rw [hF, e, rlap_const_mul_apply 4 (hH2 y)]
    have hRy := ricci_ge_of_ricciGE hRic y (rgrad (E := 𝔼 n) H y)
    have hQy : Q y = hsNormSq (rhess (𝔼 n) H y) - 4 * rlap (𝔼 n) H y + 4 * n :=
      hsNormSq_rhess_sub_two H y
    have hPy : P y = ‖rgrad (E := 𝔼 n) H y‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [hQy, hFy, hB, hΔH y hy, hPy]
    nlinarith
  -- continuity and integrability
  have hQc : Continuous Q := by
    have e : Q = fun z ↦ hsNormSq (rhess (𝔼 n) H z) - 4 * rlap (𝔼 n) H z + 4 * n :=
      funext fun z ↦ hsNormSq_rhess_sub_two H z
    rw [e]
    exact ((continuous_hsNormSq_rhess hH2).sub (continuous_const.mul (continuous_rlap hH2))).add
      continuous_const
  have hPc : Continuous P := hP2.continuous
  have hFc : Continuous F := hF2.continuous
  have hΔFc : Continuous (rlap (𝔼 n) F) := continuous_rlap hF2
  have hΔφc : Continuous (rlap (𝔼 n) φ) := continuous_rlap (hφ.of_le (by simp))
  have hφz : ∀ z ∉ K, φ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have i1 : Integrable (fun z ↦ φ z * Q z) μ :=
    (hφ.continuous.mul hQc).integrable_of_hasCompactSupport (hφc.mul_right)
  have i2 : Integrable (fun z ↦ φ z * rlap (𝔼 n) F z) μ :=
    (hφ.continuous.mul hΔFc).integrable_of_hasCompactSupport (hφc.mul_right)
  have i3 : Integrable (fun z ↦ φ z * P z) μ :=
    (hφ.continuous.mul hPc).integrable_of_hasCompactSupport (hφc.mul_right)
  -- step 1: `∫ φ Q ≤ ½ ∫ φ ΔF + κ ∫ φ P`
  have s1 : ∫ z, φ z * Q z ∂μ ≤
      (1 / 2) * ∫ z, φ z * rlap (𝔼 n) F z ∂μ + κ * ∫ z, φ z * P z ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _)
      (i3.const_mul _)]
    refine integral_mono i1 ((i2.const_mul _).add (i3.const_mul _)) fun z ↦ ?_
    by_cases hz : z ∈ K
    · have := mul_le_mul_of_nonneg_left (hpt z (hKW hz)) (hφ01 z).1
      simp only
      linarith
    · simp [hφz z hz]
  -- step 2: Green twice, `∫ φ ΔF = ∫ F Δφ`
  have s2 : ∫ z, φ z * rlap (𝔼 n) F z ∂μ = ∫ z, F z * rlap (𝔼 n) φ z ∂μ := by
    rw [integral_mul_rlap hμ (hφ.of_le (by simp)) hF2 hKc hφz,
      integral_mul_rlap hμ (hF2.of_le (by simp)) (hφ.of_le (by simp)) hHc hFK]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z ↦ real_inner_comm _ _)
  -- on `K`, the quantities of `H` are those of `h`
  have hgK : ∀ z ∈ K, rgrad (E := 𝔼 n) h z = rgrad (E := 𝔼 n) H z := fun z hz ↦
    rgrad_congr (hev z (hKW hz))
  have hFK' : ∀ z ∈ K, F z = ‖rgrad (E := 𝔼 n) h z‖ ^ 2 - 4 * h z := fun z hz ↦ by
    simp only [hF, hP, hgK z hz, real_inner_self_eq_norm_sq, hHW (hKW hz)]
  have hPK : ∀ z ∈ K, P z = ‖rgrad (E := 𝔼 n) h z‖ ^ 2 := fun z hz ↦ by
    simp only [hP, hgK z hz, real_inner_self_eq_norm_sq]
  have iFK : IntegrableOn (fun z ↦ |‖rgrad (E := 𝔼 n) h z‖ ^ 2 - 4 * h z|) K μ :=
    (hFc.abs.continuousOn.integrableOn_compact hKc).congr_fun
      (fun z hz ↦ by simp only [hFK' z hz]) hKm
  have iPK : IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) h z‖ ^ 2) K μ :=
    (hPc.continuousOn.integrableOn_compact hKc).congr_fun (fun z hz ↦ (hPK z hz)) hKm
  -- step 3: `∫ F Δφ ≤ C ∫_K |F|`
  have s3 : ∫ z, F z * rlap (𝔼 n) φ z ∂μ ≤
      C * ∫ z in K, |‖rgrad (E := 𝔼 n) h z‖ ^ 2 - 4 * h z| ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun z hz ↦ by
      simp [PDE.rlap_eq_zero_of_notMem_tsupport hz], ← integral_const_mul]
    refine setIntegral_mono_on ((hFc.mul hΔφc).continuousOn.integrableOn_compact hKc)
      (iFK.const_mul C) hKm fun z hz ↦ ?_
    rw [hFK' z hz]
    calc (‖rgrad (E := 𝔼 n) h z‖ ^ 2 - 4 * h z) * rlap (𝔼 n) φ z
        ≤ |(‖rgrad (E := 𝔼 n) h z‖ ^ 2 - 4 * h z) * rlap (𝔼 n) φ z| := le_abs_self _
      _ = |‖rgrad (E := 𝔼 n) h z‖ ^ 2 - 4 * h z| * |rlap (𝔼 n) φ z| := abs_mul _ _
      _ ≤ |‖rgrad (E := 𝔼 n) h z‖ ^ 2 - 4 * h z| * C :=
          mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)
      _ = C * |‖rgrad (E := 𝔼 n) h z‖ ^ 2 - 4 * h z| := mul_comm _ _
  -- step 4: `∫ φ P ≤ ∫_K |∇h|²`
  have s4 : ∫ z, φ z * P z ∂μ ≤ ∫ z in K, ‖rgrad (E := 𝔼 n) h z‖ ^ 2 ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun z hz ↦ by
      simp [hφz z hz]]
    refine setIntegral_mono_on i3.integrableOn iPK hKm fun z hz ↦ ?_
    rw [← hPK z hz]
    have h0 : 0 ≤ P z := real_inner_self_nonneg
    nlinarith [(hφ01 z).2]
  -- step 5: from `∫ φ Q` to `∫_S Q_h`
  have hSK : S ⊆ K := fun z hz ↦ subset_tsupport φ (by simp [hS1 z hz])
  have hQS : ∀ z ∈ S, hsNormSq (rhess (𝔼 n) h z -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z)) = φ z * Q z :=
    fun z hz ↦ by
      rw [hS1 z hz, one_mul, hQ, rhess_congr (hH2 z) (hev z (hKW (hSK hz)))]
  have iS : IntegrableOn (fun z ↦ hsNormSq (rhess (𝔼 n) h z -
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z))) S μ :=
    i1.integrableOn.congr_fun (fun z hz ↦ (hQS z hz).symm) hSm
  refine ⟨iS, ?_⟩
  have hκ' := mul_le_mul_of_nonneg_left s4 hκ
  calc ∫ z in S, hsNormSq (rhess (𝔼 n) h z -
        (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z)) ∂μ
      = ∫ z in S, φ z * Q z ∂μ := setIntegral_congr_fun hSm hQS
    _ ≤ ∫ z, φ z * Q z ∂μ := setIntegral_le_integral i1 (Eventually.of_forall fun z ↦
        mul_nonneg (hφ01 z).1 (hsNormSq_nonneg _))
    _ ≤ _ := by rw [s2] at s1; linarith

end Manifold

end RicciGeometry
