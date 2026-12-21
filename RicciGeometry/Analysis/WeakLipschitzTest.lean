module

public import IntermediateCurvature.Analysis.LipSmoothing3
public import IntermediateCurvature.Analysis.LaplacianComparisonDist4
public import IntermediateCurvature.Analysis.LipCalculus
public import IntermediateCurvature.PDE.Dirichlet3
public import IntermediateCurvature.PDE.Poisson4
public import IntermediateCurvature.Splitting.Polarization
public import IntermediateCurvature.Metric.LengthSpace

/-!
# Very weak and gradient forms of `Δ v ≥ c` for locally Lipschitz `v`

Lecture notes, Theorems 12.12 and 12.13, supporting step.
For `v` locally Lipschitz on an open `Ω`:

* `exists_lipschitzWith_eq_near`: a globally Lipschitz compactly supported `w` agrees with `v` near any
  compact `K ⊆ Ω`;
* `integral_mul_rlap_eq_neg_integral_inner`: Green, `∫ v Δφ = -∫ ⟪∇v, ∇φ⟫` for smooth `φ` with
  compact support in `Ω`;
* `isDistSubsolOn_neg_iff`: the very weak inequality `∫ v Δφ ≤ c ∫ φ` (smooth `φ ≥ 0`) is equivalent
  to the gradient form `IsDistSubsolOn μ Ω (-v) (-c)` (Lipschitz `ψ ≥ 0`);
* `integral_mul_rlap_eq_zero_of_two_sided`: if `∫ v Δφ` has both signs for `φ ≥ 0` then
  `∫ v Δφ = 0` for all smooth compactly supported `φ` (cutoff trick).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
include n in
/-- A locally Lipschitz function on an open `Ω` agrees, near a compact `K ⊆ Ω`, with a globally
Lipschitz function with compact support in `Ω`. -/
theorem exists_lipschitzWith_eq_near {Ω K : Set M} (hΩ : IsOpen Ω) {v : M → ℝ}
    (hv : LocallyLipschitzOn Ω v) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ w : M → ℝ, (∃ L : ℝ≥0, LipschitzWith L w) ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ ∀ y ∈ W, w y = v y := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨η, hη, hηc, hηΩ, hη01, W, hWo, hKW, hW1⟩ := PDE.exists_cutoff_manifold (E := 𝔼 n) hK hΩ hKΩ
  have hS : IsCompact (tsupport η) := hηc
  have hC' : ∃ (C : ℝ≥0) (g : M → ℝ), LipschitzWith C g ∧ EqOn v g (tsupport η) := by
    let _ : MetricSpace M := EMetricSpace.toMetricSpace (α := M) edist_ne_top_of_connectedSpace
    obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS (hv.mono hηΩ)
    obtain ⟨g, hg, hgeq⟩ := hC.extend_real
    exact ⟨C, g, hg, hgeq⟩
  obtain ⟨C, g, hg, hgeq⟩ := hC'
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hv.continuousOn.mono hηΩ)
  set B' : ℝ≥0 := B.toNNReal with hB'
  set v' : M → ℝ := fun y ↦ max (min (g y) B') (-(B' : ℝ)) with hv'
  have hv'lip : LipschitzWith C v' := (hg.min_const (B' : ℝ)).max_const _
  have hv'b : ∀ y, |v' y| ≤ B' := fun y ↦ by
    rw [abs_le]; constructor
    · exact le_max_right _ _
    · exact max_le (min_le_right _ _) (by simp)
  have hv'eq : ∀ y ∈ tsupport η, v' y = v y := fun y hy ↦ by
    have h1 := hB y hy
    rw [Real.norm_eq_abs, abs_le] at h1
    have h2 : (B : ℝ) ≤ B' := Real.le_coe_toNNReal B
    simp only [hv', ← hgeq hy]
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  obtain ⟨Lη, hLη⟩ := exists_lipschitzWith_of_contMDiff hη hηc
  refine ⟨fun y ↦ η y * v' y, ⟨_, lipschitzWith_mul_of_abs_le hLη hv'lip (A := 1) (B := B')
    (fun y ↦ by rw [abs_of_nonneg (hη01 y).1]; exact_mod_cast (hη01 y).2) hv'b⟩, ?_, ?_,
    W, hWo, hKW, fun y hy ↦ ?_⟩
  · exact hηc.mul_right
  · exact (tsupport_mul_subset_left (f := η) (g := v')).trans hηΩ
  · have hy1 := hW1 y hy
    have hyS : y ∈ tsupport η := subset_tsupport _ (by rw [mem_support]; simp [hy1])
    simp only [hy1, one_mul]; exact hv'eq y hyS

/-- **Green's identity for locally Lipschitz functions**: `∫ v Δφ = -∫ ⟪∇v, ∇φ⟫` for `φ` smooth
with compact support in `Ω`, `v` locally Lipschitz on the open set `Ω`. -/
theorem integral_mul_rlap_eq_neg_integral_inner (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {v : M → ℝ} (hv : LocallyLipschitzOn Ω v) {φ : M → ℝ} (hφ : CMDiff ∞ φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ y, v y * rlap (𝔼 n) φ y ∂μ = -∫ y, ⟪rgrad (E := 𝔼 n) v y, rgrad (E := 𝔼 n) φ y⟫ ∂μ := by
  obtain ⟨w, ⟨L, hL⟩, hwc, hwΩ, W, hWo, hKW, hWeq⟩ := exists_lipschitzWith_eq_near (n := n) hΩ hv hφc hφΩ
  have hG := integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz hμ hL hwc hΩ hwΩ
    (hφ.contMDiffOn)
  have e1 : ∀ y, ⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) φ y⟫ =
      ⟪rgrad (E := 𝔼 n) v y, rgrad (E := 𝔼 n) φ y⟫ := fun y ↦ by
    by_cases hy : y ∈ tsupport φ
    · have : w =ᶠ[𝓝 y] v := Filter.mem_of_superset (hWo.mem_nhds (hKW hy)) hWeq
      rw [rgrad_congr_of_eventuallyEq this]
    · rw [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right, inner_zero_right]
  have e2 : ∀ y, w y * rlap (𝔼 n) φ y = v y * rlap (𝔼 n) φ y := fun y ↦ by
    by_cases hy : y ∈ tsupport φ
    · rw [hWeq y (hKW hy)]
    · rw [PDE.rlap_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
  simp only [e1, e2] at hG
  rw [hG, neg_neg]


omit [CompleteSpace M] in
/-- Integrability of `v Δφ` for `v` locally Lipschitz on `Ω` and `φ` smooth with compact support in
`Ω`. -/
theorem integrable_mul_rlap (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω)
    {v : M → ℝ} (hv : LocallyLipschitzOn Ω v) {φ : M → ℝ} (hφ : CMDiff ∞ φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Integrable (fun y ↦ v y * rlap (𝔼 n) φ y) μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨w, ⟨L, hL⟩, hwc, hwΩ, W, hWo, hKW, hWeq⟩ := exists_lipschitzWith_eq_near (n := n) hΩ hv hφc hφΩ
  have hΔ : Continuous (rlap (𝔼 n) φ) := continuous_rlap (hφ.of_le (by simp))
  have hi : Integrable (fun y ↦ w y * rlap (𝔼 n) φ y) μ :=
    (hL.continuous.mul hΔ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hφc fun z hz ↦ by
        simp [PDE.rlap_eq_zero_of_notMem_tsupport hz])
  refine hi.congr (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ tsupport φ
  · simp only [hWeq y (hKW hy)]
  · simp only [PDE.rlap_eq_zero_of_notMem_tsupport hy, mul_zero]

/-- **Very weak ⇒ gradient form.** If `v` is locally Lipschitz on the open `Ω` and
`∫ v Δφ ≤ c ∫ φ` for every smooth `φ ≥ 0` with compact support in `Ω`, then `Δ(-v) ≥ -c` weakly on
`Ω` (`IsDistSubsolOn`, Lipschitz test functions). -/
theorem isDistSubsolOn_neg_of_integral_mul_rlap_le (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {v : M → ℝ} (hv : LocallyLipschitzOn Ω v) {c : ℝ}
    (h : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ y, v y * rlap (𝔼 n) φ y ∂μ ≤ c * ∫ y, φ y ∂μ) :
    IsDistSubsolOn (n := n) μ Ω (fun y ↦ -v y) (-c) := by
  intro ψ ⟨L, hψ⟩ hψc hψΩ hψ0
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  simp only [rgrad_neg, inner_neg_left, integral_neg]
  suffices H : -(c * ∫ y, ψ y ∂μ) ≤ ∫ y, ⟪rgrad (E := 𝔼 n) v y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ by
    linarith
  obtain ⟨V', hV'o, hψV', hV'Ω, hV'c⟩ := exists_open_between_and_isCompact_closure hψc hΩ hψΩ
  obtain ⟨w, ⟨Lw, hw⟩, hwc, hwΩ, W, hWo, hSW, hWeq⟩ :=
    exists_lipschitzWith_eq_near (n := n) hΩ hv hV'c hV'Ω
  set S := closure V' with hS
  have hSm : MeasurableSet S := isClosed_closure.measurableSet
  set μS := μ.real S with hμS
  have hμS0 : 0 ≤ μS := measureReal_nonneg
  have hind : ∀ a : ℝ, Integrable (S.indicator fun _ ↦ a) μ := fun a ↦
    (integrableOn_const hV'c.measure_lt_top.ne).integrable_indicator hSm
  have e1 : ∀ f : M → ℝ, tsupport f ⊆ V' → ∀ y,
      ⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) f y⟫ =
        ⟪rgrad (E := 𝔼 n) v y, rgrad (E := 𝔼 n) f y⟫ := fun f hf y ↦ by
    by_cases hy : y ∈ tsupport f
    · have : w =ᶠ[𝓝 y] v :=
        Filter.mem_of_superset (hWo.mem_nhds (hSW (subset_closure (hf hy)))) hWeq
      rw [rgrad_congr_of_eventuallyEq this]
    · rw [rgrad_eq_zero_of_notMem_tsupport hy, inner_zero_right, inner_zero_right]
  rw [← integral_congr_ae (Eventually.of_forall (e1 ψ hψV'))]
  apply le_of_forall_sqrt (D := Lw * (μS + 1) / 2 + |c| * μS)
  intro δ hδ hδ1
  obtain ⟨β, ⟨hβs, hβc, hβV⟩, hβψ, hβ0, hβint, hβ2⟩ :=
    exists_smooth_approx_lipschitz_of_tsupport hμ hψ hψc hV'o hψV' hδ
  have hβ0' := hβ0 hψ0
  obtain ⟨Lβ, hLβ⟩ := exists_lipschitzWith_of_contMDiff hβs hβc
  have hβS : tsupport β ⊆ S := hβV.trans subset_closure
  have hψS : tsupport ψ ⊆ S := hψV'.trans subset_closure
  -- (A) the inequality for `β`
  have hA : -(c * ∫ y, β y ∂μ) ≤ ∫ y, ⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) β y⟫ ∂μ := by
    have hG := integral_inner_rgrad_eq_neg_integral_mul_rlap_of_lipschitz hμ hw hwc isOpen_univ
      (subset_univ _) hβs.contMDiffOn
    have e2 : ∀ y, w y * rlap (𝔼 n) β y = v y * rlap (𝔼 n) β y := fun y ↦ by
      by_cases hy : y ∈ tsupport β
      · rw [hWeq y (hSW (hβS hy))]
      · rw [PDE.rlap_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
    simp only [e2] at hG
    rw [hG]
    linarith [h β hβs hβc (hβS.trans hV'Ω) hβ0']
  have hIβ := integrable_inner_rgrad_of_lipschitzWith hμ hw hLβ hβc
  have hIψ := integrable_inner_rgrad_of_lipschitzWith hμ hw hψ hψc
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hs2 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  -- (B) the gradient pairings are close
  have hB : ∫ y, ⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) β y⟫ ∂μ -
      ∫ y, ⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) ψ y⟫ ∂μ ≤
        Lw * √δ / 2 * μS + Lw / (2 * √δ) * δ := by
    rw [← integral_sub hIβ hIψ]
    have hpt : ∀ y, ⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) β y⟫ -
        ⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) ψ y⟫ ≤
          S.indicator (fun _ ↦ (Lw : ℝ) * √δ / 2) y +
            (Lw : ℝ) / (2 * √δ) * ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) ψ y‖ ^ 2 := by
      intro y
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy, ← inner_sub_right]
        have h1 := real_inner_le_norm (rgrad (E := 𝔼 n) w y)
          (rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) ψ y)
        have h2 := norm_rgrad_le_of_lipschitzWith (E := 𝔼 n) hw y
        set X := ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) ψ y‖ with hX
        have h3 : (Lw : ℝ) * X ≤ Lw * √δ / 2 + Lw / (2 * √δ) * X ^ 2 := by
          have e : (Lw : ℝ) * √δ / 2 + Lw / (2 * √δ) * X ^ 2 =
              Lw / (2 * √δ) * (√δ * √δ + X ^ 2) := by field_simp
          have e' : (Lw : ℝ) * X = Lw / (2 * √δ) * (2 * √δ * X) := by field_simp
          rw [e, e']
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (√δ - X)]) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg
          (rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) ψ y))]
      · rw [Set.indicator_of_notMem hy, rgrad_eq_zero_of_notMem_tsupport (fun h ↦ hy (hβS h)),
          rgrad_eq_zero_of_notMem_tsupport (fun h ↦ hy (hψS h))]
        simp
    calc ∫ y, (⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) β y⟫ -
          ⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) ψ y⟫) ∂μ
        ≤ ∫ y, (S.indicator (fun _ ↦ (Lw : ℝ) * √δ / 2) y +
            (Lw : ℝ) / (2 * √δ) * ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) ψ y‖ ^ 2) ∂μ :=
          integral_mono (hIβ.sub hIψ) ((hind _).add (hβint.const_mul _)) hpt
      _ = Lw * √δ / 2 * μS + Lw / (2 * √δ) *
            ∫ y, ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) ψ y‖ ^ 2 ∂μ := by
          rw [integral_add (hind _) (hβint.const_mul _), integral_indicator_const _ hSm,
            integral_const_mul]
          simp [smul_eq_mul, mul_comm, hμS]
      _ ≤ _ := by
          gcongr
  -- (C) the integrals of `β` and `ψ` are close
  have hβi : Integrable β μ := hβs.continuous.integrable_of_hasCompactSupport hβc
  have hψi : Integrable ψ μ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hC : |∫ y, β y ∂μ - ∫ y, ψ y ∂μ| ≤ μS * δ := by
    rw [← integral_sub hβi hψi]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ y, |β y - ψ y| ∂μ ≤ ∫ y, S.indicator (fun _ ↦ δ) y ∂μ := by
          refine integral_mono (hβi.sub hψi).abs (hind δ) fun y ↦ ?_
          by_cases hy : y ∈ S
          · rw [Set.indicator_of_mem hy]; exact (by simpa using hβψ y)
          · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hβS h)),
              image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hψS h))]
            simp
      _ = μS * δ := by rw [integral_indicator_const _ hSm]; simp [smul_eq_mul, hμS]
  have hδs : δ ≤ √δ := by nlinarith
  have hD : Lw / (2 * √δ) * δ = Lw * √δ / 2 := by
    calc Lw / (2 * √δ) * δ = Lw / (2 * √δ) * (√δ * √δ) := by rw [hs2]
      _ = _ := by field_simp
  have hE : c * (∫ y, β y ∂μ - ∫ y, ψ y ∂μ) ≤ |c| * μS * √δ := by
    calc c * (∫ y, β y ∂μ - ∫ y, ψ y ∂μ) ≤ |c * (∫ y, β y ∂μ - ∫ y, ψ y ∂μ)| := le_abs_self _
      _ = |c| * |∫ y, β y ∂μ - ∫ y, ψ y ∂μ| := abs_mul _ _
      _ ≤ |c| * (μS * δ) := by gcongr
      _ ≤ |c| * (μS * √δ) := by gcongr
      _ = _ := by ring
  rw [hD] at hB
  nlinarith

/-- **Gradient form ⇒ very weak.** Converse of `isDistSubsolOn_neg_of_integral_mul_rlap_le`
(smooth test functions are Lipschitz). -/
theorem integral_mul_rlap_le_of_isDistSubsolOn_neg (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {v : M → ℝ} (hv : LocallyLipschitzOn Ω v) {c : ℝ}
    (h : IsDistSubsolOn (n := n) μ Ω (fun y ↦ -v y) (-c)) {φ : M → ℝ} (hφ : CMDiff ∞ φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ y, v y * rlap (𝔼 n) φ y ∂μ ≤ c * ∫ y, φ y ∂μ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_contMDiff hφ hφc
  have h1 := h φ ⟨L, hL⟩ hφc hφΩ hφ0
  rw [integral_mul_rlap_eq_neg_integral_inner hμ hΩ hv hφ hφc hφΩ]
  simp only [rgrad_neg, inner_neg_left, integral_neg] at h1
  linarith

/-- **Very weak ⇔ gradient form** for locally Lipschitz `v` on open `Ω`:
`Δ(-v) ≥ -c` weakly (Lipschitz tests) iff `∫ v Δφ ≤ c ∫ φ` for smooth `φ ≥ 0` with compact support
in `Ω`. -/
theorem isDistSubsolOn_neg_iff (hμ : IsRiemannianVolume n M μ) {Ω : Set M} (hΩ : IsOpen Ω)
    {v : M → ℝ} (hv : LocallyLipschitzOn Ω v) {c : ℝ} :
    IsDistSubsolOn (n := n) μ Ω (fun y ↦ -v y) (-c) ↔
      ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
        ∫ y, v y * rlap (𝔼 n) φ y ∂μ ≤ c * ∫ y, φ y ∂μ :=
  ⟨fun h _ hφ hφc hφΩ hφ0 ↦ integral_mul_rlap_le_of_isDistSubsolOn_neg hμ hΩ hv h hφ hφc hφΩ hφ0,
    isDistSubsolOn_neg_of_integral_mul_rlap_le hμ hΩ hv⟩

omit [CompleteSpace M] in
/-- **Harmonic from the two-sided inequality (cutoff trick).** If `∫ v Δφ` is `≤ 0` and `≥ 0` for
all smooth `φ ≥ 0` with compact support in `Ω`, then `∫ v Δφ = 0` for all smooth `φ` with compact
support in `Ω`. -/
theorem integral_mul_rlap_eq_zero_of_two_sided (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) {v : M → ℝ} (hv : LocallyLipschitzOn Ω v)
    (hle : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ y, v y * rlap (𝔼 n) φ y ∂μ ≤ 0)
    (hge : ∀ φ : M → ℝ, CMDiff ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ y, v y * rlap (𝔼 n) φ y ∂μ)
    {φ : M → ℝ} (hφ : CMDiff ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ y, v y * rlap (𝔼 n) φ y ∂μ = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨η, hη, hηc, hηΩ, hη01, W, hWo, hKW, hW1⟩ :=
    PDE.exists_cutoff_manifold (E := 𝔼 n) hφc hΩ hφΩ
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.choice inferInstance))
  have hz : ∀ f : M → ℝ, CMDiff ∞ f → HasCompactSupport f → tsupport f ⊆ Ω → (∀ x, 0 ≤ f x) →
      ∫ y, v y * rlap (𝔼 n) f y ∂μ = 0 := fun f h1 h2 h3 h4 ↦
    le_antisymm (hle f h1 h2 h3 h4) (hge f h1 h2 h3 h4)
  have hηz := hz η hη hηc hηΩ fun x ↦ (hη01 x).1
  set f₂ : M → ℝ := φ + fun y ↦ C * η y with hf₂
  have hf₂s : CMDiff ∞ f₂ := hφ.add (contMDiff_const.mul hη)
  have hf₂c : HasCompactSupport f₂ := hφc.add (hηc.mul_left)
  have hf₂Ω : tsupport f₂ ⊆ Ω := by
    refine (tsupport_add _ _).trans (union_subset hφΩ ?_)
    exact (tsupport_mul_subset_right (f := fun _ : M ↦ C) (g := η)).trans hηΩ
  have hf₂0 : ∀ x, 0 ≤ f₂ x := fun x ↦ by
    have hCx := (Real.norm_eq_abs _ ▸ hC x : |φ x| ≤ C)
    by_cases hx : x ∈ tsupport φ
    · simp only [hf₂, Pi.add_apply, hW1 x (hKW hx), mul_one]
      linarith [(abs_le.1 hCx).1]
    · simp only [hf₂, Pi.add_apply, image_eq_zero_of_notMem_tsupport hx, zero_add]
      exact mul_nonneg hC0 (hη01 x).1
  have h2 := hz f₂ hf₂s hf₂c hf₂Ω hf₂0
  have hlap : ∀ y, rlap (𝔼 n) f₂ y = rlap (𝔼 n) φ y + C * rlap (𝔼 n) η y := fun y ↦ by
    have hg : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 (fun y ↦ C * η y) y :=
      (contMDiffAt_const.mul (hη y)).of_le (by simp)
    rw [hf₂, PDE.rlap_add_apply (hφ y |>.of_le (by simp)) hg,
      rlap_const_mul_apply C ((hη y).of_le (by simp))]
  have iφ := integrable_mul_rlap hμ hΩ hv hφ hφc hφΩ
  have iη := integrable_mul_rlap hμ hΩ hv hη hηc hηΩ
  simp only [hlap, mul_add] at h2
  rw [integral_add iφ (by simpa [mul_left_comm] using iη.const_mul C)] at h2
  have : ∫ y, v y * (C * rlap (𝔼 n) η y) ∂μ = C * ∫ y, v y * rlap (𝔼 n) η y ∂μ := by
    rw [← integral_const_mul]; congr 1; funext y; ring
  rw [hηz, mul_zero] at this
  linarith

end RicciGeometry
