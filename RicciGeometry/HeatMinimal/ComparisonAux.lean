module

public import RicciGeometry.HeatMinimal.Kato
public import RicciGeometry.HeatMinimal.DirichletKernelBound
public import RicciGeometry.Heat.HeatKernelBasic

/-!
# Comparison theorem: generic auxiliary lemmas

* `hmCmp_hasDerivAt_Lp`: an `L²`-valued curve is differentiable when its representatives satisfy a
  Taylor estimate `|g(s₀+δ) - g(s₀) - δ g'| ≤ ε |δ|` a.e., uniformly for small `δ` (finite measure);
* `hmCmp_taylor`: such a uniform Taylor estimate on a compact set, from the joint continuity of the
  time derivative (mean value theorem);
* `hmCmp_cutoff_smooth`, `hmCmp_slice`, `hmCmp_timeDeriv_continuousOn`: a function smooth on
  `W × (0,∞)`, multiplied by a cutoff `ζ` with `tsupport ζ ⊆ W`, is smooth on `M × (0,∞)`; its
  slices are smooth and its time derivative is jointly continuous;
* `hmCmpL2`, `hmCmp_memLp`, `hmCmp_bounds`: `L²(U)` classes of functions continuous on a compact
  `closure U`, and the bounds and integrability used by `hmKato` and `hmPairing`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Lp

variable {X : Type*} [MeasurableSpace X]

/-- **`L²`-valued derivative from a uniform Taylor estimate** (finite measure). -/
theorem hmCmp_hasDerivAt_Lp {ν : Measure X} [IsFiniteMeasure ν] {G : ℝ → Lp ℝ 2 ν}
    {G' : Lp ℝ 2 ν} {g : ℝ → X → ℝ} {g' : X → ℝ} {s₀ : ℝ}
    (hG : ∀ᶠ s in 𝓝 s₀, ⇑(G s) =ᵐ[ν] g s) (hG' : ⇑G' =ᵐ[ν] g')
    (h : ∀ ε > 0, ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ᵐ z ∂ν, |g (s₀ + δ) z - g s₀ z - δ * g' z| ≤ ε * |δ|) :
    HasDerivAt G G' s₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set m : ℝ := (measureUnivNNReal ν : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹) with hm
  have hm0 : 0 ≤ m := by positivity
  have hε : 0 < c / (m + 1) := div_pos hc (by linarith)
  have hT : Tendsto (fun δ : ℝ ↦ s₀ + δ) (𝓝 0) (𝓝 s₀) := by
    have : Continuous (fun δ : ℝ ↦ s₀ + δ) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h _ hε, hT.eventually hG] with δ hδ hGδ
  have hae : ∀ᵐ z ∂ν, ‖(G (s₀ + δ) - G s₀ - δ • G') z‖ ≤ c / (m + 1) * |δ| := by
    filter_upwards [hδ, hGδ, hG.self_of_nhds, hG', Lp.coeFn_sub (G (s₀ + δ) - G s₀) (δ • G'),
      Lp.coeFn_sub (G (s₀ + δ)) (G s₀), Lp.coeFn_smul δ G'] with z h1 h2 h3 h4 h5 h6 h7
    rw [h5, Pi.sub_apply, h6, Pi.sub_apply, h7, Pi.smul_apply, h2, h3, h4, smul_eq_mul,
      Real.norm_eq_abs]
    exact h1
  have hb := Lp.norm_le_of_ae_bound (by positivity) hae
  have hq : m * (c / (m + 1)) ≤ c := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  calc ‖G (s₀ + δ) - G s₀ - δ • G'‖ ≤ m * (c / (m + 1) * |δ|) := hb
    _ = (m * (c / (m + 1))) * |δ| := by ring
    _ ≤ c * ‖δ‖ := by
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

end Lp

section Manifold

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

/-- A function smooth on `W × (0,∞)` times a cutoff `ζ` with `tsupport ζ ⊆ W` is smooth on
`M × (0,∞)`. -/
theorem hmCmp_cutoff_smooth {W : Set M} (hW : IsOpen W) {h : M → ℝ → ℝ}
    (hsm : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ h q.1 q.2)
      (W ×ˢ Ioi 0))
    {ζ : M → ℝ} (hζ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ζ) (hζW : tsupport ζ ⊆ W) :
    ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ ζ q.1 * h q.1 q.2)
      (univ ×ˢ Ioi 0) := by
  intro q hq
  by_cases hz : q.1 ∈ W
  · have h1 : ContMDiffAt (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ h q.1 q.2) q :=
      hsm.contMDiffAt ((hW.prod isOpen_Ioi).mem_nhds ⟨hz, hq.2⟩)
    exact (((hζ.comp contMDiff_fst) q).mul h1).contMDiffWithinAt
  · have hz' : q.1 ∉ tsupport ζ := fun h' ↦ hz (hζW h')
    refine ((contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(continuous_fst.tendsto q).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz')] with p hp
    simp only [Pi.zero_apply] at hp
    simp [hp]

/-- Space slices of a function smooth on `M × (0,∞)`. -/
theorem hmCmp_slice {f : M → ℝ → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ f q.1 q.2)
      (univ ×ˢ Ioi 0)) {s : ℝ} (hs : 0 < s) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun z ↦ f z s) :=
  hf.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun _ ↦ ⟨trivial, hs⟩

/-- The time derivative of a function smooth on `M × (0,∞)` is jointly continuous. -/
theorem hmCmp_timeDeriv_continuousOn {f : M → ℝ → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ f q.1 q.2)
      (univ ×ˢ Ioi 0)) :
    ContinuousOn (fun q : M × ℝ ↦ deriv (fun s ↦ f q.1 s) q.2) (univ ×ˢ Ioi 0) := by
  have h3 : ContMDiffOn ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ f q.1.1 q.2) (univ ×ˢ Ioi 0) :=
    hf.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun q hq ↦ ⟨trivial, hq.2⟩)
  have hc := continuousOn_timeDeriv_of_triple (f := fun x (_ : M) t ↦ f x t) h3
  have hm : Continuous (fun q : M × ℝ ↦ (((q.1, q.1), q.2) : (M × M) × ℝ)) := by fun_prop
  exact hc.comp hm.continuousOn (fun q hq ↦ ⟨trivial, hq.2⟩)

/-- **Uniform Taylor estimate** on a compact set from the joint continuity of the time
derivative. -/
theorem hmCmp_taylor {K S : Set M} (hK : IsCompact K) (hSK : S ⊆ K) {f : M → ℝ → ℝ}
    (hD : ContinuousOn (fun q : M × ℝ ↦ deriv (fun s ↦ f q.1 s) q.2) (univ ×ˢ Ioi 0))
    (hd : ∀ z ∈ S, ∀ s, 0 < s → DifferentiableAt ℝ (fun σ ↦ f z σ) s) {s₀ : ℝ}
    (hs₀ : 0 < s₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ S,
      |f z (s₀ + δ) - f z s₀ - δ * deriv (fun σ ↦ f z σ) s₀| ≤ ε * |δ| := by
  set D : M → ℝ → ℝ := fun z σ ↦ deriv (fun s ↦ f z s) σ with hDdef
  have hcont : ∀ z, ContinuousAt (fun q : M × ℝ ↦ D q.1 q.2) (z, s₀) := fun z ↦
    hD.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hs₀⟩)
  have hP : ∀ z ∈ K, ∀ᶠ p : ℝ × M in 𝓝 ((0 : ℝ), z), |D p.2 (s₀ + p.1) - D p.2 s₀| < ε := by
    intro z _
    have h1 : Tendsto (fun p : ℝ × M ↦ D p.2 (s₀ + p.1)) (𝓝 (0, z)) (𝓝 (D z s₀)) := by
      have hc : Continuous (fun p : ℝ × M ↦ (p.2, s₀ + p.1)) := by fun_prop
      have h0 := hc.tendsto ((0 : ℝ), z)
      simp only [add_zero] at h0
      exact (hcont z).tendsto.comp h0
    have h2 : Tendsto (fun p : ℝ × M ↦ D p.2 s₀) (𝓝 (0, z)) (𝓝 (D z s₀)) := by
      have hc : Continuous (fun p : ℝ × M ↦ (p.2, s₀)) := by fun_prop
      exact (hcont z).tendsto.comp (hc.tendsto ((0 : ℝ), z))
    have h3 := (h1.sub h2).abs
    rw [sub_self, abs_zero] at h3
    exact h3.eventually (gt_mem_nhds hε)
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hK.eventually_forall_of_forall_eventually
      (P := fun δ z ↦ |D z (s₀ + δ) - D z s₀| < ε) hP)
  have hρ : 0 < min r s₀ := lt_min hr hs₀
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with δ hδ z hz
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
  set φ : ℝ → ℝ := fun σ ↦ f z σ - σ * D z s₀ with hφ
  have hderφ : ∀ σ ∈ Metric.ball s₀ (min r s₀),
      HasDerivWithinAt φ (D z σ - D z s₀) (Metric.ball s₀ (min r s₀)) σ := by
    intro σ hσ
    rw [Metric.mem_ball, Real.dist_eq] at hσ
    have hσ0 : 0 < σ := by
      have := min_le_right r s₀
      have := (abs_lt.1 hσ).1
      linarith
    have h1 := (hd z hz σ hσ0).hasDerivAt
    have h2 := (hasDerivAt_id σ).mul_const (D z s₀)
    have h3 := h1.sub h2
    simp only [id, one_mul] at h3
    exact h3.hasDerivWithinAt
  have hbound : ∀ σ ∈ Metric.ball s₀ (min r s₀), ‖D z σ - D z s₀‖ ≤ ε := by
    intro σ hσ
    rw [Metric.mem_ball, Real.dist_eq] at hσ
    have h1 : dist (σ - s₀) 0 < r := by
      rw [Real.dist_eq, sub_zero]; exact hσ.trans_le (min_le_left _ _)
    have h2 := hball h1 z (hSK hz)
    rw [show s₀ + (σ - s₀) = σ by ring] at h2
    rw [Real.norm_eq_abs]; exact h2.le
  have hmem : s₀ + δ ∈ Metric.ball s₀ (min r s₀) := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hδ
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderφ hbound (convex_ball s₀ _)
    (Metric.mem_ball_self hρ) hmem
  have e : φ (s₀ + δ) - φ s₀ = f z (s₀ + δ) - f z s₀ - δ * D z s₀ := by
    simp only [φ]; ring
  rw [e, Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmv
  exact hmv

end Manifold

section Measure

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {U : Set M}

open Classical in
/-- The class in `L²(U)` of a function (`0` if it is not square integrable on `U`). -/
def hmCmpL2 (μ : Measure M) (U : Set M) (f : M → ℝ) : Lp ℝ 2 (μ.restrict U) :=
  if h : MemLp f 2 (μ.restrict U) then h.toLp f else 0

theorem hmCmpL2_ae {f : M → ℝ} (h : MemLp f 2 (μ.restrict U)) :
    ⇑(hmCmpL2 μ U f) =ᵐ[μ.restrict U] f := by
  simp only [hmCmpL2, h, ↓reduceDIte]
  exact h.coeFn_toLp

/-- A function continuous on the compact closure of `U` is in `L²(U)`. -/
theorem hmCmp_memLp (hU : IsOpen U) (hUc : IsCompact (closure U))
    [IsFiniteMeasure (μ.restrict U)] {f : M → ℝ} (hf : ContinuousOn f (closure U)) :
    MemLp f 2 (μ.restrict U) := by
  obtain ⟨C, hC⟩ := hUc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hU.measurableSet) C
    ((ae_restrict_iff' hU.measurableSet).2
      (Eventually.of_forall fun z hz ↦ hC z (subset_closure hz)))

/-- A continuous function is integrable on a set with compact closure. -/
theorem hmCmp_integrableOn_of_continuous (hμ : IsRiemannianVolume n M μ)
    (hUc : IsCompact (closure U)) {f : M → ℝ} (hf : Continuous f) : IntegrableOn f U μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  exact (hf.continuousOn.integrableOn_compact hUc).mono_set subset_closure

/-- Bounds and integrability of a smooth function on a set with compact closure, in the form used
by `hmKato` and `hmPairing`. -/
theorem hmCmp_bounds (hμ : IsRiemannianVolume n M μ) (hUc : IsCompact (closure U)) {g : M → ℝ}
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) :
    (∃ B : ℝ, ∀ z ∈ U, |g z| ≤ B ∧ ‖rgrad (E := 𝔼 n) g z‖ ≤ B) ∧
      IntegrableOn (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖ ^ 2) U μ ∧
      IntegrableOn (fun z ↦ rlap (𝔼 n) g z ^ 2) U μ := by
  have hsq : Continuous (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖ ^ 2) :=
    (continuous_inner_rgrad hg hg).congr fun z ↦ real_inner_self_eq_norm_sq _
  have hn : Continuous (fun z ↦ ‖rgrad (E := 𝔼 n) g z‖) :=
    (Real.continuous_sqrt.comp hsq).congr fun z ↦ Real.sqrt_sq (norm_nonneg _)
  have hl : Continuous (rlap (𝔼 n) g) := continuous_rlap (hg.of_le (by simp))
  refine ⟨?_, hmCmp_integrableOn_of_continuous hμ hUc hsq,
    hmCmp_integrableOn_of_continuous hμ hUc (hl.pow 2)⟩
  obtain ⟨C₁, hC₁⟩ := hUc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hUc.exists_bound_of_continuousOn hn.continuousOn
  refine ⟨max C₁ C₂, fun z hz ↦ ⟨?_, ?_⟩⟩
  · have := hC₁ z (subset_closure hz)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have := hC₂ z (subset_closure hz)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_right _ _)

end Measure

end RicciGeometry
