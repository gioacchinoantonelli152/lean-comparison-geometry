module

public import RicciGeometry.BV.Cutoff
public import RicciGeometry.BV.DualityLimit
public import RicciGeometry.BV.CoareaLipschitz
public import RicciGeometry.Analysis.SobolevPoincareBallLip

/-!
# The density lemma

* `exists_lipschitzWith_of_locallyLipschitzOn_of_hasCompactSupport`: on a connected extended metric
  space which is locally compact, a locally Lipschitz function with compact support is Lipschitz;
* `exists_smooth_cutoff`: smooth cutoff `ψ ∈ [0,1]`, `ψ = 1` near a compact `K`, supported in a compact
  `S` with `K ⊆ int S`;
* `continuous_norm_rgrad`, `lipschitzWith_of_contMDiff_of_hasCompactSupport`: smooth functions with
  compact support are Lipschitz;
* `sobolev_density`: a Sobolev-type inequality `(∫ |f|^q)^r ≤ A ∫ |∇f| + B ∫ |f|` for
  `C_c^∞(M)` extends to every Lipschitz function with compact support (no completeness of `M`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle IntermediateCurvature Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

namespace RicciGeometry

section Lip

variable {M : Type u} [EMetricSpace M] [LocallyCompactSpace M] [ConnectedSpace M]

/-- **S2.** A locally Lipschitz function with compact support on a connected locally compact
extended metric space is Lipschitz. -/
theorem exists_lipschitzWith_of_locallyLipschitzOn_of_hasCompactSupport {f : M → ℝ}
    (hf : LocallyLipschitzOn univ f) (hc : HasCompactSupport f) : ∃ K : ℝ≥0, LipschitzWith K f := by
  classical
  obtain ⟨S, hS, hTS⟩ := exists_compact_superset hc
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_compact_of_edist_ne_top
    (fun a b ↦ edist_ne_top_of_connected a b) hS (hf.mono (subset_univ _))
  have hcont : Continuous f := continuousOn_univ.1 hf.continuousOn
  obtain ⟨b, hb⟩ := hcont.bounded_above_of_compact_support hc
  obtain ⟨δ, hδ, hth⟩ := hc.exists_thickening_subset_open isOpen_interior hTS
  have hzero : ∀ x, x ∉ S → f x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (interior_subset (hTS h))
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb (Classical.arbitrary M))
  set K' : ℝ≥0 := max K (Real.toNNReal (b / δ)) with hK'
  have key : ∀ x y, x ∈ tsupport f → y ∉ S → edist (f x) (f y) ≤ K' * edist x y := by
    intro x y hx hy
    have hyth : y ∉ thickening δ (tsupport f) := fun h ↦ hy (interior_subset (hth h))
    have h1 : ENNReal.ofReal δ ≤ edist x y := by
      by_contra hlt
      exact hyth ((mem_thickening_iff_exists_edist_lt _ _).2 ⟨x, hx, by rw [edist_comm]; exact not_le.1 hlt⟩)
    rw [hzero y hy, edist_eq_enorm_sub, sub_zero, Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |f x| ≤ ENNReal.ofReal b :=
          ENNReal.ofReal_le_ofReal (by simpa using hb x)
      _ = ENNReal.ofReal (b / δ) * ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hδ.ne']
      _ ≤ K' * edist x y := by
          refine mul_le_mul' ?_ h1
          exact (ENNReal.coe_le_coe.2 (le_max_right _ _) : ((Real.toNNReal (b / δ) : ℝ≥0) : ℝ≥0∞) ≤ K')
  refine ⟨K', fun x y ↦ ?_⟩
  by_cases hxS : x ∈ S
  · by_cases hyS : y ∈ S
    · exact (hK hxS hyS).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _)) le_rfl)
    · by_cases hxT : x ∈ tsupport f
      · exact key x y hxT hyS
      · rw [image_eq_zero_of_notMem_tsupport hxT, hzero y hyS]; simp
  · by_cases hyS : y ∈ S
    · by_cases hyT : y ∈ tsupport f
      · rw [edist_comm, edist_comm x]; exact key y x hyT hxS
      · rw [image_eq_zero_of_notMem_tsupport hyT, hzero x hxS]; simp
    · rw [hzero x hxS, hzero y hyS]; simp

end Lip

section Conv

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

/-- Uniform convergence with supports in a fixed compact set gives convergence of `∫ |g_j|^s`. -/
theorem tendsto_integral_abs_rpow_of_uniform {S : Set X} (hS : IsCompact S) {s : ℝ} (hs : 0 < s)
    {f : X → ℝ} {g : ℕ → X → ℝ} (hgc : ∀ j, Continuous (g j)) {b : ℝ}
    (hb : ∀ x, |f x| ≤ b) (hgS : ∀ j, ∀ x ∉ S, g j x = 0)
    (hgf : ∀ j x, |g j x - f x| ≤ 1 / ((j : ℝ) + 1)) :
    Tendsto (fun j ↦ ∫ x, |g j x| ^ s ∂μ) atTop (𝓝 (∫ x, |f x| ^ s ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence
    (S.indicator (fun _ ↦ (b + 1) ^ s)) (fun j ↦ ?_) ?_ (fun j ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · exact ((hgc j).abs.rpow_const fun _ ↦ Or.inr hs.le).aestronglyMeasurable
  · exact (integrable_indicator_iff hS.measurableSet).2 (integrableOn_const hS.measure_lt_top.ne)
  · refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have h1 : |g j x| ≤ b + 1 := by
        have h2 : 1 / ((j : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        have := abs_sub_abs_le_abs_sub (g j x) (f x)
        linarith [hgf j x, hb x]
      exact Real.rpow_le_rpow (abs_nonneg _) h1 hs.le
    · rw [Set.indicator_of_notMem hx, hgS j x hx]; simp [Real.zero_rpow hs.ne']
  · have h1 : Tendsto (fun j : ℕ ↦ g j x) atTop (𝓝 (f x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by simpa [Real.norm_eq_abs] using hgf j x)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact (h1.abs).rpow_const (Or.inr hs.le)

end Conv

section Smooth

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- A smooth cutoff: `ψ ∈ [0,1]`, `ψ = 1` near the compact `K`, `ψ = 0` outside a compact `S` with
`K ⊆ int S`. -/
theorem exists_smooth_cutoff {K : Set M} (hK : IsCompact K) :
    ∃ (ψ : M → ℝ) (S : Set M), IsCompact S ∧ K ⊆ interior S ∧
      ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ x ∉ S, ψ x = 0) ∧ (∀ᶠ x in 𝓝ˢ K, ψ x = 1) ∧
      ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨S, hS, hKS⟩ := exists_compact_superset hK
  obtain ⟨ψ, h1, h0, hI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, 𝔼 n))
    (n := ⊤) hK.isClosed hKS
  exact ⟨ψ, S, hS, hKS, ψ.contMDiff, h0, h1, hI⟩

/-- A smooth function with compact support has a bounded gradient. -/
theorem exists_bound_norm_rgrad {ψ : M → ℝ} (hψ : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hc : HasCompactSupport ψ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖rgrad (E := 𝔼 n) ψ x‖ ≤ L := by
  have hcs : HasCompactSupport fun x ↦ ‖rgrad (E := 𝔼 n) ψ x‖ :=
    HasCompactSupport.intro hc fun x hx ↦ by
      rw [PDE.rgrad_eq_zero_of_notMem_tsupport hx, norm_zero]
  obtain ⟨L, hL⟩ := (continuous_norm_rgrad hψ).bounded_above_of_compact_support hcs
  exact ⟨L, (norm_nonneg _).trans (hL (Classical.arbitrary M)), fun x ↦ by
    simpa using hL x⟩

/-- Smooth functions with compact support are Lipschitz. -/
theorem exists_lipschitzWith_of_contMDiff {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨L, hL0, hL⟩ := exists_bound_norm_rgrad hf hc
  exact ⟨L.toNNReal, lipschitzWith_of_norm_rgrad_le (E := 𝔼 n) (hf.of_le (by simp)) fun y ↦
    (hL y).trans (by rw [Real.coe_toNNReal _ hL0])⟩

end Smooth

section Approx

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- **Smooth approximation of a compactly supported Lipschitz function** (no completeness): there is
a compact `S` such that for every `ε > 0` there is a smooth `g`, vanishing outside `S`, uniformly
`ε`-close to `f`, whose total gradient norm is `ε`-close to that of `f` (which is integrable). -/
theorem exists_smooth_approx_hasCompactSupport (hμ : IsRiemannianVolume n M μ) {K : ℝ≥0}
    {f : M → ℝ} (hf : LipschitzWith K f) (hc : HasCompactSupport f) :
    ∃ S : Set M, IsCompact S ∧ Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) μ ∧
      ∀ ε : ℝ, 0 < ε → ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x ∉ S, g x = 0) ∧
        (∀ x, |g x - f x| ≤ ε) ∧
        |∫ x, ‖rgrad (E := 𝔼 n) g x‖ ∂μ - ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ| ≤ ε := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨ψ, S, hS, hTS, hψ, hψ0, hψ1, hψI⟩ := exists_smooth_cutoff (n := n) hc
  have hψc : HasCompactSupport ψ := HasCompactSupport.intro hS hψ0
  obtain ⟨L, hL0, hL⟩ := exists_bound_norm_rgrad hψ hψc
  have hSm : MeasurableSet S := hS.measurableSet
  have hSfin : μ S ≠ ⊤ := hS.measure_lt_top.ne
  set m := μ.real S with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  -- `f = ψ f`
  have hfψ : ∀ x, f x = ψ x * f x := fun x ↦ by
    by_cases hx : x ∈ tsupport f
    · rw [(hψ1.self_of_nhdsSet x hx), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hfS : ∀ x ∉ S, f x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (interior_subset (hTS h))
  have hzero_grad : ∀ {u : M → ℝ}, (∀ x ∉ S, u x = 0) → ∀ x ∉ S, rgrad (E := 𝔼 n) u x = 0 :=
    fun {u} hu x hx ↦ by
      have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hS.isClosed.isOpen_compl.mem_nhds hx) fun z hz ↦ hu z hz
      rw [rgrad_congr hev]; exact rgrad_const 0 x
  have hfd : ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f x := by
    have := ae_mdifferentiableAt_of_locallyLipschitzOn hμ isOpen_univ
      (hf.locallyLipschitz.locallyLipschitzOn (s := univ))
    rwa [Measure.restrict_univ] at this
  obtain ⟨b, hb⟩ := (hf.continuous).bounded_above_of_compact_support hc
  -- the claim for each `δ`
  have claim : ∀ δ : ℝ, 0 < δ → ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ x ∉ S, g x = 0) ∧ (∀ x, |g x - f x| ≤ δ) ∧
      IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) S μ ∧
      ∫ x in S, |‖rgrad (E := 𝔼 n) g x‖ - ‖rgrad (E := 𝔼 n) f x‖| ∂μ ≤
        δ * L * m + √δ * (m + 1) / 2 ∧
      IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) g x‖) S μ := by
    intro δ hδ
    obtain ⟨β, hβ, -, hβS, hβi, hβL⟩ := exists_smooth_approx_lipschitz (n := n) hμ hf hS hδ
    set g : M → ℝ := fun x ↦ ψ x * β x with hgd
    have hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ g := hψ.mul hβ
    have hgS : ∀ x ∉ S, g x = 0 := fun x hx ↦ by simp [hgd, hψ0 x hx]
    have hgf : ∀ x, |g x - f x| ≤ δ := fun x ↦ by
      by_cases hx : x ∈ S
      · have e : g x - f x = ψ x * (β x - f x) := by
          simp only [hgd]; rw [mul_sub, ← hfψ x]
        rw [e, abs_mul, abs_of_nonneg (hψI x).1]
        calc ψ x * |β x - f x| ≤ 1 * δ :=
              mul_le_mul (hψI x).2 (hβS x hx) (abs_nonneg _) zero_le_one
          _ = δ := one_mul _
      · rw [hgS x hx, hfS x hx]; simpa using hδ.le
    have hh := integral_le_sqrt_of_sq hSfin
      (h := fun y ↦ ‖rgrad (E := 𝔼 n) β y - rgrad (E := 𝔼 n) f y‖) (fun _ ↦ norm_nonneg _)
      (by
        have := Real.continuous_sqrt.comp_aestronglyMeasurable
          (aestronglyMeasurable_norm_rgrad_sub_sq (n := n) β f (μ := μ.restrict S))
        refine this.congr (Eventually.of_forall fun x ↦ ?_)
        simp [Real.sqrt_sq (norm_nonneg _)])
      hβi hδ hβL
    have hgint : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) g x‖) S μ :=
      (continuous_norm_rgrad hg).continuousOn.integrableOn_compact hS
    have hbound : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) β x - rgrad (E := 𝔼 n) f x‖ + δ * L) S μ :=
      hh.1.add (integrableOn_const hSfin)
    have hae : ∀ᵐ x ∂μ.restrict S, |‖rgrad (E := 𝔼 n) g x‖ - ‖rgrad (E := 𝔼 n) f x‖| ≤
        ‖rgrad (E := 𝔼 n) β x - rgrad (E := 𝔼 n) f x‖ + δ * L := by
      filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae hfd] with x hxS hxf
      have hψd : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ψ x := (hψ x).mdifferentiableAt (by simp)
      have hβd : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) β x := (hβ x).mdifferentiableAt (by simp)
      have e1 : rgrad (E := 𝔼 n) g x = ψ x • rgrad (E := 𝔼 n) β x + β x • rgrad (E := 𝔼 n) ψ x :=
        rgrad_mul hψd hβd
      have e2 : rgrad (E := 𝔼 n) f x = ψ x • rgrad (E := 𝔼 n) f x + f x • rgrad (E := 𝔼 n) ψ x := by
        have := rgrad_mul (E := 𝔼 n) hψd hxf
        rwa [show (fun z ↦ ψ z * f z) = f from funext fun z ↦ (hfψ z).symm] at this
      have e3 : rgrad (E := 𝔼 n) g x - rgrad (E := 𝔼 n) f x =
          ψ x • (rgrad (E := 𝔼 n) β x - rgrad (E := 𝔼 n) f x) +
            (β x - f x) • rgrad (E := 𝔼 n) ψ x := by
        conv_lhs => rw [e1, e2]
        simp only [smul_sub, sub_smul]; abel
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [e3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hψI x).1]
      have h1 : ψ x * ‖rgrad (E := 𝔼 n) β x - rgrad (E := 𝔼 n) f x‖ ≤
          ‖rgrad (E := 𝔼 n) β x - rgrad (E := 𝔼 n) f x‖ := by
        nlinarith [(hψI x).2, norm_nonneg (rgrad (E := 𝔼 n) β x - rgrad (E := 𝔼 n) f x)]
      have h2 : |β x - f x| * ‖rgrad (E := 𝔼 n) ψ x‖ ≤ δ * L :=
        mul_le_mul (hβS x hxS) (hL x) (norm_nonneg _) hδ.le
      linarith
    have hfint : IntegrableOn (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) S μ := by
      refine (hgint.add hbound).mono' (aestronglyMeasurable_norm_rgrad (n := n) f) ?_
      filter_upwards [hae] with x hx
      rw [norm_norm]
      have := abs_norm_sub_norm_le (rgrad (E := 𝔼 n) g x) (rgrad (E := 𝔼 n) f x)
      have h3 := neg_abs_le (‖rgrad (E := 𝔼 n) g x‖ - ‖rgrad (E := 𝔼 n) f x‖)
      simp only [Pi.add_apply]
      linarith
    refine ⟨g, hg, hgS, hgf, hfint, ?_, hgint⟩
    calc ∫ x in S, |‖rgrad (E := 𝔼 n) g x‖ - ‖rgrad (E := 𝔼 n) f x‖| ∂μ
        ≤ ∫ x in S, (‖rgrad (E := 𝔼 n) β x - rgrad (E := 𝔼 n) f x‖ + δ * L) ∂μ :=
          integral_mono_ae ((hgint.sub hfint).abs) hbound hae
      _ = ∫ x in S, ‖rgrad (E := 𝔼 n) β x - rgrad (E := 𝔼 n) f x‖ ∂μ + δ * L * m := by
          rw [integral_add hh.1 (integrableOn_const hSfin), setIntegral_const, smul_eq_mul, hm]
          ring
      _ ≤ δ * L * m + √δ * (m + 1) / 2 := by linarith [hh.2]
  obtain ⟨g1, -, -, -, hfint1, -⟩ := claim 1 one_pos
  have hfI : Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) f x‖) μ := by
    refine (integrableOn_iff_integrable_of_support_subset (s := S) ?_).1 hfint1
    intro x hx
    by_contra hxS
    exact hx (by simp [hzero_grad hfS x hxS])
  refine ⟨S, hS, hfI, fun ε hε ↦ ?_⟩
  -- choose `δ`
  have hcont : Continuous fun δ : ℝ ↦ δ * L * m + √δ * (m + 1) / 2 := by fun_prop
  have h0 : (fun δ : ℝ ↦ δ * L * m + √δ * (m + 1) / 2) 0 = 0 := by simp
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (δ * L * m + √δ * (m + 1) / 2 < ε ∧ δ < ε) ∧ 0 < δ := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine Filter.Eventually.and ?_ (gt_mem_nhds hε)
    exact hcont.continuousAt.eventually (gt_mem_nhds (by rw [h0]; exact hε))
  obtain ⟨δ, ⟨⟨hδ1, hδ2⟩, hδ⟩⟩ := hev.exists
  obtain ⟨g, hg, hgS, hgf, hfintS, hint, hgintS⟩ := claim δ hδ
  refine ⟨g, hg, hgS, fun x ↦ (hgf x).trans hδ2.le, ?_⟩
  have hg0 : ∀ x ∉ S, ‖rgrad (E := 𝔼 n) g x‖ = 0 := fun x hx ↦ by rw [hzero_grad hgS x hx, norm_zero]
  have hf0 : ∀ x ∉ S, ‖rgrad (E := 𝔼 n) f x‖ = 0 := fun x hx ↦ by rw [hzero_grad hfS x hx, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hf0, ← integral_sub hgintS hfintS]
  refine (abs_integral_le_integral_abs).trans ?_
  exact hint.trans hδ1.le

end Approx

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- **Density lemma**: if the Sobolev-type inequality
`(∫ |g|^q)^r ≤ A ∫ |∇g| + B ∫ |g|` holds for all `g ∈ C_c^∞(M)` (any real `A`, `B`, `q > 0`, `r ≥ 0`),
then it holds for every Lipschitz `f` with compact support. No completeness of `M`. -/
theorem sobolev_density (hμ : IsRiemannianVolume n M μ) {A B q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r)
    (h : ∀ g : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) ∞ g → HasCompactSupport g →
      (∫ x, |g x| ^ q ∂μ) ^ r ≤
        A * ∫ x, ‖rgrad (E := 𝔼 n) g x‖ ∂μ + B * ∫ x, |g x| ∂μ)
    {K : ℝ≥0} {f : M → ℝ} (hf : LipschitzWith K f) (hc : HasCompactSupport f) :
    (∫ x, |f x| ^ q ∂μ) ^ r ≤
      A * ∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ + B * ∫ x, |f x| ∂μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨S, hS, -, happ⟩ := exists_smooth_approx_hasCompactSupport hμ hf hc
  choose g hg hgS hgf hgr using fun j : ℕ ↦ happ (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨b, hb⟩ := (hf.continuous).bounded_above_of_compact_support hc
  have hb' : ∀ x, |f x| ≤ b := fun x ↦ by simpa using hb x
  have hgc : ∀ j, Continuous (g j) := fun j ↦ (hg j).continuous
  have t1 := tendsto_integral_abs_rpow_of_uniform (μ := μ) hS hq hgc hb' hgS hgf
  have t3 := tendsto_integral_abs_rpow_of_uniform (μ := μ) hS one_pos hgc hb' hgS hgf
  simp only [Real.rpow_one] at t3
  have t2 : Tendsto (fun j ↦ ∫ x, ‖rgrad (E := 𝔼 n) (g j) x‖ ∂μ) atTop
      (𝓝 (∫ x, ‖rgrad (E := 𝔼 n) f x‖ ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by simpa [Real.norm_eq_abs] using hgr j)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto_of_tendsto (t1.rpow_const (Or.inr hr)) ((t2.const_mul A).add (t3.const_mul B))
    (Eventually.of_forall fun j ↦ h (g j) (hg j) (HasCompactSupport.intro hS (hgS j)))

end Main

end RicciGeometry
