module

public import IntermediateCurvature.PDE.Poisson3

/-!
# The Poisson Dirichlet problem: conclusion

* `IsPoissonSeq.integral_mul_rlap_eq`: `∫ (lim φ_k) Δf dμ = c ∫ f dμ` for test functions `f`.
* `rlap_eq_of_weak`: a function smooth on `U`, a.e. equal there to a weak solution of `Δw = c`,
  satisfies `Δw = c` on `U`.
* `exists_poisson_interior`: a smooth solution of `Δw = c` on `U` (no boundary condition), for
  `U` open with compact closure and a Poincaré inequality.
* **`exists_poisson_dirichlet`**: for `U` open, `closure U` compact and `≠ M` (`M` connected),
  `h` smooth and `c : ℝ`, there is `v` smooth on `U`, `Δv = c` on `U`, `v - h ∈ H¹₀(U)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Additivity of the Laplacian at a point. -/
theorem rlap_add_apply {f g : M → ℝ} {x : M} (hf : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 g x) :
    rlap (𝔼 n) (f + g) x = rlap (𝔼 n) f x + rlap (𝔼 n) g x := by
  have hgr : rgrad (E := 𝔼 n) (f + g) =ᶠ[𝓝 x] rgrad (E := 𝔼 n) f + rgrad (E := 𝔼 n) g := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hf,
      (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hg] with z hz1 hz2
    exact rgrad_add (hz1.mdifferentiableAt two_ne_zero) (hz2.mdifferentiableAt two_ne_zero)
  have hGf := contMDiffAt_rgrad (E := 𝔼 n) (k := 1) le_rfl hf
  have hGg := contMDiffAt_rgrad (E := 𝔼 n) (k := 1) le_rfl hg
  rw [rlap_eq, rdiv_congr (mdifferentiableAt_rgrad (hf.add hg))
    ((hGf.add_section hGg).mdifferentiableAt one_ne_zero) hgr,
    rdiv_add (hGf.mdifferentiableAt one_ne_zero) (hGg.mdifferentiableAt one_ne_zero),
    rlap_eq, rlap_eq]

variable {U : Set M} {c C : ℝ} {φ : ℕ → M → ℝ}

/-- **Weak Poisson equation** for `lim φ_k`. -/
theorem IsPoissonSeq.integral_mul_rlap_eq [SigmaCompactSpace M]
    (hμ : IsRiemannianVolume n M μ) (hD : IsPoissonSeq (n := n) μ U c C φ) (hC : 0 ≤ C)
    {f : M → ℝ} (hf : IsTestFnOn (𝔼 n) U f) :
    ∫ z, limFn φ z * rlap (𝔼 n) f z ∂μ = c * ∫ z, f z ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set K := tsupport f with hKdef
  have hK : IsCompact K := hf.2.1
  have hθc : Continuous (rlap (𝔼 n) f) := continuous_rlap (hf.1.of_le (by simp))
  have hθ0 : ∀ x ∉ K, rlap (𝔼 n) f x = 0 := fun x hx ↦ rlap_eq_zero_of_notMem_tsupport hx
  obtain ⟨Λ, hΛ⟩ := hθc.bounded_above_of_compact_support (HasCompactSupport.intro hK hθ0)
  have hk : ∀ k, ∫ z, φ k z * rlap (𝔼 n) f z ∂μ = -dirE (n := n) μ (φ k) f := fun k ↦
    integral_mul_rlap hμ ((hD.1 k).1.of_le (by simp)) (hf.1.of_le (by simp)) (hD.1 k).2.1
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  obtain ⟨hae, hL2⟩ := hD.l2 hμ hC
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hL2K : Tendsto (fun k ↦ eLpNorm (φ k - limFn φ) 2 (μ.restrict K)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2 (fun _ ↦ bot_le)
      fun k ↦ eLpNorm_mono_measure _ Measure.restrict_le_self
  have hmk : ∀ k, MemLp (φ k) 2 (μ.restrict K) := fun k ↦ by
    obtain ⟨B, hB⟩ := (hD.1 k).1.continuous.bounded_above_of_compact_support (hD.1 k).2.1
    exact MemLp.of_bound (hD.1 k).1.continuous.aestronglyMeasurable B (Eventually.of_forall hB)
  have hml : MemLp (limFn φ) 2 (μ.restrict K) :=
    memLp_of_tendsto_eLpNorm hmk (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hmk k).aestronglyMeasurable) (ae_restrict_of_ae hae)) hL2K
  have hlim := tendsto_integral_inner_of_tendsto_eLpNorm hmk hml hθc.aestronglyMeasurable hΛ hL2K
  simp_rw [real_inner_eq_mul] at hlim
  have hsK : ∀ g : M → ℝ, ∫ z in K, g z * rlap (𝔼 n) f z ∂μ = ∫ z, g z * rlap (𝔼 n) f z ∂μ :=
    fun g ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hθ0 x hx]
  simp_rw [hsK, hk] at hlim
  have h2 : Tendsto (fun k ↦ -dirE (n := n) μ (φ k) f) atTop (𝓝 (c * ∫ z, f z ∂μ)) := by
    have := (tendsto_const_nhds (x := c * ∫ z, f z ∂μ)).sub (hD.2.2.2 f hf)
    simp only [sub_zero, sub_add_cancel_left] at this
    exact this
  exact tendsto_nhds_unique hlim h2

/-- A function smooth on `U`, a.e. equal on `U` to a weak solution of `Δw = c`, solves `Δw = c`. -/
theorem rlap_eq_of_weak [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hU : IsOpen U) {u F : M → ℝ} (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u U)
    (hae : ∀ᵐ z ∂μ, z ∈ U → u z = F z)
    (hweak : ∀ f, IsTestFnOn (𝔼 n) U f → ∫ z, F z * rlap (𝔼 n) f z ∂μ = c * ∫ z, f z ∂μ) :
    ∀ z ∈ U, rlap (𝔼 n) u z = c := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have := isOpenPosMeasure_of_isRiemannianVolume hμ
  intro z hz
  obtain ⟨η, hη, hηc, hηU, -, W, hWo, hzW, hη1⟩ :=
    exists_cutoff_manifold (E := 𝔼 n) isCompact_singleton hU (singleton_subset_iff.2 hz)
  have hWU : W ⊆ U := fun x hx ↦ hηU (subset_tsupport _ (by simp [hη1 x hx]))
  set v : M → ℝ := fun x ↦ η x * u x with hvdef
  have hv : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v := contMDiff_mul_of_tsupport hU hη hηU hu
  have hvc : HasCompactSupport v := hηc.mul_right
  have hvu : ∀ x ∈ W, v x = u x := fun x hx ↦ by simp [hvdef, hη1 x hx]
  have hΔc : Continuous fun x ↦ rlap (𝔼 n) v x - c :=
    (continuous_rlap (hv.of_le (by simp))).sub continuous_const
  have hW0 : ∀ᵐ x ∂μ, x ∈ W → rlap (𝔼 n) v x - c = 0 := by
    refine hWo.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (I := 𝓘(ℝ, 𝔼 n))
      (hΔc.locallyIntegrable.locallyIntegrableOn _) fun g hg hgc hgW ↦ ?_
    have g1 := integral_mul_rlap hμ (hg.of_le (by simp)) (hv.of_le (by simp)) hgc
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have g2 := integral_mul_rlap hμ (hv.of_le (by simp)) (hg.of_le (by simp)) hvc
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have g3 : ∫ x, v x * rlap (𝔼 n) g x ∂μ = ∫ x, F x * rlap (𝔼 n) g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      by_cases hxg : x ∈ tsupport g
      · rw [hvu x (hgW hxg), hx (hWU (hgW hxg))]
      · simp [rlap_eq_zero_of_notMem_tsupport hxg]
    have g4 := hweak g ⟨hg, hgc, hgW.trans hWU⟩
    have g5 : ∫ x, ⟪rgrad (E := 𝔼 n) g x, rgrad (E := 𝔼 n) v x⟫ ∂μ =
        ∫ x, ⟪rgrad (E := 𝔼 n) v x, rgrad (E := 𝔼 n) g x⟫ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have hi1 : Integrable (fun x ↦ g x * rlap (𝔼 n) v x) μ :=
      (hg.continuous.mul (continuous_rlap (hv.of_le (by simp)))).integrable_of_hasCompactSupport
        hgc.mul_right
    have hi2 : Integrable g μ := hg.continuous.integrable_of_hasCompactSupport hgc
    have e : (fun x ↦ g x • (rlap (𝔼 n) v x - c)) = fun x ↦ g x * rlap (𝔼 n) v x - g x * c := by
      funext x; rw [smul_eq_mul, mul_sub]
    rw [e, integral_sub hi1 (hi2.mul_const c), integral_mul_const, g1, g5, ← g2, g3, g4]
    ring
  have hWeq : EqOn (fun x ↦ rlap (𝔼 n) v x - c) 0 W :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hWo.measurableSet).2 hW0) hWo
      hΔc.continuousOn continuousOn_const
  have hloc : u =ᶠ[𝓝 z] v := by
    filter_upwards [hWo.mem_nhds (hzW (mem_singleton z))] with x hx
    exact (hvu x hx).symm
  rw [rlap_congr ((hv z).of_le (by simp)) hloc]
  have := hWeq (hzW (mem_singleton z))
  simp only [Pi.zero_apply] at this
  linarith

/-- **Interior Poisson solution**: `Δw = c` on `U`, `w` smooth on `U`. -/
theorem exists_poisson_interior [SigmaCompactSpace M] (hμ : IsRiemannianVolume n M μ)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hP : DirichletPoincare (n := n) μ U C)
    (hC : 0 ≤ C) (c : ℝ) :
    ∃ w : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ w U ∧ ∀ x ∈ U, rlap (𝔼 n) w x = c := by
  obtain ⟨φ, hD⟩ := exists_isPoissonSeq hμ hU hUc hP hC c
  choose ũ hũ using fun x₀ ↦ hD.exists_smooth_chart hμ hU hC x₀
  have hR : IsChartRep U (limFn φ) ũ := fun x₀ ↦ hũ x₀
  exact ⟨glueFn ũ, contMDiffOn_glueFn hμ hR hU,
    rlap_eq_of_weak hμ hU (contMDiffOn_glueFn hμ hR hU) (ae_glueFn hμ hR hU)
      fun f hf ↦ hD.integral_mul_rlap_eq hμ hC hf⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A larger open set: `closure U ⊆ U'`, `closure U'` compact and `≠ M`. -/
theorem exists_open_superset_closure [LocallyCompactSpace M] (hUc : IsCompact (closure U))
    (hUM : closure U ≠ univ) :
    ∃ U' : Set M, IsOpen U' ∧ closure U ⊆ U' ∧ IsCompact (closure U') ∧ closure U' ≠ univ := by
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 hUM
  obtain ⟨L, hLc, hUL, hLp⟩ := exists_compact_between hUc (isOpen_compl_singleton (x := p))
    fun z hz hzp ↦ hp (by rw [mem_singleton_iff.1 hzp] at hz; exact hz)
  have hcl : closure (interior L) ⊆ L := closure_minimal interior_subset hLc.isClosed
  refine ⟨interior L, isOpen_interior, hUL, hLc.of_isClosed_subset isClosed_closure hcl,
    fun h ↦ hLp (hcl (h ▸ mem_univ p)) (mem_singleton p)⟩

/-- **The Poisson Dirichlet problem.** Let `M` be a connected Riemannian manifold with Riemannian
volume `μ`, `U ⊆ M` open with compact closure `closure U ≠ M`, `h` smooth and `c : ℝ`. Then there
is `v`, smooth on `U` with `Δv = c` on `U`, such that `v - h ∈ H¹₀(U)`. -/
theorem exists_poisson_dirichlet [ConnectedSpace M] (hμ : IsRiemannianVolume n M μ)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUM : closure U ≠ univ) {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) (c : ℝ) :
    ∃ v : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v U ∧ (∀ x ∈ U, rlap (𝔼 n) v x = c) ∧
      IsH10Limit (n := n) μ U (v - h) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨U', hU', hUU', hU'c, hU'M⟩ := exists_open_superset_closure hUc hUM
  obtain ⟨C, hC, hP⟩ := dirichletPoincare_of_closure_ne_univ hμ hU'c hU'M
  obtain ⟨w, hw, hΔw⟩ := exists_poisson_interior hμ hU' hU'c hP hC c
  obtain ⟨η, hη, -, hηU', -, W, hWo, hUW, hη1⟩ :=
    exists_cutoff_manifold (E := 𝔼 n) hUc hU' hUU'
  set P : M → ℝ := fun x ↦ η x * w x with hPdef
  have hPs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ P := contMDiff_mul_of_tsupport hU' hη hηU' hw
  have hΔP : ∀ x ∈ U, rlap (𝔼 n) P x = c := by
    intro x hx
    have hxU' : x ∈ U' := hUU' (subset_closure hx)
    have hev : P =ᶠ[𝓝 x] w := by
      filter_upwards [hWo.mem_nhds (hUW (subset_closure hx))] with y hy
      simp [hPdef, hη1 y hy]
    rw [rlap_congr ((hw.contMDiffAt (hU'.mem_nhds hxU')).of_le (by simp)) hev]
    exact hΔw x hxU'
  obtain ⟨u, hu, hΔu, hH⟩ := exists_harmonic_dirichlet hμ hU hUc hUM (hh.sub hPs)
  refine ⟨u + P, hu.add hPs.contMDiffOn, fun x hx ↦ ?_, ?_⟩
  · rw [rlap_add_apply ((hu.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
      ((hPs x).of_le (by simp)), hΔu x hx, hΔP x hx, zero_add]
  · have e : u + P - h = u - (h - P) := by abel
    rw [e]
    exact hH

end IntermediateCurvature.PDE
