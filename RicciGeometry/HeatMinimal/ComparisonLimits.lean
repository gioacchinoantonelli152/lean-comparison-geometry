module

public import RicciGeometry.HeatMinimal.ComparisonFlow

/-!
# Comparison theorem: the two endpoint limits

With `Φ(s) = ∫_U p(z, x, t - s) f(z, s) dz` monotone on `(0, t)` (`hmCmp_monotone`):

* `hmCmp_lower`: `p(y, x, t) ≤ Φ(s₁)`. For `ε > 0` and a cutoff `χ ≤ 1` with `χ(y) = 1` and compact
  support in `U`, `Φ(s) ≥ ∫ f(·, s) χ (p(·, x, t) - ε)` for small `s` (uniform continuity of `p` on
  `tsupport χ`), and the right side tends to `p(y, x, t) - ε` by the initial condition of `f`.
* `hmCmp_upper`: `Φ(s₁) ≤ f(x, t)`. For `ε > 0`, `f(z, s) ≤ (f(x,t) + ε) φ(z) + C (1 - φ(z))` near
  `s = t` with a cutoff `φ` at `x`, and `∫_U p(z, x, τ) dz ≤ 1`, `∫ p(z, x, τ) φ(z) dz → 1` as
  `τ → 0⁺` (interior initial condition of `p`).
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

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}
  [ConnectedSpace M] [SigmaCompactSpace M]

/-- **Lower endpoint**: `p(y, x, t) ≤ Φ(s₁)`. -/
theorem hmCmp_lower (E : HmEig hμ hU) (hUc : IsCompact (closure U)) {x y : M} (hx : x ∈ U)
    (hy : y ∈ U) {t : ℝ} (ht : 0 < t) (hnn : ∀ w σ, 0 ≤ hmHeatKerE E w x σ) {f : M → ℝ → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ f q.1 q.2)
      (univ ×ˢ Ioi 0))
    (hf0 : ∀ z s, 0 < s → 0 ≤ f z s)
    (hinit : ∀ φ, IsTestFnOn (𝔼 n) U φ →
      Tendsto (fun s ↦ ∫ z, f z s * φ z ∂μ) (𝓝[>] 0) (𝓝 (φ y)))
    (hmono : MonotoneOn (fun s ↦ ∫ z in U, hmHeatKerE E z x (t - s) * f z s ∂μ) (Ioo 0 t))
    {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo 0 t) :
    hmHeatKerE E y x t ≤ ∫ z in U, hmHeatKerE E z x (t - s₁) * f z s₁ ∂μ := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hUm := hU.measurableSet
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨χ, hχs, hχc, hχU, hχ01, V, -, hyV, hχ1⟩ := exists_cutoff_manifold (E := 𝔼 n)
    (isCompact_singleton (x := y)) hU (singleton_subset_iff.2 hy)
  have hχy : χ y = 1 := hχ1 y (hyV rfl)
  set ψ : M → ℝ := fun z ↦ χ z * (hmHeatKerE E z x t - ε) with hψdef
  have hψ : IsTestFnOn (𝔼 n) U ψ :=
    ⟨contMDiff_mul_of_tsupport hU hχs hχU ((hmCmp_slice_smooth E x ht).sub contMDiffOn_const),
      hχc.mul_right, tsupport_mul_subset_left.trans hχU⟩
  have hψ0 : ∀ z, z ∉ U → ψ z = 0 := fun z hz ↦ by
    have : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hχU h')
    simp [ψ, this]
  have hT := hinit ψ hψ
  have hψy : ψ y = hmHeatKerE E y x t - ε := by simp [ψ, hχy]
  rw [hψy] at hT
  -- uniform closeness of `p(·, x, t - s)` to `p(·, x, t)` on `tsupport χ`
  have hU1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ tsupport χ,
      hmHeatKerE E z x t - ε < hmHeatKerE E z x (t - s) := by
    refine IsCompact.eventually_forall_of_forall_eventually hχc
      (P := fun s z ↦ hmHeatKerE E z x t - ε < hmHeatKerE E z x (t - s)) fun z hz ↦ ?_
    have hzU := hχU hz
    have hc : ContinuousAt (fun q : (M × M) × ℝ ↦ hmHeatKerE E q.1.1 q.1.2 q.2) ((z, x), t) :=
      (hmHeatKerE_smooth E).continuousOn.continuousAt
        (((hU.prod hU).prod isOpen_Ioi).mem_nhds ⟨⟨hzU, hx⟩, ht⟩)
    have hm : Tendsto (fun p : ℝ × M ↦ ((p.2, x), t - p.1)) (𝓝 (0, z)) (𝓝 ((z, x), t)) := by
      have hcm : Continuous (fun p : ℝ × M ↦ ((p.2, x), t - p.1)) := by fun_prop
      have := hcm.tendsto ((0 : ℝ), z)
      simp only [sub_zero] at this
      exact this
    have hm2 : Tendsto (fun p : ℝ × M ↦ ((p.2, x), t)) (𝓝 (0, z)) (𝓝 ((z, x), t)) := by
      have hcm : Continuous (fun p : ℝ × M ↦ ((p.2, x), t)) := by fun_prop
      exact hcm.tendsto ((0 : ℝ), z)
    have h3 := (hc.tendsto.comp hm).sub (hc.tendsto.comp hm2)
    rw [sub_self] at h3
    filter_upwards [h3.eventually (lt_mem_nhds (show -ε < 0 by linarith))] with p hp
    simp only [Function.comp] at hp
    linarith
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ z, f z s * ψ z ∂μ ≤
      ∫ z in U, hmHeatKerE E z x (t - s₁) * f z s₁ ∂μ := by
    filter_upwards [nhdsWithin_le_nhds hU1, Ioo_mem_nhdsGT hs₁.1] with s hs hsI
    have hs0 : 0 < s := hsI.1
    have hint1 : IntegrableOn (fun z ↦ f z s * ψ z) U μ :=
      (((hmCmp_slice hf hs0).continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport
        hψ.2.1.mul_left).integrableOn
    have hint2 := hmCmp_integrableOn E hUc x (show 0 < t - s by linarith [hsI.2, hs₁.2])
      (hmCmp_slice hf hs0).continuous.continuousOn
    calc ∫ z, f z s * ψ z ∂μ = ∫ z in U, f z s * ψ z ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
            rw [hψ0 z hz, mul_zero]).symm
      _ ≤ ∫ z in U, hmHeatKerE E z x (t - s) * f z s ∂μ := by
          refine setIntegral_mono_on hint1 hint2 hUm fun z _ ↦ ?_
          have hfz := hf0 z s hs0
          have hpz := hnn z (t - s)
          obtain ⟨hχ0, hχ1'⟩ := hχ01 z
          by_cases hz' : z ∈ tsupport χ
          · have h1 := (hs z hz').le
            calc f z s * ψ z = f z s * (χ z * (hmHeatKerE E z x t - ε)) := rfl
              _ ≤ f z s * (χ z * hmHeatKerE E z x (t - s)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ0) hfz
              _ ≤ f z s * (1 * hmHeatKerE E z x (t - s)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχ1' hpz) hfz
              _ = hmHeatKerE E z x (t - s) * f z s := by ring
          · have : χ z = 0 := image_eq_zero_of_notMem_tsupport hz'
            simp only [ψ, this, zero_mul, mul_zero]
            exact mul_nonneg hpz hfz
      _ ≤ ∫ z in U, hmHeatKerE E z x (t - s₁) * f z s₁ ∂μ :=
          hmono ⟨hs0, by linarith [hsI.2, hs₁.2]⟩ hs₁ hsI.2.le
  have := le_of_tendsto hT hev
  linarith

/-- `s ↦ t - s` maps `𝓝[<] t` to `𝓝[>] 0`. -/
theorem hmCmp_tendsto_sub (t : ℝ) : Tendsto (fun s ↦ t - s) (𝓝[<] t) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s ↦ t - s) (𝓝 t) (𝓝 (t - t)) :=
      (continuous_const.sub continuous_id).tendsto t
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.2 hs

/-- **Upper endpoint**: `Φ(s₁) ≤ f(x, t)`. -/
theorem hmCmp_upper (E : HmEig hμ hU) (hUc : IsCompact (closure U)) {x : M} (hx : x ∈ U)
    {t : ℝ} (ht : 0 < t) (hnn : ∀ w σ, 0 ≤ hmHeatKerE E w x σ)
    (hmass : ∀ σ, 0 < σ → ∫ z in U, hmHeatKerE E z x σ ∂μ ≤ 1) {f : M → ℝ → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ f q.1 q.2)
      (univ ×ˢ Ioi 0))
    (hf0 : ∀ z s, 0 < s → 0 ≤ f z s)
    (hmono : MonotoneOn (fun s ↦ ∫ z in U, hmHeatKerE E z x (t - s) * f z s ∂μ) (Ioo 0 t))
    {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo 0 t) :
    ∫ z in U, hmHeatKerE E z x (t - s₁) * f z s₁ ∂μ ≤ f x t := by
  have hUm := hU.measurableSet
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcf : ContinuousAt (fun q : M × ℝ ↦ f q.1 q.2) (x, t) :=
    hf.continuousOn.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht⟩)
  have hev : {q : M × ℝ | f q.1 q.2 < f x t + ε} ∈ 𝓝 (x, t) :=
    hcf.eventually (gt_mem_nhds (by linarith))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨φ, hφs, hφc, hφO, hφ01, V, -, hxV, hφ1⟩ := exists_cutoff_manifold (E := 𝔼 n)
    (isCompact_singleton (x := x)) (isOpen_interior.inter hU)
    (singleton_subset_iff.2 ⟨mem_interior_iff_mem_nhds.2 hu, hx⟩)
  have hφt : IsTestFnOn (𝔼 n) U φ := ⟨hφs, hφc, hφO.trans inter_subset_right⟩
  have hφx : φ x = 1 := hφ1 x (hxV rfl)
  have hφ0 : ∀ z, z ∉ u → φ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hz (interior_subset (hφO h').1)
  obtain ⟨C₀, hC₀⟩ := (hUc.prod (isCompact_Icc (a := t / 2) (b := t))).exists_bound_of_continuousOn
    (hf.continuousOn.mono fun q hq ↦ ⟨trivial, lt_of_lt_of_le (by linarith) hq.2.1⟩)
  set C := max C₀ (f x t + ε) with hCdef
  have hC : 0 ≤ C := (by linarith [hf0 x t ht] : (0 : ℝ) ≤ f x t + ε).trans (le_max_right _ _)
  set A : ℝ → ℝ := fun s ↦ ∫ z in U, hmHeatKerE E z x (t - s) * φ z ∂μ with hAdef
  have hA : Tendsto A (𝓝[<] t) (𝓝 1) := by
    have h0 := hmHeatKerE_initial E hx hφt
    rw [hφx] at h0
    refine (h0.comp (hmCmp_tendsto_sub t)).congr fun s ↦ ?_
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hφt.2.2 h'), mul_zero]).symm
  have hB : Tendsto (fun s ↦ (f x t + ε - C) * A s + C) (𝓝[<] t)
      (𝓝 ((f x t + ε - C) * 1 + C)) := (hA.const_mul _).add_const C
  have hev2 : ∀ᶠ s in 𝓝[<] t, ∫ z in U, hmHeatKerE E z x (t - s₁) * f z s₁ ∂μ ≤
      (f x t + ε - C) * A s + C := by
    filter_upwards [nhdsWithin_le_nhds hv,
      Ioo_mem_nhdsLT (show max s₁ (t / 2) < t from max_lt hs₁.2 (by linarith))] with s hsv hsI
    have hs1s : s₁ ≤ s := (le_max_left _ _).trans hsI.1.le
    have hsh : t / 2 ≤ s := (le_max_right _ _).trans hsI.1.le
    have hst : s < t := hsI.2
    have hs0 : 0 < s := by linarith
    have hτ : 0 < t - s := by linarith
    have hI1 : IntegrableOn (fun z ↦ hmHeatKerE E z x (t - s) * φ z) U μ :=
      hmCmp_integrableOn E hUc x hτ hφs.continuous.continuousOn
    have hI2 : IntegrableOn (fun z ↦ hmHeatKerE E z x (t - s)) U μ := by
      simpa using hmCmp_integrableOn E hUc x hτ (g := fun _ ↦ (1 : ℝ)) continuousOn_const
    have hI3 : IntegrableOn (fun z ↦ hmHeatKerE E z x (t - s) *
        ((f x t + ε) * φ z + C * (1 - φ z))) U μ :=
      hmCmp_integrableOn E hUc x hτ ((continuous_const.mul hφs.continuous).add
        (continuous_const.mul (continuous_const.sub hφs.continuous))).continuousOn
    have hpt : ∀ z ∈ U, f z s ≤ (f x t + ε) * φ z + C * (1 - φ z) := by
      intro z hz
      have hfC : f z s ≤ C := by
        have h1 := hC₀ (z, s) ⟨subset_closure hz, ⟨hsh, hst.le⟩⟩
        rw [Real.norm_eq_abs] at h1
        exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
      obtain ⟨h0φ, h1φ⟩ := hφ01 z
      by_cases hzu : z ∈ u
      · have hlt : f z s < f x t + ε := by simpa using huv (Set.mk_mem_prod hzu hsv)
        nlinarith [mul_nonneg h0φ (sub_nonneg.2 hlt.le),
          mul_nonneg (sub_nonneg.2 h1φ) (sub_nonneg.2 hfC)]
      · rw [hφ0 z hzu]; linarith
    calc ∫ z in U, hmHeatKerE E z x (t - s₁) * f z s₁ ∂μ
        ≤ ∫ z in U, hmHeatKerE E z x (t - s) * f z s ∂μ := hmono hs₁ ⟨hs0, hst⟩ hs1s
      _ ≤ ∫ z in U, hmHeatKerE E z x (t - s) * ((f x t + ε) * φ z + C * (1 - φ z)) ∂μ :=
          setIntegral_mono_on (hmCmp_integrableOn E hUc x hτ
            (hmCmp_slice hf hs0).continuous.continuousOn) hI3 hUm
            fun z hz ↦ mul_le_mul_of_nonneg_left (hpt z hz) (hnn z (t - s))
      _ = ∫ z in U, ((f x t + ε - C) * (hmHeatKerE E z x (t - s) * φ z) +
            C * hmHeatKerE E z x (t - s)) ∂μ := by
          congr 1; funext z; ring
      _ = (f x t + ε - C) * A s + C * ∫ z in U, hmHeatKerE E z x (t - s) ∂μ := by
          rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ (f x t + ε - C) * A s + C := by
          have := hmass (t - s) hτ
          nlinarith
  have := ge_of_tendsto hB hev2
  linarith

end RicciGeometry
