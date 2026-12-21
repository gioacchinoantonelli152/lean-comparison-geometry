module

public import RicciGeometry.BV.CompactnessChartAux
public import RicciGeometry.Analysis.MeyersSerrinChart
public import RicciGeometry.Analysis.TranslationL1

/-!
# Chart transfer of Lipschitz approximants

For `p : M` there are an open patch `W ∋ p`, a
compact `C ⊆ 𝔼 n` and a constant `Λ` such that for every open `A`, every `u` locally Lipschitz on `A`
and every Lipschitz cutoff `ψ` with `|ψ| ≤ 1` and compact `tsupport ψ ⊆ A ∩ W`, the chart function
`w = chartPush (n := n) p (ψ u)` is Lipschitz, vanishes off `C`, and satisfies
`∫⁻ ‖w‖ₑ ≤ Λ ∫⁻_{tsupport ψ} ‖u‖ₑ`,
`∫⁻ ‖Dw‖ₑ ≤ Λ (∫⁻_A |∇u| + L ∫⁻_{tsupport ψ} ‖u‖ₑ)` (`L` the Lipschitz constant of `ψ`) and the
translation estimate `∫⁻ ‖w(· + k) − w‖ₑ ≤ (Λ (…)) ‖k‖ₑ`. The same patch has a back-transfer
constant `D`: `∫⁻_M ‖g‖ₑ ≤ D ∫⁻ ‖chartPush (n := n) p g‖ₑ` for `g` vanishing off `W`
(`exists_chartTransfer`). These are the hypotheses of `exists_strictMono_lintegral_cauchy`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- **Chart transfer of Lipschitz approximants** (K3). -/
theorem exists_chartTransfer (hμ : IsRiemannianVolume n M μ) (p : M) :
    ∃ (W : Set M) (C : Set (𝔼 n)) (Λ : ℝ≥0), IsOpen W ∧ p ∈ W ∧
      W ⊆ (chartAt (𝔼 n) p).source ∧ IsCompact C ∧
      (∀ {A : Set M}, IsOpen A → ∀ {u : M → ℝ}, LocallyLipschitzOn A u →
        ∀ {ψ : M → ℝ} {L : ℝ≥0}, LipschitzWith L ψ → (∀ x, |ψ x| ≤ 1) →
          IsCompact (tsupport ψ) → tsupport ψ ⊆ A ∩ W →
        Continuous (chartPush (n := n) p fun z ↦ ψ z * u z) ∧
        (∀ y ∉ C, chartPush (n := n) p (fun z ↦ ψ z * u z) y = 0) ∧
        (∃ K : ℝ≥0, LipschitzWith K (chartPush (n := n) p fun z ↦ ψ z * u z)) ∧
        ∫⁻ y, ‖chartPush (n := n) p (fun z ↦ ψ z * u z) y‖ₑ ≤
          Λ * ∫⁻ z in tsupport ψ, ‖u z‖ₑ ∂μ ∧
        ∫⁻ y, ‖fderiv ℝ (chartPush (n := n) p fun z ↦ ψ z * u z) y‖ₑ ≤
          Λ * (∫⁻ z in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ +
            (L : ℝ≥0∞) * ∫⁻ z in tsupport ψ, ‖u z‖ₑ ∂μ) ∧
        ∀ k : 𝔼 n, ∫⁻ y, ‖chartPush (n := n) p (fun z ↦ ψ z * u z) (y + k) -
            chartPush (n := n) p (fun z ↦ ψ z * u z) y‖ₑ ≤
          (Λ * (∫⁻ z in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ +
            (L : ℝ≥0∞) * ∫⁻ z in tsupport ψ, ‖u z‖ₑ ∂μ)) * ‖k‖ₑ) ∧
      ∃ D : ℝ≥0, ∀ g : M → ℝ, AEMeasurable (fun z ↦ ‖g z‖ₑ) μ → (∀ z ∉ W, g z = 0) →
        ∫⁻ z, ‖g z‖ₑ ∂μ ≤ D * ∫⁻ y, ‖chartPush (n := n) p g y‖ₑ := by
  obtain ⟨ρ, hρ, hsub, -, hmet⟩ := exists_ball_chart_good (E := 𝔼 n) (M := M) p (Filter.univ_mem (f := 𝓝 p))
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) p with hφ
  set c := φ p with hc
  set C : Set (𝔼 n) := closedBall c (3 * ρ / 4) with hCdef
  have hCball : C ⊆ ball c ρ := closedBall_subset_ball (by linarith)
  have hCT : C ⊆ φ.target := hCball.trans hsub
  have hCc : IsCompact C := isCompact_closedBall _ _
  obtain ⟨d, hd0, hd⟩ := exists_sqrt_det_lower p hCc hCT
  obtain ⟨cq, hcq0, hcq⟩ := exists_elliptic_chartQ p hCc hCT
  obtain ⟨D, hD0, hD⟩ := exists_lintegral_chart_le hμ p hCc hCT
  set W : Set M := (chartAt (𝔼 n) p).source ∩ φ ⁻¹' ball c (ρ / 2) with hW
  have hsrc : ∀ y, y ∈ (chartAt (𝔼 n) p).source ↔ y ∈ φ.source := fun y ↦ by
    rw [hφ, extChartAt_source]
  have hWo : IsOpen W := by
    have := (continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼 n)) p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) (isOpen_ball (x := c) (ε := ρ / 2))
    rwa [extChartAt_source] at this
  have hWC : ∀ z ∈ W, φ z ∈ C := fun z hz ↦
    closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz.2)
  have hWs : W ⊆ (chartAt (𝔼 n) p).source := fun z hz ↦ hz.1
  have hWsymm : W ⊆ φ.symm '' C := fun z hz ↦
    ⟨φ z, hWC z hz, φ.left_inv ((hsrc z).1 hz.1)⟩
  refine ⟨W, C, Real.toNNReal (max d⁻¹ (d⁻¹ * (√cq)⁻¹)), hWo,
    ⟨mem_chart_source _ p, mem_ball_self (by positivity)⟩, hWs, hCc, ?_, ?_⟩
  · intro A hA u hu ψ L hψ hψ1 hψc hψAW
    have hψA : tsupport ψ ⊆ A := hψAW.trans inter_subset_left
    have hψW : tsupport ψ ⊆ W := hψAW.trans inter_subset_right
    set T := tsupport ψ with hT
    set h : M → ℝ := fun z ↦ ψ z * u z with hh
    obtain ⟨K', hK'⟩ := exists_lipschitzWith_mul_of_locallyLipschitzOn (n := n) hA hu hψ hψ1 hψc hψA
    have hhz : ∀ z, z ∉ T → h z = 0 := fun z hz ↦ by simp [hh, image_eq_zero_of_notMem_tsupport hz]
    have hhc : HasCompactSupport h := HasCompactSupport.intro hψc hhz
    have htsh : tsupport h ⊆ T := tsupport_mul_subset_left (f := ψ) (g := u)
    obtain ⟨H, ⟨LH, hHL⟩, hHeq, -, hHz, -⟩ :=
      exists_chartRep hρ hsub (fun a ha v ↦ (hmet a ha v).1) hK' hhc (htsh.trans hψW)
    have hw : chartPush (n := n) p h = H := chartPush_eq_of_chartRep hρ hsub hHeq hHz
    have hTs : T ⊆ (chartAt (𝔼 n) p).source := hψW.trans hWs
    have hφT : φ '' T ⊆ C := by rintro _ ⟨z, hz, rfl⟩; exact hWC z (hψW hz)
    have hφTt : φ '' T ⊆ φ.target := hφT.trans hCT
    have hw0 : ∀ y ∉ φ '' T, chartPush (n := n) p h y = 0 := by
      intro y hy
      by_cases hyt : y ∈ φ.target
      · rw [chartPush_of_mem h hyt]
        refine hhz _ fun hzT ↦ hy ⟨_, hzT, φ.right_inv hyt⟩
      · exact chartPush_of_notMem h hyt
    have hwC : ∀ y ∉ C, chartPush (n := n) p h y = 0 := fun y hy ↦ hw0 y fun hy' ↦ hy (hφT hy')
    have hKi : IsCompact (φ '' T) :=
      hψc.image_of_continuousOn ((continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼 n)) p).mono
        fun z hz ↦ (hsrc z).1 (hTs hz))
    have hdl : ∀ y ∈ φ '' T, d ≤ √(chartGram (n := n) p y).det := fun y hy ↦ hd y (hφT hy)
    have hΛ1 : ENNReal.ofReal d⁻¹ ≤ ((Real.toNNReal (max d⁻¹ (d⁻¹ * (√cq)⁻¹)) : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hX : ∫⁻ y, ‖chartPush (n := n) p h y‖ₑ ≤
        ((Real.toNNReal (max d⁻¹ (d⁻¹ * (√cq)⁻¹)) : ℝ≥0) : ℝ≥0∞) * ∫⁻ z in T, ‖u z‖ₑ ∂μ := by
      have h1 := lintegral_le_of_chart hμ hψc hTs hd0 hdl
        (F := fun y ↦ ‖chartPush (n := n) p h y‖ₑ) (H := fun z ↦ ‖h z‖ₑ)
        (hK'.continuous.enorm.measurable.aemeasurable) (fun z hz ↦ by simp [hhz z hz])
        (C := 1) ENNReal.one_ne_top (fun y hy ↦ by simp [hw0 y hy])
        (fun y hy ↦ by
          rw [chartPush_of_mem h (hφTt hy), one_mul])
      have h2 : ∫⁻ z, ‖h z‖ₑ ∂μ ≤ ∫⁻ z in T, ‖u z‖ₑ ∂μ := by
        rw [← setLIntegral_eq_of_support_subset (s := T) (fun z hz ↦ by
          by_contra hzT; exact hz (by simp [hhz z hzT]))]
        refine lintegral_mono fun z ↦ ?_
        simp only [hh, enorm_mul]
        calc ‖ψ z‖ₑ * ‖u z‖ₑ ≤ 1 * ‖u z‖ₑ := by
              gcongr
              rw [← ofReal_norm, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by simpa using hψ1 z)
          _ = _ := one_mul _
      calc _ ≤ ENNReal.ofReal d⁻¹ * 1 * ∫⁻ z, ‖h z‖ₑ ∂μ := h1
        _ = ENNReal.ofReal d⁻¹ * ∫⁻ z, ‖h z‖ₑ ∂μ := by rw [mul_one]
        _ ≤ _ := mul_le_mul' hΛ1 h2
    have hY : ∫⁻ y, ‖fderiv ℝ (chartPush (n := n) p h) y‖ₑ ≤
        ((Real.toNNReal (max d⁻¹ (d⁻¹ * (√cq)⁻¹)) : ℝ≥0) : ℝ≥0∞) *
          (∫⁻ z in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u z‖ ∂μ +
            (L : ℝ≥0∞) * ∫⁻ z in T, ‖u z‖ₑ ∂μ) := by
      have hscq : 0 < √cq := Real.sqrt_pos.2 hcq0
      have hmeas : AEMeasurable (fun z ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) h z‖) μ := by
        have := (aemeasurable_inner_rgrad (n := n) (μ := μ) h h)
        refine (this.sqrt.ennreal_ofReal).congr (Eventually.of_forall fun z ↦ ?_)
        simp [Real.sqrt_sq (norm_nonneg _)]
      have hF0 : ∀ y ∉ φ '' T, fderiv ℝ (chartPush (n := n) p h) y = 0 := by
        intro y hy
        have hev : chartPush (n := n) p h =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hKi.isClosed.isOpen_compl.mem_nhds hy] with y' hy' using hw0 y' hy'
        rw [hev.fderiv_eq]; simp
      have h1 := lintegral_le_of_chart hμ hψc hTs hd0 hdl
        (F := fun y ↦ ‖fderiv ℝ (chartPush (n := n) p h) y‖ₑ)
        (H := fun z ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) h z‖) hmeas
        (fun z hz ↦ by
          simp [IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport (fun h' ↦ hz (htsh h'))])
        (C := ENNReal.ofReal (√cq)⁻¹) ENNReal.ofReal_ne_top (fun y hy ↦ by
          show ‖fderiv ℝ (chartPush (n := n) p h) y‖ₑ = 0
          rw [hF0 y hy]; exact enorm_zero (E := (𝔼 n) →L[ℝ] ℝ))
        (fun y hy ↦ by
          have h2 := sqrt_mul_norm_fderiv_chartPush_le (hφTt hy) (h := h) hcq0.le
            (fun ξ ↦ hcq y (hφT hy) ξ)
          show ‖fderiv ℝ (chartPush (n := n) p h) y‖ₑ ≤ _
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← div_eq_inv_mul, le_div_iff₀ hscq]
          linarith [mul_comm (√cq) ‖fderiv ℝ (chartPush (n := n) p h) y‖])
      have h3 := lintegral_rgrad_mul_le hμ hA hu hψ hψ1 hψc hψA
      have hΛ2 : ENNReal.ofReal d⁻¹ * ENNReal.ofReal (√cq)⁻¹ ≤
          ((Real.toNNReal (max d⁻¹ (d⁻¹ * (√cq)⁻¹)) : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      calc _ ≤ ENNReal.ofReal d⁻¹ * ENNReal.ofReal (√cq)⁻¹ *
            ∫⁻ z, ENNReal.ofReal ‖rgrad (E := 𝔼 n) h z‖ ∂μ := h1
        _ ≤ _ := mul_le_mul' hΛ2 h3
    have hHL' : LipschitzWith LH (chartPush (n := n) p h) := by rw [hw]; exact hHL
    refine ⟨?_, hwC, ⟨LH, hHL'⟩, hX, hY, fun k ↦ ?_⟩
    · exact hHL'.continuous
    · calc _ ≤ ‖k‖ₑ * ∫⁻ y, ‖fderiv ℝ (chartPush (n := n) p h) y‖ₑ :=
            TranslationL1.lintegral_enorm_sub_translate_le hHL' k
        _ ≤ ‖k‖ₑ * _ := mul_le_mul_right hY _
        _ = _ := mul_comm _ _
  · refine ⟨D.toNNReal, fun g hg hg0 ↦ ?_⟩
    exact hD (H := fun z ↦ ‖g z‖ₑ) (F := fun y ↦ ‖chartPush (n := n) p g y‖ₑ) hg
      (fun z hz ↦ by simp [hg0 z fun hzW ↦ hz (hWsymm hzW)])
      (fun y hy ↦ le_of_eq (by simp [chartPush_of_mem g (hCT hy)]))

end RicciGeometry
