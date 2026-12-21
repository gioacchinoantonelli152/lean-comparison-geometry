module

public import RicciGeometry.HodgeAnalysis.AtlasNormAlg
public import RicciGeometry.HodgeAnalysis.AtlasNormL2
public import RicciGeometry.HodgeAnalysis.AtlasNormH1Aux
public import RicciGeometry.Hodge.Garding

/-!
# `H¹` bound for the Euclidean components of a form

For a chart-ball atlas `P : ChartPOU n M` on a closed
manifold with Riemannian volume `μ` there is a constant `C` such that for every smooth `p`-form `β`

`∑_{i, I} ∫ ‖D (atlasComp P i I β)(y)‖² dy ≤ C (∫_M |∇β|² dμ + ∫_M |β|² dμ)`
(`exists_atlas_H1_bound`).

The pointwise step is the derivative formula in the chart (`fderiv_chartRep_apply_frame`):
`∂_u (β(e_I))(Ψ y) = (∇_{u} β)(e_I) + ∑_l β(e_I[l ↦ ω(u) e_l])`, `ω` the connection coefficients
of the frame `e_k = orthoFrame x k` (Christoffel symbols plus the derivative of the coordinate frame),
bounded uniformly on the compact chart balls (`exists_atlas_bounds`); then the frame-tuple bounds of
`AtlasNormAlg` and `|∇_v β|² ≤ |v|² |∇β|²` (`formInner_formCov_le`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

open IntermediateCurvature (IsRiemannianVolume chartFrame chartMetric)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

theorem orthoFrame_symm (x : M) (k : Fin n) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target) :
    orthoFrame x k ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) =
      chartFrame (E := 𝔼 n) x ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) (coordFrame x k y) := by
  unfold orthoFrame
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) x).right_inv hy]

theorem chartRep_update {p : ℕ} (β : Form (𝔼 n) M p) (x : M) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target) (a : Fin p → 𝔼 n) (l : Fin p) (w : 𝔼 n) :
    chartRep β x y (Function.update a l w) =
      β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) (Function.update
        (fun l' ↦ chartFrame (E := 𝔼 n) x ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) (a l')) l
        (chartFrame (E := 𝔼 n) x ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) w)) := by
  rw [chartRep_apply_eq β x hy]
  congr 1
  exact Function.comp_update (fun v ↦ chartFrame (E := 𝔼 n) x
    ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) v) a l w

/-- **Derivative of a frame component in the chart.** -/
theorem fderiv_chartRep_apply_frame {p : ℕ} {β : Form (𝔼 n) M p} (hβ : IsSmoothForm β) (x : M)
    {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).target) (m : Fin p → Fin n) (u : 𝔼 n) :
    fderiv ℝ (fun y' ↦ chartRep β x y' (fun l ↦ coordFrame x (m l) y')) y u =
      formCov β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)
          (chartFrame (E := 𝔼 n) x ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) u :
            TangentSpace 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y))
          (fun l ↦ orthoFrame x (m l) ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)) +
        ∑ l : Fin p, β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)
          (Function.update
            (fun l' ↦ orthoFrame x (m l') ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)) l
            (chartFrame (E := 𝔼 n) x ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)
              (christoffelCLM x y u (coordFrame x (m l) y) +
                fderiv ℝ (coordFrame x (m l)) y u))) := by
  classical
  set z := (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y with hzdef
  have hTo : IsOpen (extChartAt 𝓘(ℝ, 𝔼 n) x).target := isOpen_extChartAt_target x
  have hz : z ∈ (chartAt (𝔼 n) x).source := IntermediateCurvature.symm_mem_chart_source hy
  have hdiff : DifferentiableAt ℝ (chartRep β x) y :=
    ((hβ x).contDiffAt (hTo.mem_nhds hy)).differentiableAt (by simp)
  have hga : ∀ l : Fin p, DifferentiableAt ℝ (fun y' ↦ coordFrame x (m l) y') y := fun l ↦
    ((contDiffOn_coordFrame x (m l)).contDiffAt (hTo.mem_nhds hy)).differentiableAt (by simp)
  rw [fderiv_continuousAlternatingMap_apply_apply hdiff hga u]
  have h1 := formCov_eq_chart hβ hz
    (chartFrame (E := 𝔼 n) x z u : TangentSpace 𝓘(ℝ, 𝔼 n) z)
    (fun l ↦ (chartFrame (E := 𝔼 n) x z (coordFrame x (m l) y) : TangentSpace 𝓘(ℝ, 𝔼 n) z))
  simp only [IntermediateCurvature.tangentCoordChange_chartFrame hz] at h1
  have hφ : extChartAt 𝓘(ℝ, 𝔼 n) x z = y := (extChartAt 𝓘(ℝ, 𝔼 n) x).right_inv hy
  rw [hφ] at h1
  have e1 : fderiv ℝ (chartRep β x) y u (fun l ↦ coordFrame x (m l) y) =
      formCov β z (chartFrame (E := 𝔼 n) x z u : TangentSpace 𝓘(ℝ, 𝔼 n) z)
        (fun l ↦ (chartFrame (E := 𝔼 n) x z (coordFrame x (m l) y) :
          TangentSpace 𝓘(ℝ, 𝔼 n) z)) +
      ∑ l : Fin p, chartRep β x y (Function.update (fun l' ↦ coordFrame x (m l') y) l
        (christoffelCLM x y u (coordFrame x (m l) y))) := by
    rw [h1, ContinuousAlternatingMap.sub_apply, derivAct_apply]
    simp [christoffelCLM_apply]
  rw [e1, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · congr 1
    funext l
    exact (orthoFrame_symm x (m l) hy).symm
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [chartRep_update β x hy, chartRep_update β x hy, map_add]
    have hfr : (fun l' ↦ chartFrame (E := 𝔼 n) x z (coordFrame x (m l') y)) =
        fun l' ↦ orthoFrame x (m l') z :=
      funext fun l' ↦ (orthoFrame_symm x (m l') hy).symm
    rw [hfr]
    exact ((β z).toMultilinearMap.map_update_add _ l _ _).symm

theorem formInner_eq_norm_sq {p : ℕ} {z : M} (a : FormAt (𝔼 n) p z) :
    formInner a a = ‖formToVec a‖ ^ 2 := by
  show ⟪formToVec a, formToVec a⟫ = _
  exact real_inner_self_eq_norm_sq _

/-- **`|∇_v β|² ≤ |v|² |∇β|²`.** -/
theorem formInner_formCov_le {p : ℕ} (β : Form (𝔼 n) M p) (z : M)
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) z) :
    formInner (formCov β z v) (formCov β z v) ≤ ‖v‖ ^ 2 * covNormSq β z := by
  classical
  set OB := onb (E := 𝔼 n) z with hOB
  have hv : v = ∑ i, ⟪OB i, v⟫ • OB i := (OB.sum_repr' v).symm
  have h1 : formCov β z v = ∑ i, ⟪OB i, v⟫ • formCov β z (OB i) := by
    have e : ∀ w, formCov β z w = covTensor β z w := fun w ↦ (covTensor_apply β z w).symm
    rw [e v]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, e]
  have h2 : ‖formToVec (formCov β z v)‖ ≤
      ∑ i, |⟪OB i, v⟫| * ‖formToVec (formCov β z (OB i))‖ := by
    rw [h1, formToVec_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [formToVec_smul, norm_smul, Real.norm_eq_abs]
  have h3 : (∑ i, |⟪OB i, v⟫| * ‖formToVec (formCov β z (OB i))‖) ^ 2 ≤
      ‖v‖ ^ 2 * covNormSq β z := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have e1 : ∑ i, |⟪OB i, v⟫| ^ 2 = ‖v‖ ^ 2 := by
      rw [← OB.sum_sq_norm_inner_right v]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
    have e2 : ∑ i, ‖formToVec (formCov β z (OB i))‖ ^ 2 = covNormSq β z := by
      unfold covNormSq
      exact Finset.sum_congr rfl fun i _ ↦ (formInner_eq_norm_sq _).symm
    rw [e1, e2]
  rw [formInner_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3

/-- The coordinate frame `chartFrame x z`, with values typed in the tangent space (so that norms
are Riemannian). -/
abbrev atlasChartVec (x z : M) (v : 𝔼 n) : TangentSpace 𝓘(ℝ, 𝔼 n) z := chartFrame (E := 𝔼 n) x z v

theorem norm_atlasChartVec_sq (x : M) (y v : 𝔼 n) :
    ‖atlasChartVec x ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) v‖ ^ 2 = chartMetric x y v v := by
  rw [IntermediateCurvature.chartMetric_apply]
  exact (real_inner_self_eq_norm_sq _).symm

theorem norm_chartVec_le (x : M) (y : 𝔼 n) {Cg : ℝ} (hCg0 : 0 ≤ Cg)
    (h : ∀ v : 𝔼 n, chartMetric x y v v ≤ Cg * ‖v‖ ^ 2) (v : 𝔼 n) :
    ‖atlasChartVec x ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) v‖ ≤ √Cg * ‖v‖ := by
  have h1 : ‖atlasChartVec x ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) v‖ ^ 2 ≤ (√Cg * ‖v‖) ^ 2 := by
    rw [norm_atlasChartVec_sq, mul_pow, Real.sq_sqrt hCg0]
    exact h v
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

theorem norm_add_mul_le_aux {c G g cu b B Q : ℝ} (hc : ‖c‖ ≤ 1) (hG : ‖G‖ ≤ b)
    (hg : ‖g‖ ≤ B) (hcu : ‖cu‖ ≤ Q) (hB : 0 ≤ B) :
    ‖c * G + g * cu‖ ≤ b + B * Q := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 : ‖c‖ * ‖G‖ ≤ b := by
    calc ‖c‖ * ‖G‖ ≤ 1 * ‖G‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ b := by rw [one_mul]; exact hG
  have h2 : ‖g‖ * ‖cu‖ ≤ B * Q := mul_le_mul hg hcu (norm_nonneg _) hB
  linarith

/-- **Pointwise bound for the derivative of a component**: uniformly on the chart ball `K_i`,
`‖D(comp_{i,I} β)(y)‖ ≤ C (|∇β|(Ψ y) + |β|(Ψ y))`, with `C` independent of `I` and of `β`. -/
theorem exists_fderiv_atlasComp_bound (P : ChartPOU n M) (i : Fin P.N) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Set.powersetCard (Fin n) p) (β : Form (𝔼 n) M p), IsSmoothForm β →
      ∀ y ∈ closedBall (P.ctr i) (P.rad i),
        ‖fderiv ℝ (atlasComp P i I β) y‖ ≤
          C * (√(covNormSq β ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y)) +
            √(formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y))
              (β ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt i)).symm y)))) := by
  classical
  obtain ⟨Cg, Cw, Cχ, hCg, hCw, hCχ, hb⟩ := exists_atlas_bounds P i
  set s := √Cg with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨s + (p * n * s * Cw + Cχ), by positivity, fun I β hβ y hyK ↦ ?_⟩
  set x := P.pt i with hx
  set T := (extChartAt 𝓘(ℝ, 𝔼 n) x).target with hT
  have hTo : IsOpen T := isOpen_extChartAt_target x
  have hy : y ∈ T := P.closedBall_subset i hyK
  obtain ⟨hg, hw, hχ⟩ := hb y hyK
  set z := (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y with hzdef
  have hz' : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).source := (extChartAt 𝓘(ℝ, 𝔼 n) x).map_target hy
  set A := √(covNormSq β z) with hA
  set B := √(formInner (β z) (β z)) with hB
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  set m : Fin p → Fin n := fun l ↦ emb I l with hm
  have hdiff : DifferentiableAt ℝ (chartRep β x) y :=
    ((hβ x).contDiffAt (hTo.mem_nhds hy)).differentiableAt (by simp)
  have hga : ∀ l : Fin p, DifferentiableAt ℝ (fun y' ↦ coordFrame x (m l) y') y := fun l ↦
    ((contDiffOn_coordFrame x (m l)).contDiffAt (hTo.mem_nhds hy)).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ (fun y' ↦ chartRep β x y' (fun l ↦ coordFrame x (m l) y')) y :=
    (hdiff.hasFDerivAt.continuousAlternatingMap_apply fun l ↦ (hga l).hasFDerivAt).differentiableAt
  have hchi : ContDiffOn ℝ ∞ (P.chi i ∘ (extChartAt 𝓘(ℝ, 𝔼 n) x).symm) T :=
    IntermediateCurvature.PDE.contDiffOn_comp_extChartAt_symm (P.contMDiff_chi i) x
  have hcd : DifferentiableAt ℝ (fun y' ↦ P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y')) y :=
    (hchi.contDiffAt (hTo.mem_nhds hy)).differentiableAt (by simp)
  have hev : atlasComp P i I β =ᶠ[𝓝 y] fun y' ↦
      P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y') *
        chartRep β x y' (fun l ↦ coordFrame x (m l) y') := by
    filter_upwards [hTo.mem_nhds hy] with y' hy'
    unfold atlasComp
    rw [indicator_of_mem hy']
  rw [hev.fderiv_eq, fderiv_fun_mul hcd hGd]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    fderiv_chartRep_apply_frame hβ x hy m u]
  -- the pieces
  have hcf : ‖atlasChartVec x z u‖ ≤ s * ‖u‖ := norm_chartVec_le x y hCg hg u
  have hT1 : |formCov β z (atlasChartVec x z u) (fun l ↦ orthoFrame x (m l) z)| ≤ s * ‖u‖ * A := by
    refine (Real.abs_le_sqrt (sq_apply_frame_le x hz' _ m)).trans ?_
    refine (Real.sqrt_le_sqrt (formInner_formCov_le β z (atlasChartVec x z u))).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hcf hA0
  have hwl : ∀ l : Fin p, ‖christoffelCLM x y u (coordFrame x (m l) y) +
      fderiv ℝ (coordFrame x (m l)) y u‖ ≤ Cw * ‖u‖ := by
    intro l
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖christoffelCLM x y u (coordFrame x (m l) y)‖ ≤
        ‖christoffelCLM x y‖ * ‖u‖ * ‖coordFrame x (m l) y‖ :=
      ((christoffelCLM x y u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((christoffelCLM x y).le_opNorm u) (norm_nonneg _))
    have e2 : ‖fderiv ℝ (coordFrame x (m l)) y u‖ ≤ ‖fderiv ℝ (coordFrame x (m l)) y‖ * ‖u‖ :=
      (fderiv ℝ (coordFrame x (m l)) y).le_opNorm u
    have := hw (m l)
    nlinarith [norm_nonneg u]
  have hT2 : ∀ l : Fin p, |β z (Function.update (fun l' ↦ orthoFrame x (m l') z) l
      (atlasChartVec x z (christoffelCLM x y u (coordFrame x (m l) y) +
        fderiv ℝ (coordFrame x (m l)) y u)))| ≤ n * (s * Cw * ‖u‖) * B := by
    intro l
    refine (abs_apply_update_frame_le x hz' (β z) m l _).trans ?_
    have h1 := norm_chartVec_le x y hCg hg (christoffelCLM x y u (coordFrame x (m l) y) +
        fderiv ℝ (coordFrame x (m l)) y u)
    have h2 : ‖atlasChartVec x z (christoffelCLM x y u (coordFrame x (m l) y) +
        fderiv ℝ (coordFrame x (m l)) y u)‖ ≤ s * (Cw * ‖u‖) :=
      h1.trans (mul_le_mul_of_nonneg_left (hwl l) hs0)
    have h3 : (n : ℝ) * ‖atlasChartVec x z (christoffelCLM x y u (coordFrame x (m l) y) +
        fderiv ℝ (coordFrame x (m l)) y u)‖ ≤ n * (s * Cw * ‖u‖) := by
      calc (n : ℝ) * _ ≤ n * (s * (Cw * ‖u‖)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = n * (s * Cw * ‖u‖) := by ring
    exact mul_le_mul_of_nonneg_right h3 hB0
  have hG' : |formCov β z (atlasChartVec x z u) (fun l ↦ orthoFrame x (m l) z) +
      ∑ l : Fin p, β z (Function.update (fun l' ↦ orthoFrame x (m l') z) l
        (atlasChartVec x z (christoffelCLM x y u (coordFrame x (m l) y) +
          fderiv ℝ (coordFrame x (m l)) y u)))| ≤
      s * ‖u‖ * A + p * (n * (s * Cw * ‖u‖) * B) := by
    refine (abs_add_le _ _).trans (add_le_add hT1 ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ ↦ hT2 l).trans ?_
    simp
  have hGy : |chartRep β x y (fun l ↦ coordFrame x (m l) y)| ≤ B := by
    rw [chartRep_apply_eq β x hy]
    have : (fun l ↦ chartFrame (E := 𝔼 n) x z (coordFrame x (m l) y)) =
        fun l ↦ orthoFrame x (m l) z := funext fun l ↦ (orthoFrame_symm x (m l) hy).symm
    rw [this]
    exact Real.abs_le_sqrt (sq_apply_frame_le x hz' (β z) m)
  have hc : |P.chi i z| ≤ 1 := by
    rw [abs_of_nonneg (P.chi_nonneg i z)]; exact P.chi_le_one i z
  have hc' : |fderiv ℝ (fun y' ↦ P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y')) y u| ≤ Cχ * ‖u‖ :=
    (((fderiv ℝ (fun y' ↦ P.chi i ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y')) y).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hχ (norm_nonneg _)))
  rw [← Real.norm_eq_abs] at hc hGy hc' hG'
  refine (norm_add_mul_le_aux hc hG' hGy hc' hB0).trans ?_
  have hu := norm_nonneg u
  have h1 : 0 ≤ s * B * ‖u‖ := by positivity
  have h2 : 0 ≤ ((p : ℝ) * n * s * Cw) * A * ‖u‖ := by positivity
  have h3 : 0 ≤ Cχ * A * ‖u‖ := by positivity
  nlinarith [h1, h2, h3]

section Integral

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

theorem continuous_covNormSq {p : ℕ} {β : Form (𝔼 n) M p} (hβ : IsSmoothForm β) :
    Continuous (covNormSq β) := by
  rw [← covInner_self]
  exact continuous_covInner hβ hβ

/-- **`H¹` bound in one chart**: for a fixed component, `∫ ‖D comp‖² ≤ C (∫ |∇β|² + ∫ |β|²)`. -/
theorem exists_atlas_H1_bound_chart (hμ : IsRiemannianVolume n M μ) (P : ChartPOU n M)
    (i : Fin P.N) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Set.powersetCard (Fin n) p) (β : Form (𝔼 n) M p), IsSmoothForm β →
      ∫ y, ‖fderiv ℝ (atlasComp P i I β) y‖ ^ 2 ≤
        C * (∫ z, covNormSq β z ∂μ + ∫ z, formInner (β z) (β z) ∂μ) := by
  obtain ⟨C1, hC1, hpt⟩ := exists_fderiv_atlasComp_bound P i p
  set x := P.pt i with hx
  have hK := isCompact_closedBall (P.ctr i) (P.rad i)
  have hKT := P.closedBall_subset i
  obtain ⟨d, hd, hdK⟩ := IntermediateCurvature.PDE.exists_sqrt_det_lower x hK hKT
  refine ⟨2 * C1 ^ 2 / d, by positivity, fun I β hβ ↦ ?_⟩
  have hF : Continuous fun z ↦ formInner (β z) (β z) := continuous_formInner hβ hβ
  have hH : Continuous fun z ↦ covNormSq β z + formInner (β z) (β z) :=
    (continuous_covNormSq hβ).add hF
  have hcI := integrable_of_continuous_compact hμ (continuous_covNormSq hβ)
  have hFI := integrable_of_continuous_compact hμ hF
  have hHI := integrable_of_continuous_compact hμ hH
  have h1 := IntermediateCurvature.PDE.chart_integral_le hμ x hK hKT hdK hH
    (fun z ↦ add_nonneg (covNormSq_nonneg β z) (formInner_self_nonneg _)) hHI
  have hΨ : ContinuousOn (extChartAt 𝓘(ℝ, 𝔼 n) x).symm (closedBall (P.ctr i) (P.rad i)) :=
    (continuousOn_extChartAt_symm x).mono hKT
  have hD : Continuous fun y ↦ ‖fderiv ℝ (atlasComp P i I β) y‖ ^ 2 :=
    ((contDiff_atlasComp P i I β hβ).continuous_fderiv (by simp)).norm.pow 2
  have h0 : ∀ y, y ∉ closedBall (P.ctr i) (P.rad i) → ‖fderiv ℝ (atlasComp P i I β) y‖ ^ 2 = 0 := by
    intro y hy
    have hev : atlasComp P i I β =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with y' hy'
      exact atlasComp_eq_zero_of_notMem P i I β hy'
    rw [hev.fderiv_eq]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h2 : ∫ y in closedBall (P.ctr i) (P.rad i), ‖fderiv ℝ (atlasComp P i I β) y‖ ^ 2 ≤
      ∫ y in closedBall (P.ctr i) (P.rad i), 2 * C1 ^ 2 *
        (covNormSq β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) +
          formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)) (β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y))) := by
    refine setIntegral_mono_on (hD.continuousOn.integrableOn_compact hK)
      ((continuousOn_const.mul (hH.comp_continuousOn hΨ)).integrableOn_compact hK)
      isClosed_closedBall.measurableSet fun y hy ↦ ?_
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hpt I β hβ y hy) 2
    refine h3.trans ?_
    set z := (extChartAt 𝓘(ℝ, 𝔼 n) x).symm y
    have e1 : √(covNormSq β z) ^ 2 = covNormSq β z := Real.sq_sqrt (covNormSq_nonneg β z)
    have e2 : √(formInner (β z) (β z)) ^ 2 = formInner (β z) (β z) :=
      Real.sq_sqrt (formInner_self_nonneg _)
    nlinarith [sq_nonneg (√(covNormSq β z) - √(formInner (β z) (β z))), sq_nonneg C1,
      mul_nonneg (sq_nonneg C1) (sq_nonneg (√(covNormSq β z) - √(formInner (β z) (β z))))]
  refine h2.trans ?_
  rw [integral_const_mul]
  have h4 : ∫ y in closedBall (P.ctr i) (P.rad i),
      (covNormSq β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y) +
        formInner (β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y)) (β ((extChartAt 𝓘(ℝ, 𝔼 n) x).symm y))) ≤
      (∫ z, covNormSq β z ∂μ + ∫ z, formInner (β z) (β z) ∂μ) / d := by
    rw [le_div_iff₀ hd, mul_comm, ← integral_add hcI hFI]
    exact h1
  calc _ ≤ 2 * C1 ^ 2 * ((∫ z, covNormSq β z ∂μ + ∫ z, formInner (β z) (β z) ∂μ) / d) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- **`H¹` bound for the Euclidean components.** There is a constant `C` such that for every smooth
`p`-form `β`,
`∑_{i, I} ∫ ‖D (comp_{i,I} β)(y)‖² dy ≤ C (∫_M |∇β|² dμ + ∫_M |β|² dμ)`. -/
theorem exists_atlas_H1_bound (hμ : IsRiemannianVolume n M μ) (P : ChartPOU n M) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : Form (𝔼 n) M p, IsSmoothForm β →
      ∑ i : Fin P.N, ∑ I : Set.powersetCard (Fin n) p,
          ∫ y, ‖fderiv ℝ (atlasComp P i I β) y‖ ^ 2 ≤
        C * (∫ z, covNormSq β z ∂μ + ∫ z, formInner (β z) (β z) ∂μ) := by
  choose C hC0 hC using fun i ↦ exists_atlas_H1_bound_chart hμ P i p
  refine ⟨∑ i, (Fintype.card (Set.powersetCard (Fin n) p) : ℝ) * C i,
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC0 i), fun β hβ ↦ ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑ I : Set.powersetCard (Fin n) p, ∫ y, ‖fderiv ℝ (atlasComp P i I β) y‖ ^ 2
      ≤ ∑ _I : Set.powersetCard (Fin n) p,
        C i * (∫ z, covNormSq β z ∂μ + ∫ z, formInner (β z) (β z) ∂μ) :=
        Finset.sum_le_sum fun I _ ↦ hC i I β hβ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Integral

end RicciGeometry