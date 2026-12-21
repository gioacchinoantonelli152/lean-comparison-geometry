module

public import RicciGeometry.HodgeAnalysis.ChartSystemAlg
public import RicciGeometry.Hodge.Garding
public import RicciGeometry.Forms.CovariantAux
public import RicciGeometry.Forms.CovariantHess
public import IntermediateCurvature.PDE.ChartTransfer

/-!
# Frame expansion of `∇β` in a chart

Fix `x₀`, the chart `Ψ = (extChartAt x₀).symm` with target `T`, and the orthonormal frame
`e_k = orthoFrame x₀ k` with coordinate expressions `a_k = coordFrame x₀ k` (smooth on `T`).
For a `p`-form `β` and an increasing multi-index `K` the component function is
`b_K(y) = β(Ψ y)(e_K(Ψ y))` (`chartComp`).  The principal result is the chart formula
`covInner_chart`: for smooth forms `β, φ` and `y ∈ T`,
`⟨∇β, ∇φ⟩(Ψ y) = ∑ᵢ ∑_K (db_K(aᵢ) − ∑_L Θⁱ_{KL} b_L)(dc_K(aᵢ) − ∑_L Θⁱ_{KL} c_L)`
with the *smooth* coefficients `Θ = chartThetaIdx` (they depend only on `x₀` and the frame).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

open IntermediateCurvature (chartMetric chartFrame)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-! ### Components -/

/-- The sorted frame tuple `(a_{K_1}(y), …, a_{K_p}(y))`. -/
def frameTuple (x₀ : M) {p : ℕ} (K : Set.powersetCard (Fin n) p) (y : 𝔼 n) : Fin p → 𝔼 n :=
  fun l ↦ coordFrame x₀ (emb K l) y

/-- The component `b_K(y) = β(Ψ y)(e_K(Ψ y))` of a `p`-form in the orthonormal frame
`e = orthoFrame x₀`, as a function on `𝔼 n`. -/
def chartComp (x₀ : M) {p : ℕ} (K : Set.powersetCard (Fin n) p) (β : Form (𝔼 n) M p)
    (y : 𝔼 n) : ℝ :=
  β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
    (fun l ↦ orthoFrame x₀ (emb K l) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))

section Comp

variable (x₀ : M) {p : ℕ} (K : Set.powersetCard (Fin n) p) (β : Form (𝔼 n) M p)

theorem chartComp_eq {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    chartComp x₀ K β y = chartRep β x₀ y (frameTuple x₀ K y) := by
  rw [chartRep_apply_eq β x₀ hy]
  unfold chartComp
  congr 1
  funext l
  simp only [orthoFrame, frameTuple, (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy]
  rfl

theorem contDiffOn_chartComp (hβ : IsSmoothForm β) :
    ContDiffOn ℝ ∞ (chartComp x₀ K β) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
  have hap : ContDiffOn ℝ ∞ (fun y ↦ chartRep β x₀ y (frameTuple x₀ K y))
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    contMDiffOn_iff_contDiffOn.mp
      (ContMDiffOn.continuousAlternatingMap_apply (contMDiffOn_iff_contDiffOn.mpr (hβ x₀))
        (fun l ↦ contMDiffOn_iff_contDiffOn.mpr (contDiffOn_coordFrame x₀ (emb K l))))
  exact hap.congr fun y hy ↦ chartComp_eq x₀ K β hy

end Comp

/-! ### The connection coefficients of the frame -/

/-- `θ^i_{jk}(y) = g_y(D_{a_i} a_j + Γ_y(a_i, a_j), a_k)`: the connection coefficients of the
orthonormal coordinate frame. -/
def chartTheta (x₀ : M) (i j k : Fin n) (y : 𝔼 n) : ℝ :=
  chartMetric x₀ y (fderiv ℝ (coordFrame x₀ j) y (coordFrame x₀ i y) +
    christoffelCLM x₀ y (coordFrame x₀ i y) (coordFrame x₀ j y)) (coordFrame x₀ k y)

/-- The connection coefficients on `p`-forms, in the sorted multi-index basis. -/
def chartThetaIdx (x₀ : M) {p : ℕ} (i : Fin n) (K L : Set.powersetCard (Fin n) p) (y : 𝔼 n) : ℝ :=
  ∑ l : Fin p, ∑ k : Fin n, chartTheta x₀ i (emb K l) k y *
    tupleCoeff p n (Function.update (fun l' ↦ (emb K l' : Fin n)) l k) L

section Smooth

variable (x₀ : M)

theorem contDiffOn_chartTheta (i j k : Fin n) :
    ContDiffOn ℝ ∞ (chartTheta x₀ i j k) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hi := contDiffOn_coordFrame x₀ i
  have hj := contDiffOn_coordFrame x₀ j
  have hk := contDiffOn_coordFrame x₀ k
  have h1 : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (coordFrame x₀ j) y)
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := hj.fderiv_of_isOpen ho (by simp)
  have h2 := ((contDiffOn_christoffelCLM (E := 𝔼 n) x₀).clm_apply hi).clm_apply hj
  exact (((IntermediateCurvature.contDiffOn_chartMetric x₀).clm_apply ((h1.clm_apply hi).add h2)).clm_apply hk)

theorem contDiffOn_chartThetaIdx {p : ℕ} (i : Fin n) (K L : Set.powersetCard (Fin n) p) :
    ContDiffOn ℝ ∞ (chartThetaIdx x₀ i K L) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := by
  unfold chartThetaIdx
  refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun k _ ↦ ?_
  exact (contDiffOn_chartTheta x₀ i _ k).mul contDiffOn_const

end Smooth

/-! ### The frame expansion in the model space -/

section Expansion

variable (x₀ : M) {p : ℕ} (β : Form (𝔼 n) M p)

/-- **Frame expansion of `∇β` in the model space.** For a smooth form `β`, `y` in the chart
target and `K` an increasing multi-index,
`(D_{a_i} bh − Γ(a_i)·bh)(a_K) = d b_K (a_i) − ∑_L Θⁱ_{KL} b_L`. -/
theorem frameCov_apply (hβ : IsSmoothForm β) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (i : Fin n) (K : Set.powersetCard (Fin n) p) :
    (fderiv ℝ (chartRep β x₀) y (coordFrame x₀ i y) -
        derivActL (christoffelCLM x₀ y (coordFrame x₀ i y)) (chartRep β x₀ y)
          : (𝔼 n) [⋀^Fin p]→L[ℝ] ℝ) (frameTuple x₀ K y) =
      fderiv ℝ (chartComp x₀ K β) y (coordFrame x₀ i y) -
        ∑ L, chartThetaIdx x₀ i K L y * chartComp x₀ L β y := by
  classical
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  set v : (𝔼 n) := coordFrame x₀ i y with hv
  have hbh : DifferentiableAt ℝ (chartRep β x₀) y :=
    ((hβ x₀).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have hak : ∀ k, DifferentiableAt ℝ (coordFrame x₀ k) y := fun k ↦
    ((contDiffOn_coordFrame x₀ k).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  show (_ : (𝔼 n) [⋀^Fin p]→L[ℝ] ℝ) (fun l ↦ coordFrame x₀ (emb K l) y) = _
  -- the derivative of the component function
  have hev : chartComp x₀ K β =ᶠ[𝓝 y] fun y' ↦ chartRep β x₀ y' (frameTuple x₀ K y') := by
    filter_upwards [ho.mem_nhds hy] with y' hy'
    exact chartComp_eq x₀ K β hy'
  have hD := fderiv_continuousAlternatingMap_apply_apply (f := chartRep β x₀)
    (g := fun l y' ↦ coordFrame x₀ (emb K l) y') hbh (fun l ↦ hak _) v
  rw [hev.fderiv_eq]
  show _ = fderiv ℝ (fun y' ↦ chartRep β x₀ y' (fun l ↦ coordFrame x₀ (emb K l) y')) y v - _
  rw [hD]
  -- the connection term
  have hΓ : (derivActL (christoffelCLM x₀ y v) (chartRep β x₀ y) : (𝔼 n) [⋀^Fin p]→L[ℝ] ℝ) (fun l ↦ coordFrame x₀ (emb K l) y) =
      ∑ l, chartRep β x₀ y (Function.update (fun l ↦ coordFrame x₀ (emb K l) y) l (christoffelCLM x₀ y v (coordFrame x₀ (emb K l) y))) := by
    rw [derivActL_apply, derivAct_apply]
  rw [ContinuousAlternatingMap.sub_apply, hΓ]
  -- orthonormal expansion of the connection vectors
  have hn : Module.finrank ℝ (𝔼 n) = n := finrank_euclideanSpace_fin
  have hexp : ∀ l : Fin p, fderiv ℝ (coordFrame x₀ (emb K l)) y v +
      christoffelCLM x₀ y v (coordFrame x₀ (emb K l) y) = ∑ k, chartTheta x₀ i (emb K l) k y • coordFrame x₀ k y := by
    intro l
    have h := sum_smul_eq_of_orthonormal hn (chartMetric x₀ y)
      (fun u hu ↦ IntermediateCurvature.chartMetric_self_pos hy hu)
      (IntermediateCurvature.chartMetric_symm x₀ y) (fun k ↦ coordFrame x₀ k y)
      (fun j k ↦ chartMetric_coordFrame x₀ hy j k)
      (fderiv ℝ (coordFrame x₀ (emb K l)) y v + christoffelCLM x₀ y v (coordFrame x₀ (emb K l) y))
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [chartTheta, IntermediateCurvature.chartMetric_symm]
  have hsum : ∑ l, chartRep β x₀ y (Function.update (fun l ↦ coordFrame x₀ (emb K l) y) l (fderiv ℝ (coordFrame x₀ (emb K l)) y v)) +
      ∑ l, chartRep β x₀ y (Function.update (fun l ↦ coordFrame x₀ (emb K l) y) l (christoffelCLM x₀ y v (coordFrame x₀ (emb K l) y))) =
      ∑ l, ∑ k, chartTheta x₀ i (emb K l) k y *
        chartRep β x₀ y (Function.update (fun l ↦ coordFrame x₀ (emb K l) y) l (coordFrame x₀ k y)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← ContinuousAlternatingMap.map_update_add, hexp l]
    have : ∀ u : (𝔼 n), chartRep β x₀ y (Function.update (fun l ↦ coordFrame x₀ (emb K l) y) l u) =
        (chartRep β x₀ y).toContinuousLinearMap (fun l ↦ coordFrame x₀ (emb K l) y) l u := fun u ↦ rfl
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]; rfl
  have hupd : ∀ (l : Fin p) (k : Fin n), chartRep β x₀ y (Function.update (fun l ↦ coordFrame x₀ (emb K l) y) l (coordFrame x₀ k y)) =
      ∑ L, tupleCoeff p n (Function.update (fun l' ↦ (emb K l' : Fin n)) l k) L *
        chartComp x₀ L β y := by
    intro l k
    have h1 : Function.update (fun l ↦ coordFrame x₀ (emb K l) y) l (coordFrame x₀ k y) =
        fun l' ↦ coordFrame x₀ (Function.update (fun l'' ↦ (emb K l'' : Fin n)) l k l') y := by
      funext l'
      by_cases hl : l' = l
      · subst hl; simp
      · simp [Function.update_of_ne hl]
    rw [h1, tupleCoeff_spec (chartRep β x₀ y) (fun k ↦ coordFrame x₀ k y)]
    exact Finset.sum_congr rfl fun L _ ↦ by rw [chartComp_eq x₀ L β hy]; rfl
  have hfin : ∑ L, chartThetaIdx x₀ i K L y * chartComp x₀ L β y =
      ∑ l, ∑ k, chartTheta x₀ i (emb K l) k y *
        chartRep β x₀ y (Function.update (fun l ↦ coordFrame x₀ (emb K l) y) l (coordFrame x₀ k y)) := by
    simp_rw [hupd, chartThetaIdx, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
    ring
  rw [hfin]
  linarith [hsum]

end Expansion

/-! ### `⟨∇β, ∇φ⟩` in the chart -/

section CovInner

variable (x₀ : M)

/-- The orthonormal frame at `z` in the chart domain, as an orthonormal basis of `T_zM`. -/
def chartOrthoBasis {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) :
    OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) :=
  have hfd : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) :=
    inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) z) := by
    rw [Fintype.card_fin]
    exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  have ho := orthonormal_orthoFrame x₀ hz
  OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge

theorem chartOrthoBasis_apply {z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source) (k : Fin n) :
    chartOrthoBasis x₀ hz k = orthoFrame x₀ k z := by
  simp [chartOrthoBasis]

variable {p : ℕ}

theorem formCov_frame_apply (β : Form (𝔼 n) M p) (hβ : IsSmoothForm β) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (i : Fin n) (K : Set.powersetCard (Fin n) p) :
    formCov β ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) (orthoFrame x₀ i ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y))
        (fun l ↦ orthoFrame x₀ (emb K l) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) =
      fderiv ℝ (chartComp x₀ K β) y (coordFrame x₀ i y) -
        ∑ L, chartThetaIdx x₀ i K L y * chartComp x₀ L β y := by
  have hz' : (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y ∈ (chartAt (𝔼 n) x₀).source :=
    IntermediateCurvature.symm_mem_chart_source hy
  have hφ : extChartAt 𝓘(ℝ, 𝔼 n) x₀ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) = y :=
    (extChartAt 𝓘(ℝ, 𝔼 n) x₀).right_inv hy
  have hfr : ∀ k : Fin n, tangentCoordChange 𝓘(ℝ, 𝔼 n) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) x₀
      ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)
      (orthoFrame x₀ k ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y)) = coordFrame x₀ k y := by
    intro k
    unfold orthoFrame
    rw [IntermediateCurvature.tangentCoordChange_chartFrame hz', hφ]
  rw [formCov_eq_chart hβ hz']
  simp only [hfr, hφ]
  exact frameCov_apply x₀ β hβ hy i K

/-- **`⟨∇β, ∇φ⟩` in the chart.**  For smooth forms `β, φ` and `y` in the chart target,
`⟨∇β, ∇φ⟩(Ψ y) = ∑ᵢ ∑_K (db_K(aᵢ) − ∑_L Θⁱ_{KL} b_L)(dc_K(aᵢ) − ∑_L Θⁱ_{KL} c_L)`,
`b = chartComp β`, `c = chartComp φ`. -/
theorem covInner_apply_chart (β φ : Form (𝔼 n) M p) (hβ : IsSmoothForm β) (hφ : IsSmoothForm φ)
    {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    covInner β φ ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y) =
      ∑ i : Fin n, ∑ K : Set.powersetCard (Fin n) p,
        (fderiv ℝ (chartComp x₀ K β) y (coordFrame x₀ i y) -
            ∑ L, chartThetaIdx x₀ i K L y * chartComp x₀ L β y) *
          (fderiv ℝ (chartComp x₀ K φ) y (coordFrame x₀ i y) -
            ∑ L, chartThetaIdx x₀ i K L y * chartComp x₀ L φ y) := by
  set z := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm y with hzdef
  have hz : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := (extChartAt 𝓘(ℝ, 𝔼 n) x₀).map_target hy
  let B : TangentSpace 𝓘(ℝ, 𝔼 n) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) z →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w ↦ formInner (formCov β z v) (formCov φ z w))
      (fun v v' w ↦ by rw [formCov_add_dir, formInner_add_left])
      (fun c v w ↦ by rw [formCov_smul_dir, formInner_smul_left, smul_eq_mul])
      (fun v w w' ↦ by rw [formCov_add_dir, formInner_add_right])
      (fun c v w ↦ by rw [formCov_smul_dir, formInner_smul_right, smul_eq_mul])
  have h1 := sum_bilin_orthonormal (onb z) (chartOrthoBasis x₀ hz) B
  have h2 : covInner β φ z = ∑ i, B (chartOrthoBasis x₀ hz i) (chartOrthoBasis x₀ hz i) := h1
  rw [h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h3 : B (chartOrthoBasis x₀ hz i) (chartOrthoBasis x₀ hz i) =
      formInner (formCov β z (orthoFrame x₀ i z)) (formCov φ z (orthoFrame x₀ i z)) := by
    simp only [B, LinearMap.mk₂_apply, chartOrthoBasis_apply]
  rw [h3, formInner_eq_sum (chartOrthoBasis x₀ hz)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  simp only [chartOrthoBasis_apply]
  rw [formCov_frame_apply x₀ β hβ hy, formCov_frame_apply x₀ φ hφ hy]

end CovInner

end RicciGeometry
