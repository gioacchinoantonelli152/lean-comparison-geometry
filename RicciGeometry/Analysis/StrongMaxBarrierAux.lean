module

public import IntermediateCurvature.Analysis.HessianChart
public import IntermediateCurvature.PDE.ChartTransfer
public import IntermediateCurvature.Analysis.BochnerPointwise

/-!
# Chart formula for the Laplacian

Lecture notes, Theorem 12.13 (strong maximum principle).

* `chartLin`: the first-order chart coefficient `g ↦ tr (a ↦ (DQ(y) a) g + Γ(y)(a, Q(y) g))`,
  `Q = g^{ij}` (`chartQ`), `Γ` the Christoffel form (`christoffelBilin`);
* `rlap_comp_extChartAt`: for `W` of class `C²` near `φ z` with gradient field `G`, the Laplacian of
  `W ∘ φ` (`φ` the preferred chart at `x₀`) at any point `z` of the chart domain is
  `tr (Q(y) ∘ DG(y)) + chartLin x₀ y (G y)`, `y = φ z`. The Hessian formula
  `inner_rhess_eq_chart` is only available in the chart at the point itself, so the proof goes through
  the transformation law `coordVF_leviCivitaConnection` and the invariance of the trace under the
  change of frame;
* `exists_bound_chartLin`: `|chartLin x₀ y g| ≤ C ‖g‖` uniformly on compact subsets of the chart target.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- First-order chart coefficient: the trace of `a ↦ (DQ(y) a) g + Γ(y)(a, Q(y) g)`. -/
def chartLin (x₀ : M) (y g : (𝔼 n)) : ℝ :=
  ∑ i, ⟪fderiv ℝ (chartQ x₀) y (stdVec i) g +
    christoffelBilin x₀ y (stdVec i) (chartQ x₀ y g), stdVec i⟫

theorem rlap_comp_extChartAt (x₀ : M) {z : M} (hz : z ∈ (chartAt (𝔼 n) x₀).source)
    {W : (𝔼 n) → ℝ} {G : (𝔼 n) → (𝔼 n)}
    (hW : ContDiffAt ℝ 2 W (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z))
    (hG : ∀ᶠ ξ in 𝓝 (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z), HasGradientAt W (G ξ) ξ)
    (hGd : DifferentiableAt ℝ G (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z)) :
    rlap (𝔼 n) (W ∘ extChartAt 𝓘(ℝ, 𝔼 n) x₀) z =
      LinearMap.trace ℝ (𝔼 n) ((chartQ x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z)).comp
        (fderiv ℝ G (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z)) : (𝔼 n) →ₗ[ℝ] (𝔼 n)) +
      chartLin x₀ (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z) (G (extChartAt 𝓘(ℝ, 𝔼 n) x₀ z)) := by
  set φ := extChartAt 𝓘(ℝ, 𝔼 n) x₀ with hφ
  set y := φ z with hy
  have hzs : z ∈ φ.source := by rw [hφ, extChartAt_source]; exact hz
  have hyt : y ∈ φ.target := φ.map_source hzs
  set f : M → ℝ := W ∘ φ with hf
  have hfC' : ∀ ξ ∈ φ.target, ContDiffAt ℝ 2 W ξ → CMDiffAt 2 f (φ.symm ξ) := fun ξ hξt hξW ↦
    ContMDiffAt.comp_of_eq (I' := 𝓘(ℝ, 𝔼 n)) hξW.contMDiffAt
      (contMDiffAt_extChartAt' (symm_mem_chart_source (E := 𝔼 n) hξt)) (φ.right_inv hξt)
  have hzy : φ.symm y = z := φ.left_inv hzs
  have hfC : CMDiffAt 2 f z := hzy ▸ hfC' y hyt hW
  have hQd : DifferentiableAt ℝ (chartQ x₀) y :=
    ((contDiffOn_chartQ x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hyt)).differentiableAt
      (by simp)
  set Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := rgrad (E := 𝔼 n) f with hY
  have hYd : MDiffAt (T% Y) z := mdifferentiableAt_rgrad hfC
  set V := coordVF x₀ Y with hV
  have hVeq : V =ᶠ[𝓝 y] fun ξ ↦ chartQ x₀ ξ (G ξ) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hyt, hG,
      hW.eventually (by simp)] with ξ hξt hξG hξW
    have hs := symm_mem_chart_source (E := 𝔼 n) hξt
    have hs' : φ.symm ξ ∈ (chartAt (𝔼 n) x₀).source := hs
    have heq : (f ∘ φ.symm) =ᶠ[𝓝 ξ] W := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hξt] with ξ' hξ'
      simp only [hf, comp_apply, φ.right_inv hξ']
    have hgr : gradient (f ∘ φ.symm) ξ = G ξ := (hξG.congr_of_eventuallyEq heq).gradient
    have e1 : V (φ (φ.symm ξ)) = (chartFrame (E := 𝔼 n) x₀ (φ.symm ξ)).inverse (Y (φ.symm ξ)) :=
      coordVF_apply Y hs'
    rw [φ.right_inv hξt] at e1
    have e2 := rgrad_eq_chartFrame hξt ((hfC' ξ hξt hξW).mdifferentiableAt two_ne_zero)
    rw [hgr] at e2
    rw [e1]
    refine chartFrame_injective (E := 𝔼 n) hs' ?_
    exact (chartFrame_inverse_apply hs' (Y (φ.symm ξ))).trans e2
  have hVy : V y = chartQ x₀ y (G y) := hVeq.self_of_nhds
  have hDV : fderiv ℝ V y = (chartQ x₀ y).comp (fderiv ℝ G y) +
      (fderiv ℝ (chartQ x₀) y).flip (G y) := by
    rw [hVeq.fderiv_eq]; exact fderiv_clm_apply hQd hGd
  have hmem : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source ∩ (extChartAt 𝓘(ℝ, 𝔼 n) z).source ∩
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := ⟨⟨hzs, mem_extChartAt_source z⟩, hzs⟩
  have hmem' : z ∈ (extChartAt 𝓘(ℝ, 𝔼 n) z).source ∩ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source ∩
      (extChartAt 𝓘(ℝ, 𝔼 n) z).source := ⟨⟨mem_extChartAt_source z, hzs⟩, mem_extChartAt_source z⟩
  have hPQ : ∀ a : 𝔼 n, tangentCoordChange 𝓘(ℝ, 𝔼 n) z x₀ z
      (tangentCoordChange 𝓘(ℝ, 𝔼 n) x₀ z z a) = a := fun a ↦ by
    have := tangentCoordChange_comp (I := 𝓘(ℝ, 𝔼 n)) (w := x₀) (x := z) (y := x₀) (z := z)
      (v := a) hmem
    rw [tangentCoordChange_self hzs] at this
    exact this
  have hQP : ∀ a : 𝔼 n, tangentCoordChange 𝓘(ℝ, 𝔼 n) x₀ z z
      (tangentCoordChange 𝓘(ℝ, 𝔼 n) z x₀ z a) = a := fun a ↦ by
    have := tangentCoordChange_comp (I := 𝓘(ℝ, 𝔼 n)) (w := z) (x := x₀) (y := z) (z := z)
      (v := a) hmem'
    rw [tangentCoordChange_self (mem_extChartAt_source z)] at this
    exact this
  have hkey : ∀ v : TangentSpace 𝓘(ℝ, 𝔼 n) z, tangentCoordChange 𝓘(ℝ, 𝔼 n) z x₀ z
      (rhess (𝔼 n) f z v) =
      fderiv ℝ V y (tangentCoordChange 𝓘(ℝ, 𝔼 n) z x₀ z v) +
        christoffelBilin x₀ y (tangentCoordChange 𝓘(ℝ, 𝔼 n) z x₀ z v) (V y) := fun v ↦ by
    have hX : MDiffAt (T% (FiberBundle.extend (E := fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) (𝔼 n) v)) z :=
      (contMDiffAt_extend_two z _).mdifferentiableAt two_ne_zero
    have h := coordVF_leviCivitaConnection (x₀ := x₀) hz hX hYd
    rw [coordVF_eq_tangentCoordChange _ hz] at h
    rw [FiberBundle.extend_apply_self] at h
    exact h
  let Pm : (𝔼 n) →ₗ[ℝ] (𝔼 n) :=
    (tangentCoordChange 𝓘(ℝ, 𝔼 n) z x₀ z : (𝔼 n) →L[ℝ] (𝔼 n)).toLinearMap
  let Qm : (𝔼 n) →ₗ[ℝ] (𝔼 n) :=
    (tangentCoordChange 𝓘(ℝ, 𝔼 n) x₀ z z : (𝔼 n) →L[ℝ] (𝔼 n)).toLinearMap
  let Am : (𝔼 n) →ₗ[ℝ] (𝔼 n) := (rhess (𝔼 n) f z).toLinearMap
  let L1 : (𝔼 n) →ₗ[ℝ] (𝔼 n) := ((chartQ x₀ y).comp (fderiv ℝ G y)).toLinearMap
  let Rm : (𝔼 n) →ₗ[ℝ] (𝔼 n) := Pm ∘ₗ (Am ∘ₗ Qm) - L1
  have h0 : rlap (𝔼 n) f z = LinearMap.trace ℝ (𝔼 n) Am := by
    rw [rlap_eq_trace_rhess]; rfl
  have h1 : LinearMap.trace ℝ (𝔼 n) (Pm ∘ₗ (Am ∘ₗ Qm)) = LinearMap.trace ℝ (𝔼 n) Am := by
    rw [LinearMap.trace_comp_comm']
    congr 1
    refine LinearMap.ext fun a ↦ ?_
    exact congrArg Am (hQP a)
  have hRm : ∀ a, Rm a = fderiv ℝ (chartQ x₀) y a (G y) +
      christoffelBilin x₀ y a (chartQ x₀ y (G y)) := fun a ↦ by
    have := hkey (tangentCoordChange 𝓘(ℝ, 𝔼 n) x₀ z z a)
    simp only [Rm, LinearMap.sub_apply, LinearMap.comp_apply]
    change tangentCoordChange 𝓘(ℝ, 𝔼 n) z x₀ z (rhess (𝔼 n) f z
        (tangentCoordChange 𝓘(ℝ, 𝔼 n) x₀ z z a)) - (chartQ x₀ y) (fderiv ℝ G y a) = _
    rw [this, hPQ, hDV, hVy]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    abel
  have h2 : LinearMap.trace ℝ (𝔼 n) Rm = chartLin x₀ y (G y) := by
    rw [LinearMap.trace_eq_sum_inner Rm (EuclideanSpace.basisFun (Fin n) ℝ), chartLin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, hRm]
    simp [EuclideanSpace.basisFun_apply]
  rw [h0, ← h1, show Pm ∘ₗ (Am ∘ₗ Qm) = L1 + Rm by simp only [Rm]; abel, map_add, h2]

theorem christoffelBilin_smul_right {x₀ : M} {y : (𝔼 n)}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (t : ℝ) (a b : (𝔼 n)) :
    christoffelBilin x₀ y a (t • b) = t • christoffelBilin x₀ y a b := by
  rw [christoffelBilin_comm hy, christoffelBilin_smul_left hy, christoffelBilin_comm hy]

theorem chartLin_smul {x₀ : M} {y : (𝔼 n)} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (t : ℝ) (g : (𝔼 n)) : chartLin x₀ y (t • g) = t * chartLin x₀ y g := by
  unfold chartLin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, christoffelBilin_smul_right hy, ← smul_add, inner_smul_left]
  simp

theorem continuousOn_chartLin (x₀ : M) {K : Set (𝔼 n)}
    (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ContinuousOn (fun p : (𝔼 n) × (𝔼 n) ↦ chartLin x₀ p.1 p.2) (K ×ˢ univ) := by
  have hT := isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n)) x₀
  have hQc : ContinuousOn (chartQ x₀) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (contDiffOn_chartQ x₀).continuousOn
  have hdQ : ContinuousOn (fderiv ℝ (chartQ x₀)) (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target :=
    (contDiffOn_chartQ x₀).continuousOn_fderiv_of_isOpen hT (by simp)
  have hΓ : ContinuousOn (fun p : (𝔼 n) × (𝔼 n) ↦ christoffel x₀ p.1 p.2)
      ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ×ˢ univ) := fun p hp ↦
    (contDiffAt_christoffel hp.1 p.2).continuousAt.continuousWithinAt
  have hmap : MapsTo (fun p : (𝔼 n) × (𝔼 n) ↦ p.1) (K ×ˢ univ)
      (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target := fun p hp ↦ hKT hp.1
  have hQp : ContinuousOn (fun p : (𝔼 n) × (𝔼 n) ↦ chartQ x₀ p.1 p.2) (K ×ˢ univ) :=
    (hQc.comp continuousOn_fst hmap).clm_apply continuousOn_snd
  have hmap2 : ∀ v : (𝔼 n) × (𝔼 n) → (𝔼 n), ContinuousOn v (K ×ˢ univ) →
      ContinuousOn (fun p : (𝔼 n) × (𝔼 n) ↦ christoffel x₀ p.1 (v p)) (K ×ˢ univ) :=
    fun v hv ↦ hΓ.comp (continuousOn_fst.prodMk hv) fun p hp ↦ ⟨hKT hp.1, mem_univ _⟩
  unfold chartLin
  refine continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.inner ?_ continuousOn_const
  refine ContinuousOn.add ?_ ?_
  · exact ((hdQ.comp continuousOn_fst hmap).clm_apply continuousOn_const).clm_apply
      continuousOn_snd
  · unfold christoffelBilin
    exact (((hmap2 _ (continuousOn_const.add hQp)).sub
      (hmap2 _ continuousOn_const)).sub (hmap2 _ hQp)).const_smul (1 / 2 : ℝ)

theorem exists_bound_chartLin (x₀ : M) {K : Set (𝔼 n)} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    ∃ C : ℝ, ∀ y ∈ K, ∀ g : (𝔼 n), |chartLin x₀ y g| ≤ C * ‖g‖ := by
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : (𝔼 n)) 1)).exists_bound_of_continuousOn
    ((continuousOn_chartLin x₀ hKT).mono (prod_mono subset_rfl (subset_univ _)))
  refine ⟨C, fun y hy g ↦ ?_⟩
  rcases eq_or_ne g 0 with rfl | hg
  · have h0 := chartLin_smul (hKT hy) 0 (0 : (𝔼 n))
    simp only [zero_smul, zero_mul] at h0
    simp [h0]
  · have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hu : ‖‖g‖⁻¹ • g‖ ≤ 1 := by rw [norm_smul]; simp [hn.ne']
    have := hC (y, ‖g‖⁻¹ • g) ⟨hy, by simpa using hu⟩
    have e : chartLin x₀ y g = ‖g‖ * chartLin x₀ y (‖g‖⁻¹ • g) := by
      rw [← chartLin_smul (hKT hy), smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [e, abs_mul, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using this) hn.le

end RicciGeometry
