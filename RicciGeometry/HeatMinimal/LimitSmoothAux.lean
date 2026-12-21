module

public import RicciGeometry.HeatMinimal.Limit
public import RicciGeometry.HeatMinimal.SmoothLimit
public import RicciGeometry.Heat.SpaceTimeLap

/-!
# The minimal heat kernel: chart tools for smoothness and the heat equation

* `hm_extChartAt_triple_apply`, `hm_extChartAt_triple_symm_apply`, `hm_extChartAt_triple_source`,
  `hm_extChartAt_triple_target`: the extended chart of `(M × M) × ℝ` at `((x, y), t)` is the product of
  the extended charts at `x`, `y` and the identity;
* `hm_contDiffAt_chart_triple` (chart reading of a function smooth at a point) and its converse
  `hm_contMDiffAt_of_chart_triple` (the converse of `contDiffOn_chart_triple`, `Heat/HeatKernelBasic`);
* `hm_slice_iteratedFDeriv_le`: derivative bounds pass to the slice `v ↦ G ((v, b), s)`;
* `hm_tendsto_fderiv_of_iter1`, `hm_gradient_tendsto`: from uniform `C^m` bounds and pointwise
  convergence on a ball, the gradients and their derivatives converge at the centre;
* `hmChartKer` (a kernel read in the charts at `x`, `y`) and `hmLim_chart_data`: around every
  `((x, y), t)`, `t > 0`, the chart readings of the Dirichlet kernels `p_{Ω (j + k₀)}` are `C^∞` on a
  ball, have `C^m` bounds uniform in `j` for every `m` (`hmHeatKer_chart_triple_bound`) and converge
  pointwise to the chart reading of `minHeatKer` (the inputs of `contDiffOn_of_tendsto_of_bounded`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal NNReal Manifold ContDiff Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Triple charts -/

section Chart

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 n) M]

theorem hm_extChartAt_triple_apply (P p : (M × M) × ℝ) :
    extChartAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) P p =
      ((extChartAt 𝓘(ℝ, 𝔼 n) P.1.1 p.1.1, extChartAt 𝓘(ℝ, 𝔼 n) P.1.2 p.1.2), p.2) := by
  rw [extChartAt_prod, extChartAt_prod]
  rfl

theorem hm_extChartAt_triple_symm_apply (P : (M × M) × ℝ) (q : ((𝔼 n) × (𝔼 n)) × ℝ) :
    (extChartAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) P).symm q =
      (((extChartAt 𝓘(ℝ, 𝔼 n) P.1.1).symm q.1.1, (extChartAt 𝓘(ℝ, 𝔼 n) P.1.2).symm q.1.2),
        q.2) := by
  rw [extChartAt_prod, extChartAt_prod]
  rfl

theorem hm_extChartAt_triple_source (P : (M × M) × ℝ) :
    (extChartAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) P).source =
      ((extChartAt 𝓘(ℝ, 𝔼 n) P.1.1).source ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) P.1.2).source) ×ˢ univ := by
  rw [extChartAt_prod, extChartAt_prod]
  simp [PartialEquiv.prod_source]

theorem hm_extChartAt_triple_target (P : (M × M) × ℝ) :
    (extChartAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) P).target =
      ((extChartAt 𝓘(ℝ, 𝔼 n) P.1.1).target ×ˢ (extChartAt 𝓘(ℝ, 𝔼 n) P.1.2).target) ×ˢ univ := by
  rw [extChartAt_prod, extChartAt_prod]
  simp [PartialEquiv.prod_target]

variable [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]

/-- A function smooth at `((Ψ₁ a, Ψ₂ b), s)` has a `C^∞` chart reading at `((a, b), s)`. -/
theorem hm_contDiffAt_chart_triple {F : (M × M) × ℝ → ℝ} (x₀ y₀ : M)
    {q : ((𝔼 n) × (𝔼 n)) × ℝ} (h₁ : q.1.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (h₂ : q.1.2 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) y₀).target)
    (hF : ContMDiffAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ F
      (((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.1.1, (extChartAt 𝓘(ℝ, 𝔼 n) y₀).symm q.1.2), q.2)) :
    ContDiffAt ℝ ∞ (fun q : ((𝔼 n) × (𝔼 n)) × ℝ ↦
      F (((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.1.1, (extChartAt 𝓘(ℝ, 𝔼 n) y₀).symm q.1.2), q.2))
      q := by
  have hT : q ∈ (extChartAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ))
      (((x₀, y₀), q.2) : (M × M) × ℝ)).target := by
    rw [hm_extChartAt_triple_target]
    exact ⟨⟨h₁, h₂⟩, trivial⟩
  have hs := (contMDiffOn_extChartAt_symm (n := ∞)
    (I := (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) (((x₀, y₀), q.2) : (M × M) × ℝ)).contMDiffAt
    ((isOpen_extChartAt_target _).mem_nhds hT)
  have hc : ContMDiffAt 𝓘(ℝ, ((𝔼 n) × (𝔼 n)) × ℝ) 𝓘(ℝ) ∞
      (F ∘ (extChartAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ))
        (((x₀, y₀), q.2) : (M × M) × ℝ)).symm) q := by
    refine ContMDiffAt.comp q ?_ hs
    rw [hm_extChartAt_triple_symm_apply]
    exact hF
  have he : (F ∘ (extChartAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ))
      (((x₀, y₀), q.2) : (M × M) × ℝ)).symm) = fun q : ((𝔼 n) × (𝔼 n)) × ℝ ↦
      F (((extChartAt 𝓘(ℝ, 𝔼 n) x₀).symm q.1.1, (extChartAt 𝓘(ℝ, 𝔼 n) y₀).symm q.1.2), q.2) := by
    funext q'
    rw [comp_apply, hm_extChartAt_triple_symm_apply]
  rw [← he]
  exact hc.contDiffAt

/-- **Chart criterion (converse of `contDiffOn_chart_triple`).** If the reading of `F` in the charts
at `P.1.1`, `P.1.2` (and the time variable) is `C^∞` at the chart point of `P`, then `F` is `C^∞` at
`P`. -/
theorem hm_contMDiffAt_of_chart_triple {F : (M × M) × ℝ → ℝ} (P : (M × M) × ℝ)
    (hG : ContDiffAt ℝ ∞ (fun q : ((𝔼 n) × (𝔼 n)) × ℝ ↦
      F (((extChartAt 𝓘(ℝ, 𝔼 n) P.1.1).symm q.1.1, (extChartAt 𝓘(ℝ, 𝔼 n) P.1.2).symm q.1.2), q.2))
      ((extChartAt 𝓘(ℝ, 𝔼 n) P.1.1 P.1.1, extChartAt 𝓘(ℝ, 𝔼 n) P.1.2 P.1.2), P.2)) :
    ContMDiffAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ F P := by
  set G : ((𝔼 n) × (𝔼 n)) × ℝ → ℝ := fun q ↦
    F (((extChartAt 𝓘(ℝ, 𝔼 n) P.1.1).symm q.1.1, (extChartAt 𝓘(ℝ, 𝔼 n) P.1.2).symm q.1.2), q.2)
    with hGdef
  have h1 : ContMDiffAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (G ∘ extChartAt ((𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) P) P := by
    refine ContMDiffAt.comp P ?_ contMDiffAt_extChartAt
    rw [hm_extChartAt_triple_apply]
    exact hG.contMDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds
    (I := (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n)).prod 𝓘(ℝ, ℝ)) P] with p hp
  rw [hm_extChartAt_triple_source] at hp
  rw [comp_apply, hm_extChartAt_triple_apply, hGdef]
  dsimp only
  rw [(extChartAt 𝓘(ℝ, 𝔼 n) P.1.1).left_inv hp.1.1, (extChartAt 𝓘(ℝ, 𝔼 n) P.1.2).left_inv hp.1.2]

end Chart

/-! ### Slices, gradients -/

section Slice

variable {n : ℕ}

/-- Derivative bounds pass to the slice `v ↦ G ((v, b), s)`. -/
theorem hm_slice_iteratedFDeriv_le {O : Set (((𝔼 n) × (𝔼 n)) × ℝ)} (hO : IsOpen O)
    {G : ((𝔼 n) × (𝔼 n)) × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G O) (b : 𝔼 n) (s : ℝ) (m : ℕ) {A : ℝ}
    (hA : ∀ q ∈ O, ‖iteratedFDeriv ℝ m G q‖ ≤ A) {v : 𝔼 n} (hv : ((v, b), s) ∈ O) :
    ‖iteratedFDeriv ℝ m (fun v ↦ G ((v, b), s)) v‖ ≤ A := by
  set c : ((𝔼 n) × (𝔼 n)) × ℝ := ((0, b), s) with hc
  set L : (𝔼 n) →L[ℝ] ((𝔼 n) × (𝔼 n)) × ℝ :=
    (ContinuousLinearMap.inl ℝ ((𝔼 n) × (𝔼 n)) ℝ).comp (ContinuousLinearMap.inl ℝ (𝔼 n) (𝔼 n))
    with hL
  have hLn : ‖L‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := ContinuousLinearMap.norm_inl_le_one (𝕜 := ℝ) (E := (𝔼 n) × (𝔼 n)) (F := ℝ)
    have h2 := ContinuousLinearMap.norm_inl_le_one (𝕜 := ℝ) (E := 𝔼 n) (F := 𝔼 n)
    calc ‖_‖ * ‖_‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hO' : IsOpen ((fun q ↦ q + c) ⁻¹' O) := hO.preimage (continuous_id.add continuous_const)
  have hG' : ContDiffOn ℝ ∞ (fun q ↦ G (q + c)) ((fun q ↦ q + c) ⁻¹' O) :=
    hG.comp (contDiff_id.add contDiff_const).contDiffOn fun q hq ↦ hq
  have hA' : ∀ q ∈ (fun q ↦ q + c) ⁻¹' O, ‖iteratedFDeriv ℝ m (fun q ↦ G (q + c)) q‖ ≤ A := by
    intro q hq
    rw [iteratedFDeriv_comp_add_right]
    exact hA _ hq
  have hfun : (fun v ↦ G ((v, b), s)) = (fun q ↦ G (q + c)) ∘ L := by
    funext v
    simp [L, c]
  rw [hfun]
  exact hm_iteratedFDeriv_comp_clm_le hO' hG' L hLn m hA' v (by simpa [L, c] using hv)

theorem hm_fderiv_eq_curry1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (v : E) :
    fderiv ℝ f v = continuousMultilinearCurryFin1 ℝ E F (iteratedFDeriv ℝ 1 f v) := by
  ext h
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  rfl

theorem hm_tendsto_fderiv_of_iter1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → E → F} {g : E → F} {v : E}
    (h : Tendsto (fun j ↦ iteratedFDeriv ℝ 1 (f j) v) atTop (𝓝 (iteratedFDeriv ℝ 1 g v))) :
    Tendsto (fun j ↦ fderiv ℝ (f j) v) atTop (𝓝 (fderiv ℝ g v)) := by
  rw [show (fun j ↦ fderiv ℝ (f j) v) =
      fun j ↦ continuousMultilinearCurryFin1 ℝ E F (iteratedFDeriv ℝ 1 (f j) v) from
    funext fun j ↦ hm_fderiv_eq_curry1 _ _, hm_fderiv_eq_curry1 g v]
  exact ((continuousMultilinearCurryFin1 ℝ E F).continuous.tendsto _).comp h

/-- **Convergence of gradients and of their derivatives** at the centre of a ball, from uniform
`C^m` bounds (all `m`) and pointwise convergence (applied to `w j`, then to `∇ (w j)`). -/
theorem hm_gradient_tendsto {w : ℕ → (𝔼 n) → ℝ} {W : (𝔼 n) → ℝ} {v₀ : 𝔼 n} {r : ℝ} (hr : 0 < r)
    (hf : ∀ j, ContDiffOn ℝ ∞ (w j) (ball v₀ r))
    (hb : ∀ m, ∃ C, ∀ j, ∀ v ∈ ball v₀ r, ‖iteratedFDeriv ℝ m (w j) v‖ ≤ C)
    (hlim : ∀ v ∈ ball v₀ r, Tendsto (fun j ↦ w j v) atTop (𝓝 (W v))) :
    Tendsto (fun j ↦ gradient (w j) v₀) atTop (𝓝 (gradient W v₀)) ∧
      Tendsto (fun j ↦ fderiv ℝ (gradient (w j)) v₀) atTop (𝓝 (fderiv ℝ (gradient W) v₀)) := by
  obtain ⟨-, hU, -⟩ := contDiffOn_of_tendsto_of_bounded hf hb hlim
  have hg : ∀ v ∈ ball v₀ r, Tendsto (fun j ↦ gradient (w j) v) atTop (𝓝 (gradient W v)) := by
    intro v hv
    have h1 := hm_tendsto_fderiv_of_iter1 ((hU 1).tendsto_at hv)
    exact ((InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous.tendsto _).comp h1
  have hgf : ∀ j, ContDiffOn ℝ ∞ (gradient (w j)) (ball v₀ r) := by
    intro j
    have h1 : ContDiffOn ℝ ∞ (fun v ↦ fderiv ℝ (w j) v) (ball v₀ r) :=
      (hf j).fderiv_of_isOpen isOpen_ball (by simp)
    exact (InnerProductSpace.toDual ℝ (𝔼 n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn h1
  have hgb : ∀ m, ∃ C, ∀ j, ∀ v ∈ ball v₀ r, ‖iteratedFDeriv ℝ m (gradient (w j)) v‖ ≤ C := by
    intro m
    obtain ⟨C, hC⟩ := hb (m + 1)
    refine ⟨C, fun j v hv ↦ ?_⟩
    have he : gradient (w j) =
        ((InnerProductSpace.toDual ℝ (𝔼 n)).symm : StrongDual ℝ (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n)) ∘
          fderiv ℝ (w j) := rfl
    rw [he, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]
    exact hC j v hv
  obtain ⟨-, hU', -⟩ := contDiffOn_of_tendsto_of_bounded hgf hgb hg
  exact ⟨hg v₀ (mem_ball_self hr), hm_tendsto_fderiv_of_iter1 ((hU' 1).tendsto_at (mem_ball_self hr))⟩

end Slice

end RicciGeometry
