module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Flows of `C¹` vector fields: uniqueness and differentiability in the initial point

Let `E` be a real Banach space and `F : E → E` a vector field which is `C¹` on an open set `U`.

* `eqOn_Ioo_of_hasDerivAt`: two integral curves of `F` on an open interval which agree at one time
  agree on the whole interval (only one of them needs to be known to stay in `U`).
* `norm_le_gronwallBound_abs_of_hasDerivAt`: a two-sided Grönwall estimate on `(-ε, ε)`.
* `hasFDerivAt_uncurry_of_uniform`: joint differentiability of `(x, t) ↦ f x t` from a
  differentiability estimate in `x` that is uniform in `t`, continuity of the `x`-derivative in `t`
  and differentiability in `t`.
* `exists_flow_hasFDerivAt`: **the `C¹` step.** Near every `x₀ ∈ U` there is a local flow
  `φ : E → ℝ → E` of `F`, defined on `ball x₀ r × (-ε, ε)` and staying in `U`, together with the
  solution `D x` of the variational equation `D' = DF(φ x t) ∘ D`, `D x 0 = id`, such that
  `(x, t) ↦ φ x t` has Fréchet derivative `(h, s) ↦ D x t h + s • F (φ x t)` at every point.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Function
open scoped Topology NNReal

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Uniqueness on an open interval -/

/-- **Uniqueness of integral curves on an open interval.** If `F` is `C¹` on the open set `U`,
`α` is an integral curve of `F` on `(a, b)` staying in `U`, `β` is an integral curve of `F` on
`(a, b)`, and they agree at some `t₀ ∈ (a, b)`, then they agree on `(a, b)`. -/
theorem eqOn_Ioo_of_hasDerivAt {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {α β : ℝ → E}
    (hα : ∀ t ∈ Ioo a b, α t ∈ U ∧ HasDerivAt α (F (α t)) t)
    (hβ : ∀ t ∈ Ioo a b, HasDerivAt β (F (β t)) t) (h₀ : α t₀ = β t₀) :
    EqOn α β (Ioo a b) := by
  have hloc : ∀ t ∈ Ioo a b, α t = β t → ∀ᶠ τ in 𝓝 t, α τ = β τ := by
    intro t ht heq
    have hFt : ContDiffAt ℝ 1 F (α t) := hF.contDiffAt (hU.mem_nhds (hα t ht).1)
    obtain ⟨K, s, hs, hlip⟩ := hFt.exists_lipschitzOnWith
    have hIoo : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
    have hαs : ∀ᶠ τ in 𝓝 t, α τ ∈ s := (hα t ht).2.continuousAt.preimage_mem_nhds hs
    have hβs : ∀ᶠ τ in 𝓝 t, β τ ∈ s := (hβ t ht).continuousAt.preimage_mem_nhds (heq ▸ hs)
    refine ODE_solution_unique_of_eventually (v := fun _ ↦ F) (s := fun _ ↦ s) (K := K)
      (.of_forall fun _ ↦ hlip) ?_ ?_ heq
    · filter_upwards [hIoo, hαs] with τ hτ hτs using ⟨(hα τ hτ).2, hτs⟩
    · filter_upwards [hIoo, hβs] with τ hτ hτs using ⟨hβ τ hτ, hτs⟩
  set u : Set ℝ := {t | ∀ᶠ τ in 𝓝 t, α τ = β τ} with hu_def
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hsub : Ioo a b ⊆ u := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hu ⟨t₀, ht₀, hloc t₀ ht₀ h₀⟩ ?_
    rintro t ⟨htc, ht⟩
    refine hloc t ht ?_
    have hc : ContinuousWithinAt (fun τ ↦ α τ - β τ) u t :=
      ((hα t ht).2.continuousAt.sub (hβ t ht).continuousAt).continuousWithinAt
    have := hc.mem_closure htc (t := {0}) (fun τ hτ ↦ by
      simp [(show ∀ᶠ τ' in 𝓝 τ, α τ' = β τ' from hτ).self_of_nhds])
    rwa [closure_singleton, mem_singleton_iff, sub_eq_zero] at this
  exact fun t ht ↦ (show ∀ᶠ τ in 𝓝 t, α τ = β τ from hsub ht).self_of_nhds

/-! ### A two-sided Grönwall estimate -/

lemma gronwallBound_zero_eq_mul (K c x : ℝ) :
    gronwallBound 0 K c x = c * gronwallBound 0 K 1 x := by
  by_cases hK : K = 0
  · simp [gronwallBound_K0, hK]
  · simp only [gronwallBound_of_K_ne_0 hK]
    ring

/-- **Two-sided Grönwall estimate.** If `e(0) = 0` and `‖e'‖ ≤ K ‖e‖ + c` on `(-ε, ε)`, then
`‖e s‖ ≤ gronwallBound 0 K c |s|` there. -/
theorem norm_le_gronwallBound_abs_of_hasDerivAt {e e' : ℝ → E} {ε K c : ℝ}
    (he : ∀ s ∈ Ioo (-ε) ε, HasDerivAt e (e' s) s) (h0 : e 0 = 0)
    (hb : ∀ s ∈ Ioo (-ε) ε, ‖e' s‖ ≤ K * ‖e s‖ + c) :
    ∀ s ∈ Ioo (-ε) ε, ‖e s‖ ≤ gronwallBound 0 K c |s| := by
  intro s hs
  rcases le_total 0 s with h | h
  · have hsub : Icc 0 s ⊆ Ioo (-ε) ε := fun τ hτ ↦
      ⟨by linarith [hτ.1, hs.1, hs.2], lt_of_le_of_lt hτ.2 hs.2⟩
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (f' := e') (δ := 0) (K := K)
      (ε := c) (a := 0) (b := s)
      (fun τ hτ ↦ (he τ (hsub hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (he τ (hsub (Ico_subset_Icc_self hτ))).hasDerivWithinAt)
      (by simp [h0]) (fun τ hτ ↦ hb τ (hsub (Ico_subset_Icc_self hτ))) s ⟨h, le_rfl⟩
    simpa [abs_of_nonneg h] using this
  · have hsub : ∀ τ ∈ Icc 0 (-s), -τ ∈ Ioo (-ε) ε := fun τ hτ ↦
      ⟨by linarith [hτ.1, hτ.2, hs.1, hs.2], by linarith [hτ.1, hτ.2, hs.1, hs.2]⟩
    have hd : ∀ τ ∈ Icc 0 (-s), HasDerivAt (fun τ ↦ e (-τ)) (-e' (-τ)) τ := fun τ hτ ↦ by
      have := (he (-τ) (hsub τ hτ)).scomp τ (hasDerivAt_neg τ)
      simpa [Function.comp_def] using this
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun τ ↦ e (-τ))
      (f' := fun τ ↦ -e' (-τ)) (δ := 0) (K := K) (ε := c) (a := 0) (b := -s)
      (fun τ hτ ↦ (hd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hd τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (by simp [h0]) (fun τ hτ ↦ by
        simpa [norm_neg] using hb (-τ) (hsub τ (Ico_subset_Icc_self hτ))) (-s)
      ⟨by linarith, le_rfl⟩
    simpa [abs_of_nonpos h] using this

/-! ### Joint differentiability from a uniform estimate -/

/-- **Joint differentiability.** Suppose that `f x' s - f x s - A s (x' - x) = o(‖x' - x‖)`
uniformly for `s` in a neighbourhood `J` of `t`, that `A` is continuous at `t`, and that `f x` has
derivative `v` at `t`. Then `(x, t) ↦ f x t` has Fréchet derivative `(h, k) ↦ A t h + k • v`. -/
theorem hasFDerivAt_uncurry_of_uniform {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → ℝ → G} {A : ℝ → E →L[ℝ] G} {x : E} {t : ℝ} {v : G} {J : Set ℝ} (hJ : J ∈ 𝓝 t)
    (hunif : ∀ η > 0, ∀ᶠ x' in 𝓝 x, ∀ s ∈ J, ‖f x' s - f x s - A s (x' - x)‖ ≤ η * ‖x' - x‖)
    (hA : ContinuousAt A t) (hv : HasDerivAt (f x) v t) :
    HasFDerivAt (uncurry f) ((A t).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight v) (x, t) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hc3 : 0 < c / 3 := by positivity
  have h1 : ∀ᶠ h : E in 𝓝 0, ∀ s ∈ J, ‖f (x + h) s - f x s - A s h‖ ≤ c / 3 * ‖h‖ := by
    have : Tendsto (fun h : E ↦ x + h) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : E)))
    filter_upwards [this.eventually (hunif (c / 3) hc3)] with h hh s hs
    simpa using hh s hs
  have htk : Tendsto (fun k : ℝ ↦ t + k) (𝓝 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have h2 : ∀ᶠ k : ℝ in 𝓝 0, t + k ∈ J ∧ ‖A (t + k) - A t‖ ≤ c / 3 ∧
      ‖f x (t + k) - f x t - k • v‖ ≤ c / 3 * ‖k‖ := by
    have hA' : ∀ᶠ s in 𝓝 t, A s ∈ closedBall (A t) (c / 3) :=
      hA.eventually (closedBall_mem_nhds (A t) hc3)
    have hv' := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hv) hc3
    filter_upwards [htk.eventually hJ, htk.eventually hA', hv'] with k hk1 hk2 hk3
    exact ⟨hk1, by simpa [dist_eq_norm] using hk2, hk3⟩
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk h2] with ⟨h, k⟩ ⟨hh, hk1, hk2, hk3⟩
  have hnh : ‖h‖ ≤ ‖(h, k)‖ := norm_fst_le (h, k)
  have hnk : ‖k‖ ≤ ‖(h, k)‖ := norm_snd_le (h, k)
  have e1 := hh (t + k) hk1
  have e2 : ‖(A (t + k) - A t) h‖ ≤ c / 3 * ‖h‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have hsplit : uncurry f ((x, t) + (h, k)) - uncurry f (x, t) -
      ((A t).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight v) (h, k) =
      (f (x + h) (t + k) - f x (t + k) - A (t + k) h) + (A (t + k) - A t) h +
        (f x (t + k) - f x t - k • v) := by
    simp only [Prod.mk_add_mk, uncurry_apply_pair, FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
      FunLike.coe_sub, Pi.sub_apply]
    abel
  rw [hsplit]
  calc _ ≤ ‖f (x + h) (t + k) - f x (t + k) - A (t + k) h‖ + ‖(A (t + k) - A t) h‖ +
        ‖f x (t + k) - f x t - k • v‖ := norm_add₃_le
    _ ≤ c / 3 * ‖h‖ + c / 3 * ‖h‖ + c / 3 * ‖k‖ := by gcongr
    _ ≤ c / 3 * ‖(h, k)‖ + c / 3 * ‖(h, k)‖ + c / 3 * ‖(h, k)‖ := by gcongr
    _ = c * ‖(h, k)‖ := by ring

/-! ### Uniform continuity near a compact set -/

lemma exists_forall_dist_lt_of_isCompact {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {s : Set α} (hs : IsCompact s) {f : α → β}
    (hf : ∀ a ∈ s, ContinuousAt f a) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y ∈ s, ∀ z, dist y z < δ → dist (f y) (f z) < η := by
  have := hs.uniformContinuousAt_of_continuousAt f hf (Metric.dist_mem_uniformity hη)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_uniformity_dist.1 this
  exact ⟨δ, hδ, fun y hy z hz ↦ hδs hz hy⟩

/-! ### The Picard–Lindelöf flow, with its range -/

/-- Picard–Lindelöf local flow, recording also that the solutions stay in the closed ball
`closedBall x₀ a` (a repackaging of
`IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith`). -/
theorem exists_flow_mem_closedBall_of_isPicardLindelof [CompleteSpace E] {f : ℝ → E → E}
    {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ : E} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ α : E → ℝ → E, (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt (α x) (f t (α x t)) (Icc tmin tmax) t ∧
        α x t ∈ closedBall x₀ a) ∧
      ∃ L' : ℝ≥0, ∀ t ∈ Icc tmin tmax, LipschitzOnWith L' (α · t) (closedBall x₀ r) := by
  classical
  have (x) (hx : x ∈ closedBall x₀ r) := ODE.FunSpace.exists_isFixedPt_next hf hx
  choose α hα using this
  set α' := fun (x : E) ↦ if hx : x ∈ closedBall x₀ r then
    α x hx |>.compProj else 0 with hα'
  refine ⟨α', fun x hx ↦ ⟨?_, fun t ht ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hα']
    beta_reduce
    rw [dite_eq_left hx, ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · rw [hα']
    beta_reduce
    rw [dite_eq_left hx, ODE.FunSpace.compProj_apply]
    apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      (α x hx |>.continuous_compProj.continuousOn)
      (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  · simp only [hα', dite_eq_left hx]
    exact (α x hx).compProj_mem_closedBall hf.mul_max_le
  · obtain ⟨L', h⟩ := ODE.FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
    refine ⟨L', fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simp_rw [hα']
    rw [dite_eq_left hx, dite_eq_left hy, ODE.FunSpace.compProj_apply,
      ODE.FunSpace.compProj_apply, ← ODE.FunSpace.toContinuousMap_apply_eq_apply,
      ← ODE.FunSpace.toContinuousMap_apply_eq_apply]
    have : Nonempty (Icc tmin tmax) := ⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)

/-! ### The `C¹` step -/

/-- **Differentiability of the flow in the initial point (the `C¹` step).** Let `F` be `C¹` on
the open set `U ∋ x₀`. There are `ε, r > 0`, a local flow `φ` of `F` on `ball x₀ r × (-ε, ε)`
staying in `U`, and the solutions `D x` of the variational equation `D' = DF(φ x t) ∘ D`,
`D x 0 = id`, such that `(x, t) ↦ φ x t` has derivative `(h, s) ↦ D x t h + s • F (φ x t)` at
every point of `ball x₀ r × (-ε, ε)`. -/
theorem exists_flow_hasFDerivAt [CompleteSpace E] {F : E → E} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ φ : E → ℝ → E, ∃ D : E → ℝ → E →L[ℝ] E,
      ∀ x ∈ ball x₀ r, φ x 0 = x ∧ D x 0 = ContinuousLinearMap.id ℝ E ∧
        ∀ t ∈ Ioo (-ε) ε, φ x t ∈ U ∧ HasDerivAt (φ x) (F (φ x t)) t ∧
          HasDerivAt (D x) ((fderiv ℝ F (φ x t)).comp (D x t)) t ∧
          HasFDerivAt (uncurry φ) ((D x t).comp (ContinuousLinearMap.fst ℝ E ℝ) +
            (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F (φ x t))) (x, t) := by
  /- Constants: on `closedBall x₀ a₀ ⊆ U` the derivative is bounded by `K₀`, `F` is
  `K₀`-Lipschitz and bounded by `L₀`. -/
  have hFd : ContinuousOn (fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ F z := fun z hz ↦
    (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  set K₀ : ℝ := ‖fderiv ℝ F x₀‖ + 1 with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ball x₀ δ ⊆ U ∩ {z | ‖fderiv ℝ F z‖ < K₀} := by
    refine Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hx₀) ?_)
    exact (hFd.continuousAt (hU.mem_nhds hx₀)).norm.eventually (gt_mem_nhds (lt_add_one _))
  set a₀ : ℝ := δ / 2 with ha₀
  have ha₀pos : 0 < a₀ := by positivity
  have hcb : closedBall x₀ a₀ ⊆ ball x₀ δ := closedBall_subset_ball (half_lt_self hδ)
  have hcbU : closedBall x₀ a₀ ⊆ U := fun z hz ↦ (hδU (hcb hz)).1
  have hcbK : ∀ z ∈ closedBall x₀ a₀, ‖fderiv ℝ F z‖ ≤ K₀ := fun z hz ↦ (hδU (hcb hz)).2.le
  have hlip : ∀ y ∈ closedBall x₀ a₀, ∀ z ∈ closedBall x₀ a₀, ‖F z - F y‖ ≤ K₀ * ‖z - y‖ :=
    fun y hy z hz ↦ (convex_closedBall x₀ a₀).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ hdiff w (hcbU hw)) hcbK hy hz
  set L₀ : ℝ := K₀ * a₀ + ‖F x₀‖ with hL₀
  have hL₀pos : 0 ≤ L₀ := by positivity
  have hFb : ∀ z ∈ closedBall x₀ a₀, ‖F z‖ ≤ L₀ := by
    intro z hz
    have h1 := hlip x₀ (mem_closedBall_self ha₀pos.le) z hz
    have h2 : ‖z - x₀‖ ≤ a₀ := mem_closedBall_iff_norm.1 hz
    calc ‖F z‖ ≤ ‖F z - F x₀‖ + ‖F x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ K₀ * ‖z - x₀‖ + ‖F x₀‖ := by gcongr
      _ ≤ L₀ := by rw [hL₀]; gcongr
  set ε : ℝ := min (a₀ / (2 * (L₀ + 1))) (1 / (2 * K₀)) with hε
  have hεpos : 0 < ε := by positivity
  have hLε : L₀ * ε ≤ a₀ / 2 := by
    calc L₀ * ε ≤ L₀ * (a₀ / (2 * (L₀ + 1))) := by gcongr; exact min_le_left _ _
      _ = a₀ / 2 * (L₀ / (L₀ + 1)) := by field_simp
      _ ≤ a₀ / 2 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
      _ = a₀ / 2 := mul_one _
  have hKε : K₀ * ε ≤ 1 / 2 := by
    calc K₀ * ε ≤ K₀ * (1 / (2 * K₀)) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  /- The flow, from Picard–Lindelöf. -/
  have ht0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hεpos.le⟩
  set aN : ℝ≥0 := ⟨a₀, ha₀pos.le⟩ with haN
  set rN : ℝ≥0 := ⟨a₀ / 2, by positivity⟩ with hrN
  set LN : ℝ≥0 := ⟨L₀, hL₀pos⟩ with hLN
  set KN : ℝ≥0 := ⟨K₀, hK₀pos.le⟩ with hKN
  have haN' : (aN : ℝ) = a₀ := rfl
  have hrN' : (rN : ℝ) = a₀ / 2 := rfl
  have hLN' : (LN : ℝ) = L₀ := rfl
  have hKN' : (KN : ℝ) = K₀ := rfl
  have hPL : IsPicardLindelof (fun _ ↦ F) (tmin := -ε) (tmax := ε) ⟨0, ht0⟩ x₀ aN rN LN KN := by
    apply IsPicardLindelof.of_time_independent
    · rw [haN', hLN']
      exact hFb
    · rw [haN']
      exact LipschitzOnWith.of_dist_le_mul fun z hz y hy ↦ by
        rw [hKN', dist_eq_norm, dist_eq_norm]
        exact hlip y hy z hz
    · rw [haN', hrN', hLN']
      simp only [sub_zero, zero_sub, neg_neg, max_self]
      linarith
  obtain ⟨φ, hφ, L', hL'⟩ := exists_flow_mem_closedBall_of_isPicardLindelof hPL
  have hφ' : ∀ x ∈ closedBall x₀ (a₀ / 2), φ x 0 = x ∧ ∀ t ∈ Icc (-ε) ε,
      HasDerivWithinAt (φ x) (F (φ x t)) (Icc (-ε) ε) t ∧ φ x t ∈ closedBall x₀ a₀ := by
    rw [← hrN', ← haN']
    exact hφ
  have hLip : ∀ t ∈ Icc (-ε) ε, LipschitzOnWith L' (φ · t) (closedBall x₀ (a₀ / 2)) := by
    rw [← hrN']
    exact hL'
  have hφIoo : ∀ x ∈ closedBall x₀ (a₀ / 2), ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt (φ x) (F (φ x t)) t := fun x hx t ht ↦
    ((hφ' x hx).2 t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hφcont : ∀ x ∈ closedBall x₀ (a₀ / 2), ContinuousOn (φ x) (Icc (-ε) ε) :=
    fun x hx t ht ↦ ((hφ' x hx).2 t ht).1.continuousWithinAt
  have hφmem : ∀ x ∈ closedBall x₀ (a₀ / 2), ∀ t ∈ Icc (-ε) ε, φ x t ∈ closedBall x₀ a₀ :=
    fun x hx t ht ↦ ((hφ' x hx).2 t ht).2
  /- The variational equation, again from Picard–Lindelöf (it is linear, and `K₀ ε ≤ 1/2`). -/
  have hvar : ∀ x ∈ closedBall x₀ (a₀ / 2), ∃ Dx : ℝ → E →L[ℝ] E,
      Dx 0 = ContinuousLinearMap.id ℝ E ∧ ∀ t ∈ Icc (-ε) ε,
        HasDerivWithinAt Dx ((fderiv ℝ F (φ x t)).comp (Dx t)) (Icc (-ε) ε) t := by
    intro x hx
    have hPL' : IsPicardLindelof (fun t (A : E →L[ℝ] E) ↦ (fderiv ℝ F (φ x t)).comp A)
        (tmin := -ε) (tmax := ε) ⟨0, ht0⟩ (ContinuousLinearMap.id ℝ E) 1 0
        (2 * KN) KN := by
      refine ⟨fun t ht ↦ ?_, fun A _ ↦ ?_, fun t ht A hA ↦ ?_, ?_⟩
      · refine LipschitzOnWith.of_dist_le_mul fun A _ B _ ↦ ?_
        rw [hKN', dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by gcongr; exact hcbK _ (hφmem x hx t ht))
      · exact (hFd.comp (hφcont x hx) (fun t ht ↦ hcbU (hφmem x hx t ht))).clm_comp
          continuousOn_const
      · have hA' : ‖A‖ ≤ 2 := by
          have h1 : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
            simpa using mem_closedBall_iff_norm.1 hA
          calc ‖A‖ ≤ ‖A - ContinuousLinearMap.id ℝ E‖ + ‖ContinuousLinearMap.id ℝ E‖ :=
                norm_le_norm_sub_add _ _
            _ ≤ 1 + 1 := add_le_add h1 ContinuousLinearMap.norm_id_le
            _ = 2 := by norm_num
        calc ‖(fderiv ℝ F (φ x t)).comp A‖ ≤ ‖fderiv ℝ F (φ x t)‖ * ‖A‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ K₀ * 2 := by gcongr; exact hcbK _ (hφmem x hx t ht)
          _ = ((2 * KN : ℝ≥0) : ℝ) := by rw [NNReal.coe_mul, hKN']; norm_num; ring
      · rw [NNReal.coe_mul, hKN']
        simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_one, NNReal.coe_zero,
          NNReal.coe_ofNat]
        linarith
    obtain ⟨Dx, h0, hD⟩ := hPL'.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨Dx, h0, hD⟩
  choose! D hD0 hD using hvar
  have hDIoo : ∀ x ∈ closedBall x₀ (a₀ / 2), ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt (D x) ((fderiv ℝ F (φ x t)).comp (D x t)) t := fun x hx t ht ↦
    (hD x hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  /- The uniform first-order estimate, by Grönwall. -/
  set G₀ : ℝ := gronwallBound 0 K₀ 1 ε with hG₀def
  have hG₀ : 0 ≤ G₀ := by
    have := gronwallBound_mono (δ := 0) (ε := 1) le_rfl zero_le_one hK₀pos.le hεpos.le
    simpa [gronwallBound_x0] using this
  have hunif : ∀ x ∈ ball x₀ (a₀ / 2), ∀ η > 0, ∀ᶠ x' in 𝓝 x, ∀ s ∈ Ioo (-ε) ε,
      ‖φ x' s - φ x s - D x s (x' - x)‖ ≤ η * ‖x' - x‖ := by
    intro x hx η hη
    have hxc : x ∈ closedBall x₀ (a₀ / 2) := ball_subset_closedBall hx
    have hΛ : (0 : ℝ) ≤ L' := L'.2
    have hden : 0 < ((L' : ℝ) + 1) * (G₀ + 1) := mul_pos (by linarith) (by linarith)
    set η₁ : ℝ := η / (((L' : ℝ) + 1) * (G₀ + 1)) with hη₁def
    have hη₁ : 0 < η₁ := div_pos hη hden
    have hT : IsCompact (φ x '' Icc (-ε) ε) := isCompact_Icc.image_of_continuousOn (hφcont x hxc)
    obtain ⟨β, hβ, hβT⟩ := exists_forall_dist_lt_of_isCompact hT (f := fderiv ℝ F)
      (fun y hy ↦ by
        obtain ⟨t, ht, rfl⟩ := hy
        exact hFd.continuousAt (hU.mem_nhds (hcbU (hφmem x hxc t ht)))) hη₁
    have hβ' : 0 < β / ((L' : ℝ) + 1) := div_pos hβ (by linarith)
    have hnb : ∀ᶠ x' in 𝓝 x, x' ∈ closedBall x₀ (a₀ / 2) ∧ ‖x' - x‖ < β / ((L' : ℝ) + 1) := by
      have h1 : closedBall x₀ (a₀ / 2) ∈ 𝓝 x :=
        mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
      have h2 : ball x (β / ((L' : ℝ) + 1)) ∈ 𝓝 x := ball_mem_nhds x hβ'
      filter_upwards [h1, h2] with x' h1 h2
      exact ⟨h1, by simpa [dist_eq_norm] using h2⟩
    filter_upwards [hnb] with x' ⟨hx'c, hx'd⟩
    set h := x' - x with hh
    have hrem : ∀ s ∈ Icc (-ε) ε, ‖F (φ x' s) - F (φ x s) -
        fderiv ℝ F (φ x s) (φ x' s - φ x s)‖ ≤ η₁ * ((L' : ℝ) * ‖h‖) := by
      intro s hs
      have hyy' : ‖φ x' s - φ x s‖ ≤ (L' : ℝ) * ‖h‖ := by
        have := (hLip s hs).dist_le_mul x' hx'c x hxc
        simpa [dist_eq_norm, hh] using this
      have hyβ : ‖φ x' s - φ x s‖ < β := by
        calc ‖φ x' s - φ x s‖ ≤ (L' : ℝ) * ‖h‖ := hyy'
          _ ≤ ((L' : ℝ) + 1) * ‖h‖ := by gcongr; linarith
          _ < ((L' : ℝ) + 1) * (β / ((L' : ℝ) + 1)) := by
            gcongr
          _ = β := by field_simp
      have hyS : φ x s ∈ closedBall x₀ a₀ ∩ ball (φ x s) β :=
        ⟨hφmem x hxc s hs, mem_ball_self hβ⟩
      have hy'S : φ x' s ∈ closedBall x₀ a₀ ∩ ball (φ x s) β :=
        ⟨hφmem x' hx'c s hs, by rw [mem_ball, dist_eq_norm]; exact hyβ⟩
      have hg := ((convex_closedBall x₀ a₀).inter (convex_ball (φ x s) β)).norm_image_sub_le_of_norm_fderiv_le
        (f := fun z ↦ F z - fderiv ℝ F (φ x s) z) (C := η₁)
        (s := closedBall x₀ a₀ ∩ ball (φ x s) β)
        (fun z hz ↦ (hdiff z (hcbU hz.1)).sub (fderiv ℝ F (φ x s)).differentiableAt)
        (fun z hz ↦ by
          rw [fderiv_fun_sub (hdiff z (hcbU hz.1)) (fderiv ℝ F (φ x s)).differentiableAt,
            ContinuousLinearMap.fderiv]
          have := hβT (φ x s) ⟨s, hs, rfl⟩ z (mem_ball'.1 hz.2)
          rw [dist_eq_norm] at this
          rw [norm_sub_rev]
          exact this.le)
        hyS hy'S
      calc _ = ‖(F (φ x' s) - fderiv ℝ F (φ x s) (φ x' s)) -
            (F (φ x s) - fderiv ℝ F (φ x s) (φ x s))‖ := by
            rw [map_sub]; congr 1; abel
        _ ≤ η₁ * ‖φ x' s - φ x s‖ := hg
        _ ≤ η₁ * ((L' : ℝ) * ‖h‖) := by gcongr
    have he : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun s ↦ φ x' s - φ x s - D x s h)
        (F (φ x' s) - F (φ x s) - ((fderiv ℝ F (φ x s)).comp (D x s)) h) s := by
      intro s hs
      have h3 := (hDIoo x hxc s hs).clm_apply (hasDerivAt_const s h)
      simp only [map_zero, add_zero] at h3
      exact ((hφIoo x' hx'c s hs).sub (hφIoo x hxc s hs)).sub h3
    have hb : ∀ s ∈ Ioo (-ε) ε,
        ‖F (φ x' s) - F (φ x s) - ((fderiv ℝ F (φ x s)).comp (D x s)) h‖ ≤
          K₀ * ‖φ x' s - φ x s - D x s h‖ + η₁ * ((L' : ℝ) * ‖h‖) := by
      intro s hs
      have hs' := Ioo_subset_Icc_self hs
      have hsplit : F (φ x' s) - F (φ x s) - ((fderiv ℝ F (φ x s)).comp (D x s)) h =
          fderiv ℝ F (φ x s) (φ x' s - φ x s - D x s h) +
          (F (φ x' s) - F (φ x s) - fderiv ℝ F (φ x s) (φ x' s - φ x s)) := by
        simp only [ContinuousLinearMap.comp_apply, map_sub]
        abel
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hrem s hs'))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (by gcongr; exact hcbK _ (hφmem x hxc s hs'))
    have h0 : φ x' 0 - φ x 0 - D x 0 h = 0 := by
      rw [(hφ' x' hx'c).1, (hφ' x hxc).1, hD0 x hxc, hh]
      simp
    intro s hs
    have hgr := norm_le_gronwallBound_abs_of_hasDerivAt he h0 hb s hs
    rw [gronwallBound_zero_eq_mul] at hgr
    have hGs : gronwallBound 0 K₀ 1 |s| ≤ G₀ :=
      gronwallBound_mono le_rfl zero_le_one hK₀pos.le
        (abs_le.2 ⟨by linarith [hs.1], hs.2.le⟩ : |s| ≤ ε)
    have hηeq : η₁ * (((L' : ℝ) + 1) * (G₀ + 1)) = η := div_mul_cancel₀ _ hden.ne'
    have hle : (L' : ℝ) * G₀ ≤ ((L' : ℝ) + 1) * (G₀ + 1) := by nlinarith
    calc ‖φ x' s - φ x s - D x s h‖ ≤ η₁ * ((L' : ℝ) * ‖h‖) * gronwallBound 0 K₀ 1 |s| := hgr
      _ ≤ η₁ * ((L' : ℝ) * ‖h‖) * G₀ := by gcongr
      _ = (η₁ * ((L' : ℝ) * G₀)) * ‖h‖ := by ring
      _ ≤ (η₁ * (((L' : ℝ) + 1) * (G₀ + 1))) * ‖h‖ := by gcongr
      _ = η * ‖h‖ := by rw [hηeq]
  /- Assembly. -/
  refine ⟨ε, hεpos, a₀ / 2, by positivity, φ, D, fun x hx ↦ ?_⟩
  have hxc := ball_subset_closedBall hx
  refine ⟨(hφ' x hxc).1, hD0 x hxc, fun t ht ↦ ⟨hcbU (hφmem x hxc t (Ioo_subset_Icc_self ht)),
    hφIoo x hxc t ht, hDIoo x hxc t ht, ?_⟩⟩
  exact hasFDerivAt_uncurry_of_uniform (isOpen_Ioo.mem_nhds ht) (hunif x hx)
    (hDIoo x hxc t ht).continuousAt (hφIoo x hxc t ht)

end IntermediateCurvature
