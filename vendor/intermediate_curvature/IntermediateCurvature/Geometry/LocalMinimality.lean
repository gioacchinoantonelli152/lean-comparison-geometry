module

public import IntermediateCurvature.Geometry.Gauss
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local minimality of radial geodesics (G7)

Let `M` be a Hausdorff Riemannian manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional), `p : M`
and `e` a normal ball of radius `r` at `p` (`IsNormalBall E p r e`: `e = exp_p` on the Riemannian
ball `B_r(0) ⊆ T_pM`, a diffeomorphism onto an open neighbourhood of `p`). Lengths are Mathlib's
`pathELength` and distances Mathlib's `riemannianEDist` (infimum of lengths of `C¹` paths).

Main results:
* `pathELength_expMap_smul`: the radial geodesic `t ↦ exp_p(t v)`, `t ∈ [0, 1]`, has length `‖v‖`
  (conservation of energy, `Gauss`); hence `riemannianEDist_expMap_le`:
  `d(p, exp_p v) ≤ ‖v‖` whenever `exp_p v` is defined;
* `IsNormalBall.ofReal_le_pathELength` (**length comparison**): a `C¹` curve on `[a, b]` starting
  at `p` and ending outside `exp_p(B_ρ(0))`, `ρ < r`, has length `≥ ρ`;
* `IsNormalBall.norm_le_pathELength` (**local minimality**): every `C¹` curve from `p` to
  `exp_p u`, `‖u‖ < r`, has length `≥ ‖u‖`, which is the length of the radial geodesic;
* `IsNormalBall.riemannianEDist_expMap`: `d(p, exp_p u) = ‖u‖` for `‖u‖ < r`;
* `IsNormalBall.riemannianEDist_lt_iff`, `IsNormalBall.setOf_riemannianEDist_lt`: for
  `0 < s ≤ r`, the metric ball `{x | d(p, x) < s}` is `exp_p(B_s(0))`.

Proof of the length comparison: lift the curve up to its first exit time `τ` from `exp_p(B_ρ)` to
`u(t) = e⁻¹(γ t)`, and compare with `φ_ε = √(‖u‖² + ε²)`: by the Gauss lemma
`g_p(u, u') = g(D exp_p(u)[u], γ')`, so `|φ_ε'| ≤ ‖γ'‖`; integrate (`ofReal_sub_le_lintegral`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace IntermediateCurvature

/-! ### A fundamental-theorem-of-calculus inequality with `lintegral` -/

/-- If `f` is continuous on `[a, b]` with derivative `f'` on `(a, b)` and `ofReal (f' t) ≤ g t`
there, then `ofReal (f b - f a) ≤ ∫⁻_{[a,b]} g` (no measurability of `g` is needed). -/
theorem ofReal_sub_le_lintegral {f f' : ℝ → ℝ} {g : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Ioo a b, ENNReal.ofReal (f' t) ≤ g t) :
    ENNReal.ofReal (f b - f a) ≤ ∫⁻ t in Icc a b, g t := by
  set F : ℝ → ℝ := fun t ↦ max (deriv f t) 0 with hF
  have hFm : Measurable F := (measurable_deriv f).max measurable_const
  have hderiv : ∀ t ∈ Ioo a b, deriv f t = f' t := fun t ht ↦ (hd t ht).deriv
  have hmax : ∀ x : ℝ, ENNReal.ofReal (max x 0) = ENNReal.ofReal x := fun x ↦ by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  have h1 : ∫⁻ t in Icc a b, ENNReal.ofReal (F t) ≤ ∫⁻ t in Icc a b, g t := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    rw [hF, hmax, hderiv t ht]
    exact hg t ht
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] F := ae_of_all _ fun t ↦ le_max_right _ _
  rcases eq_or_ne (∫⁻ t in Icc a b, ENNReal.ofReal (F t)) ⊤ with htop | htop
  · rw [htop, top_le_iff] at h1
    rw [h1]
    exact le_top
  have hint : IntegrableOn F (Icc a b) :=
    ⟨hFm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr htop.lt_top⟩
  have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hc
    (fun t ht ↦ (hd t ht).hasDerivWithinAt) hint
    (fun t ht ↦ by rw [← hderiv t ht]; exact le_max_left _ _)
  calc ENNReal.ofReal (f b - f a) ≤ ENNReal.ofReal (∫ y in a..b, F y) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal (F t) := by
        rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
          ofReal_integral_eq_lintegral_ofReal hint hnn]
    _ ≤ _ := h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Transport of the Riemannian norm along an equality of base points. -/
lemma norm_tangentSpace_eq_of_eq {x y : M} (h : x = y) (X : TangentSpace 𝓘(ℝ, E) x) :
    ‖X‖ = ‖tangentSpaceCast (I := 𝓘(ℝ, E)) x y X‖ := by
  subst h; rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The Riemannian norm from the inner product (instance-explicit form). -/
lemma norm_tangentSpace_eq_sqrt (x : M) (X : TangentSpace 𝓘(ℝ, E) x) :
    ‖X‖ = Real.sqrt (inner ℝ X X) := by
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg X)]

variable [T2Space M]

/-! ### Length of radial geodesics -/

/-- `‖D exp_p(t v)[v]‖ = ‖v‖` along the radial geodesic (conservation of energy). -/
theorem norm_dExp_smul_self {p : M} {v : E} {t : ℝ} (ht : t ∈ geodesicDomain p v) :
    @norm (TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (t • v : E))) _ (dExp p (t • v) v) =
      @norm (TangentSpace 𝓘(ℝ, E) p) _ v := by
  exact (norm_tangentSpace_eq_sqrt (expMap (E := E) p (t • v : E)) (dExp p (t • v) v)).trans
    ((congrArg Real.sqrt (inner_dExp_smul_self ht)).trans (norm_tangentSpace_eq_sqrt p v).symm)

/-- The radial geodesic `t ↦ exp_p(t v)`, `t ∈ [0, 1]`, has length `‖v‖`. -/
theorem pathELength_expMap_smul {p : M} {v : E} (hv : (1 : ℝ) ∈ geodesicDomain p v) :
    pathELength 𝓘(ℝ, E) (fun t : ℝ ↦ expMap (E := E) p (t • v : E)) 0 1 =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v) := by
  have hsub : Icc (0 : ℝ) 1 ⊆ geodesicDomain p v :=
    (ordConnected_geodesicDomain p v).out (zero_mem_geodesicDomain p v) hv
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have hc : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ expMap (E := E) p (t • v : E)) t 1‖ₑ =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v) := by
    intro t ht
    have h := (hasMFDerivAt_expMap_smul (hsub ht)).mfderiv
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ expMap (E := E) p (t • v : E)) t 1 =
        dExp p (t • v) v := by
      rw [h]
      exact one_smul ℝ (dExp p (t • v) v)
    rw [h2]
    exact (ofReal_norm _).symm.trans (congrArg ENNReal.ofReal (norm_dExp_smul_self (hsub ht)))
  rw [setLIntegral_congr_fun measurableSet_Icc hc, setLIntegral_const, Real.volume_Icc]
  simp

/-- `d(p, exp_p v) ≤ ‖v‖` whenever `exp_p v` is defined. -/
theorem riemannianEDist_expMap_le {p : M} {v : E}
    (hv : (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M) :
    riemannianEDist 𝓘(ℝ, E) p (expMap (E := E) p v) ≤
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v) := by
  have h1 : (1 : ℝ) ∈ geodesicDomain p v := hv
  have hsub : Icc (0 : ℝ) 1 ⊆ geodesicDomain p v :=
    (ordConnected_geodesicDomain p v).out (zero_mem_geodesicDomain p v) h1
  rw [← pathELength_expMap_smul h1]
  refine riemannianEDist_le_pathELength
    (((contMDiffOn_expMap_smul_curve p v).mono hsub).of_le (by simp)) ?_ ?_ zero_le_one
  · exact (congrArg (expMap (E := E) p) (zero_smul ℝ v)).trans (expMap_zero p)
  · exact congrArg (expMap (E := E) p) (one_smul ℝ v)

/-! ### Length comparison in a normal ball -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
lemma mem_tangentBall_iff_norm {p : M} {s : ℝ} {v : TangentSpace 𝓘(ℝ, E) p} :
    v ∈ tangentBall E p s ↔ ‖v‖ < s :=
  mem_ball_zero_iff

namespace IsNormalBall

variable {p : M} {r : ℝ} {e : OpenPartialHomeomorph E M}

/-- **Length comparison** in a normal ball: a `C¹` curve on `[a, b]` starting at `p` whose endpoint
lies outside `exp_p(B_ρ(0))`, `ρ < r`, has length at least `ρ`. -/
theorem ofReal_le_pathELength (h : IsNormalBall E p r e) {ρ : ℝ} (hρr : ρ < r) {γ : ℝ → M}
    {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) (ha : γ a = p)
    (hb : γ b ∉ e '' tangentBall E p ρ) :
    ENNReal.ofReal ρ ≤ pathELength 𝓘(ℝ, E) γ a b := by
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · rw [ENNReal.ofReal_of_nonpos hρ0]
    exact zero_le
  have hr : 0 < r := hρ0.trans hρr
  set B : Set E := tangentBall E p ρ with hBdef
  set K : Set E := @Metric.closedBall (TangentSpace 𝓘(ℝ, E) p) _ 0 ρ with hKdef
  have hBK : B ⊆ K := @Metric.ball_subset_closedBall (TangentSpace 𝓘(ℝ, E) p) _ 0 ρ
  have hKB : K ⊆ e.source := by
    rw [h.source_eq]
    exact @Metric.closedBall_subset_ball (TangentSpace 𝓘(ℝ, E) p) _ 0 ρ r hρr
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) p) := inferInstanceAs (FiniteDimensional ℝ E)
  have hKc : IsCompact K := by
    have := isCompact_closedBall (α := TangentSpace 𝓘(ℝ, E) p) (0 : TangentSpace 𝓘(ℝ, E) p) ρ
    exact this
  have hKcl : IsClosed (e '' K) := (hKc.image_of_continuousOn (e.continuousOn.mono hKB)).isClosed
  have hBo : IsOpen (e '' B) :=
    e.isOpen_image_of_subset_source (isOpen_tangentBall p ρ) (hBK.trans hKB)
  have hγc : ContinuousOn γ (Icc a b) := hγ.continuousOn
  -- the first exit time `τ` from `exp_p(B_ρ)`
  set S : Set ℝ := Icc a b ∩ γ ⁻¹' (e '' B)ᶜ with hS
  have hSc : IsClosed S := hγc.preimage_isClosed_of_isClosed isClosed_Icc hBo.isClosed_compl
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, hb⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht ↦ ht.1.1⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem ⟨b, hbS⟩ hSbdd
  have hτb : τ ≤ b := csInf_le hSbdd hbS
  have hpB : p ∈ e '' B := ⟨0, zero_mem_tangentBall p hρ0, h.apply_zero hr⟩
  have hbefore : ∀ t ∈ Ico a τ, γ t ∈ e '' B := by
    intro t ht
    by_contra hn
    exact absurd (csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hτb⟩, hn⟩) (not_le.mpr ht.2)
  have haτ : a < τ := by
    rcases hτS.1.1.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have h2 : γ τ ∉ e '' B := hτS.2
      rw [← h', ha] at h2
      exact h2 hpB
  have hIcc : ∀ t ∈ Icc a τ, γ t ∈ e '' K := by
    have hcl : IsClosed (Icc a τ ∩ γ ⁻¹' (e '' K)) :=
      (hγc.mono (Icc_subset_Icc le_rfl hτb)).preimage_isClosed_of_isClosed isClosed_Icc hKcl
    have hsub : Ico a τ ⊆ Icc a τ ∩ γ ⁻¹' (e '' K) := fun t ht ↦
      ⟨Ico_subset_Icc_self ht, image_mono hBK (hbefore t ht)⟩
    have h3 := closure_minimal hsub hcl
    rw [closure_Ico haτ.ne] at h3
    exact fun t ht ↦ (h3 ht).2
  -- the lift `u = e⁻¹ ∘ γ` on `[a, τ]`
  set u : ℝ → E := fun t ↦ e.symm (γ t) with hu
  have hlift : ∀ t ∈ Icc a τ, u t ∈ K ∧ e (u t) = γ t ∧ γ t ∈ e.target := by
    intro t ht
    obtain ⟨k, hk, hkt⟩ := hIcc t ht
    have hks : k ∈ e.source := hKB hk
    have hsymm : u t = k := by
      show e.symm (γ t) = k
      rw [← hkt, e.left_inv hks]
    refine ⟨hsymm ▸ hk, by rw [hsymm, hkt], ?_⟩
    rw [← hkt]
    exact e.map_source hks
  have hua : u a = 0 := by
    show e.symm (γ a) = 0
    rw [ha]
    exact h.symm_apply_self hr
  have huτ : @norm (TangentSpace 𝓘(ℝ, E) p) _ (u τ) = ρ := by
    have hK := (hlift τ ⟨haτ.le, le_rfl⟩).1
    have hle : @norm (TangentSpace 𝓘(ℝ, E) p) _ (u τ) ≤ ρ :=
      (mem_closedBall_zero_iff (E := TangentSpace 𝓘(ℝ, E) p)).mp hK
    refine le_antisymm hle (not_lt.mp fun hlt ↦ hτS.2 ?_)
    exact ⟨u τ, (mem_ball_zero_iff (E := TangentSpace 𝓘(ℝ, E) p)).mpr hlt,
      (hlift τ ⟨haτ.le, le_rfl⟩).2.1⟩
  have hucont : ContinuousOn u (Icc a τ) :=
    e.continuousOn_symm.comp (hγc.mono (Icc_subset_Icc le_rfl hτb)) fun t ht ↦ (hlift t ht).2.2
  -- differentiability of the lift and `γ' = D exp_p(u)[u']`
  have hderiv : ∀ t ∈ Ioo a τ, HasDerivAt u (deriv u t) t ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 = dExp p (u t) (deriv u t) := by
    intro t ht
    obtain ⟨huK, -, htgt⟩ := hlift t (Ioo_subset_Icc_self ht)
    have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 (ht.2.trans_le hτb)
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t :=
      (hγ.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (γ t) :=
      (h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds htgt)).mdifferentiableAt (by simp)
    have hud : DifferentiableAt ℝ u t :=
      mdifferentiableAt_iff_differentiableAt.mp (hsymm.comp t hγt)
    have hu' : HasDerivAt u (deriv u t) t := hud.hasDerivAt
    refine ⟨hu', ?_⟩
    have husrc : u t ∈ e.source := hKB huK
    have he : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (u t) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (u t)) :=
      ((h.contMDiffOn.contMDiffAt (e.open_source.mem_nhds husrc)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have hum : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u t ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv u t)) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr hu'.hasFDerivAt
    have hev : γ =ᶠ[𝓝 t] (e ∘ u) := by
      filter_upwards [hγt.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htgt)] with s hs
      exact (e.right_inv hs).symm
    have h1 := (he.comp t hum).congr_of_eventuallyEq hev
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (u t) (deriv u t) := by
      rw [h1.mfderiv]
      exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (u t)) (one_smul ℝ (deriv u t))
    have heqe : (e : E → M) =ᶠ[𝓝 (u t)] fun v : E ↦ expMap (E := E) p v := by
      filter_upwards [e.open_source.mem_nhds husrc] with v hv
      exact h.eq_expMap v hv
    rw [h2, heqe.mfderiv_eq]
    rfl
  -- the chart metric at the centre is `g_p`
  set g₀ := chartMetric p (extChartAt 𝓘(ℝ, E) p p) with hg₀
  have hg₀i : ∀ X Y : E, g₀ X Y = @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ X Y := fun X Y ↦
    (inner_eq_chartMetric_self p X Y).symm
  have hg₀symm : ∀ X Y : E, g₀ X Y = g₀ Y X := fun X Y ↦ chartMetric_symm p _ X Y
  have hg₀sq : ∀ X : E, g₀ X X = @norm (TangentSpace 𝓘(ℝ, E) p) _ X ^ 2 := fun X ↦
    (hg₀i X X).trans (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) p) _ _ X)
  have hnormsq : ∀ X : E, @norm (TangentSpace 𝓘(ℝ, E) p) _ X = Real.sqrt (g₀ X X) := fun X ↦ by
    rw [hg₀sq, Real.sqrt_sq (@norm_nonneg (TangentSpace 𝓘(ℝ, E) p) _ X)]
  -- the regularized radial function `φ_ε = √(‖u‖² + ε²)`
  have key : ∀ ε > (0 : ℝ), ENNReal.ofReal (ρ - ε) ≤ pathELength 𝓘(ℝ, E) γ a b := by
    intro ε hε
    set φ : ℝ → ℝ := fun t ↦ Real.sqrt (g₀ (u t) (u t) + ε ^ 2) with hφ
    have hqpos : ∀ t, 0 < g₀ (u t) (u t) + ε ^ 2 := fun t ↦ by
      rw [hg₀sq]
      positivity
    have hφc : ContinuousOn φ (Icc a τ) :=
      ((g₀.continuous₂.comp_continuousOn (hucont.prodMk hucont)).add continuousOn_const).sqrt
    have hφd : ∀ t ∈ Ioo a τ, HasDerivAt φ (g₀ (u t) (deriv u t) / φ t) t := by
      intro t ht
      have hu' := (hderiv t ht).1
      have hq : HasDerivAt (fun t ↦ g₀ (u t) (u t) + ε ^ 2) (2 * g₀ (u t) (deriv u t)) t := by
        have h2 := (((hasDerivAt_const t g₀).clm_apply hu').clm_apply hu').add_const (ε ^ 2)
        convert h2 using 1
        simp only [zero_apply, zero_add]
        rw [hg₀symm (deriv u t) (u t)]
        ring
      have hsq := hq.sqrt (hqpos t).ne'
      convert hsq using 1
      simp only [hφ]
      field_simp
    have hφb : ∀ t ∈ Ioo a τ, ENNReal.ofReal (g₀ (u t) (deriv u t) / φ t) ≤
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ₑ := by
      intro t ht
      obtain ⟨-, hγ'⟩ := hderiv t ht
      obtain ⟨huK, heu, -⟩ := hlift t (Ioo_subset_Icc_self ht)
      have husrc : u t ∈ e.source := hKB huK
      have hdom : (⟨p, u t⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M :=
        h.mem_expDomain _ husrc
      have hγe : γ t = expMap (E := E) p (u t) := heu.symm.trans (h.eq_expMap _ husrc)
      have hG := inner_dExp_gauss hdom (deriv u t)
      have hCS := real_inner_le_norm (F := TangentSpace 𝓘(ℝ, E) (expMap (E := E) p (u t)))
        (dExp p (u t) (u t)) (dExp p (u t) (deriv u t))
      have hN1 := norm_dExp_self hdom
      have hN2 : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ = ‖dExp p (u t) (deriv u t)‖ := by
        rw [hγ']
        exact norm_tangentSpace_eq_of_eq hγe _
      have hinner : g₀ (u t) (deriv u t) ≤
          @norm (TangentSpace 𝓘(ℝ, E) p) _ (u t) * ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ := by
        calc g₀ (u t) (deriv u t) = _ := (hg₀i _ _).trans hG.symm
          _ ≤ _ := hCS
          _ = _ := by rw [hN1, hN2]
      have hle : @norm (TangentSpace 𝓘(ℝ, E) p) _ (u t) ≤ φ t := by
        rw [hnormsq]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hφpos : 0 < φ t := Real.sqrt_pos.mpr (hqpos t)
      have hfin : g₀ (u t) (deriv u t) / φ t ≤ ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ := by
        rw [div_le_iff₀ hφpos]
        calc g₀ (u t) (deriv u t) ≤ _ := hinner
          _ ≤ φ t * ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = _ := mul_comm _ _
      exact (ENNReal.ofReal_le_ofReal hfin).trans_eq (ofReal_norm _)
    have hFTC := ofReal_sub_le_lintegral haτ.le hφc hφd hφb
    have hφa : φ a = ε := by
      simp only [hφ, hua, map_zero, zero_add]
      exact Real.sqrt_sq hε.le
    have hφτ : ρ ≤ φ τ := by
      have h1 : ρ = Real.sqrt (g₀ (u τ) (u τ)) := huτ.symm.trans (hnormsq _)
      rw [h1]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hmono : ∫⁻ t in Icc a τ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ₑ ≤
        pathELength 𝓘(ℝ, E) γ a b := by
      rw [pathELength_eq_lintegral_mfderiv_Icc]
      exact lintegral_mono_set (Icc_subset_Icc le_rfl hτb)
    calc ENNReal.ofReal (ρ - ε) ≤ ENNReal.ofReal (φ τ - φ a) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := hFTC
      _ ≤ _ := hmono
  -- conclusion: let `ε → 0`
  rcases eq_or_ne (pathELength 𝓘(ℝ, E) γ a b) ⊤ with htop | htop
  · rw [htop]
    exact le_top
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ ?_)
  set Lr := (pathELength 𝓘(ℝ, E) γ a b).toReal with hLr
  have h1 := key ((ρ - Lr) / 2) (by linarith)
  have h2 : ENNReal.ofReal (ρ - (ρ - Lr) / 2) ≤ ENNReal.ofReal Lr :=
    h1.trans_eq (ENNReal.ofReal_toReal htop).symm
  rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h2
  linarith

/-- **Local minimality of radial geodesics**: every `C¹` curve from `p` to `exp_p u`, `‖u‖ < r`,
has length at least `‖u‖` (the length of the radial geodesic `t ↦ exp_p(t u)`,
`pathELength_expMap_smul`). -/
theorem norm_le_pathELength (h : IsNormalBall E p r e) {u₀ : E} (hu₀ : u₀ ∈ tangentBall E p r)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b))
    (ha : γ a = p) (hb : γ b = expMap (E := E) p u₀) :
    ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ u₀) ≤ pathELength 𝓘(ℝ, E) γ a b := by
  have hρ : @norm (TangentSpace 𝓘(ℝ, E) p) _ u₀ < r := mem_tangentBall_iff_norm.mp hu₀
  refine h.ofReal_le_pathELength hρ hab hγ ha ?_
  rintro ⟨u', hu', he⟩
  have hu₀src : u₀ ∈ e.source := h.source_eq ▸ hu₀
  have hu'src : u' ∈ e.source := h.source_eq ▸ tangentBall_mono p hρ.le hu'
  have heq : u' = u₀ := e.injOn hu'src hu₀src (he.trans (hb.trans (h.eq_expMap u₀ hu₀src).symm))
  have hlt := mem_tangentBall_iff_norm.mp hu'
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- **Riemannian distance in a normal ball**: `d(p, exp_p u) = ‖u‖` for `‖u‖ < r`. -/
theorem riemannianEDist_expMap (h : IsNormalBall E p r e) {u : E} (hu : u ∈ tangentBall E p r) :
    riemannianEDist 𝓘(ℝ, E) p (expMap (E := E) p u) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ u) := by
  refine le_antisymm (riemannianEDist_expMap_le (h.mem_expDomain u (h.source_eq ▸ hu))) ?_
  refine not_lt.mp fun hlt ↦ ?_
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hlt
  exact absurd (h.norm_le_pathELength hu zero_le_one hγ h0 h1) (not_le.mpr hlen)

/-- **Metric balls are normal balls**: for `0 < s ≤ r`, `d(p, x) < s` iff `x = exp_p v` with
`‖v‖ < s`. -/
theorem riemannianEDist_lt_iff (h : IsNormalBall E p r e) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    {x : M} : riemannianEDist 𝓘(ℝ, E) p x < ENNReal.ofReal s ↔
      x ∈ (fun v : E ↦ expMap (E := E) p v) '' tangentBall E p s := by
  constructor
  · intro hx
    by_contra hn
    obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hx
    have hLt : pathELength 𝓘(ℝ, E) γ 0 1 ≠ ⊤ := ne_top_of_lt hlen
    have hLs : (pathELength 𝓘(ℝ, E) γ 0 1).toReal < s := by
      have := (ENNReal.toReal_lt_toReal hLt ENNReal.ofReal_ne_top).mpr hlen
      rwa [ENNReal.toReal_ofReal hs.le] at this
    set ρ := ((pathELength 𝓘(ℝ, E) γ 0 1).toReal + s) / 2 with hρ
    have hρs : ρ < s := by linarith
    have hb : γ 1 ∉ e '' tangentBall E p ρ := by
      rw [h1]
      rintro ⟨v, hv, hve⟩
      have hvs : v ∈ tangentBall E p s := tangentBall_mono p hρs.le hv
      refine hn ⟨v, hvs, ?_⟩
      rw [← hve]
      exact (h.eq_expMap v (h.source_eq ▸ tangentBall_mono p hsr hvs)).symm
    have h2 := h.ofReal_le_pathELength (hρs.trans_le hsr) zero_le_one hγ h0 hb
    rw [← ENNReal.ofReal_toReal hLt, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h2
    linarith
  · rintro ⟨v, hv, rfl⟩
    rw [h.riemannianEDist_expMap (tangentBall_mono p hsr hv)]
    exact (ENNReal.ofReal_lt_ofReal_iff hs).mpr (mem_tangentBall_iff_norm.mp hv)

/-- Set form of `riemannianEDist_lt_iff`: for `0 < s ≤ r`, the open metric ball of radius `s` about
`p` is the image under `exp_p` of the Riemannian ball of radius `s` in `T_pM`. -/
theorem setOf_riemannianEDist_lt (h : IsNormalBall E p r e) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    {x : M | riemannianEDist 𝓘(ℝ, E) p x < ENNReal.ofReal s} =
      (fun v : E ↦ expMap (E := E) p v) '' tangentBall E p s :=
  Set.ext fun _ ↦ h.riemannianEDist_lt_iff hs hsr

end IsNormalBall

end IntermediateCurvature
