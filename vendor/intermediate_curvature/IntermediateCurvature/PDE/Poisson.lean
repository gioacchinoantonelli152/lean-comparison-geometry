module

public import IntermediateCurvature.PDE.Regularity
public import IntermediateCurvature.PDE.Dirichlet4
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Interior regularity for `div (A ∇u) = f` with smooth `f` (Euclidean part)

* `memWLoc_of_contDiffOn`: smooth functions on `Ω` are in every `H^k_loc(Ω)`.
* `primAlong g e`: a smooth primitive of `g` along the unit vector `e`,
  `primAlong g e y = ∫₀^{⟪y,e⟫} g (y - ⟪y,e⟫ e + t e) dt`, with `∂_e (primAlong g e) = g`
  (`fderiv_primAlong_apply`).
* `exists_contDiffOn_ae_eq_of_local`: smooth local representatives glue to a smooth
  representative.
* **`exists_contDiffOn_ae_eq_of_poisson`**: if `u ∈ H¹_loc(Ω)` (weak gradient `G`) solves
  `∫ ⟪A ∇u, ∇φ⟫ = -∫ f φ` for all test functions with `A` smooth, locally uniformly elliptic and
  `f` smooth on `Ω`, then `u` has a `C^∞` representative on `Ω`. Locally `f = div (P e)` with
  `P = primAlong (χ f) e`, so the equation is `div (A ∇u) = div F` with smooth `F`, and the
  bootstrap `IsWeakSolutionDivOn.memWLoc_inner` applies.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Smooth functions on `Ω` belong to every `H^k_loc(Ω)`. -/
theorem memWLoc_of_contDiffOn {Ω : Set V} (hΩ : IsOpen Ω) :
    ∀ (k : ℕ) {f : V → ℝ}, ContDiffOn ℝ ∞ f Ω → MemWLoc Ω 2 k f
  | 0, _, hf => fun _ hKΩ hK ↦ memLp_two_of_continuousOn hK (hf.continuousOn.mono hKΩ)
  | k + 1, _, hf => ⟨fun _ hKΩ hK ↦ memLp_two_of_continuousOn hK (hf.continuousOn.mono hKΩ),
      fun v ↦ ⟨_, hasWeakLineDerivOn_of_contDiffOn hΩ (hf.of_le (by simp)) v,
        memWLoc_of_contDiffOn hΩ k (contDiffOn_fderiv_apply hΩ hf v)⟩⟩

/-! ### A primitive along a direction -/

/-- `primAlong g e y = ∫₀¹ ⟪y,e⟫ g (y - (1 - s) ⟪y,e⟫ e) ds`. -/
def primAlong (g : V → ℝ) (e : V) (y : V) : ℝ :=
  ∫ s in (0 : ℝ)..1, ⟪y, e⟫ * g (y - ((1 - s) * ⟪y, e⟫) • e)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_primAlong {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (e : V) :
    ContDiff ℝ ∞ (primAlong g e) := by
  have hf : ContDiff ℝ ∞ (fun p : V × ℝ ↦ ⟪p.1, e⟫ * g (p.1 - ((1 - p.2) * ⟪p.1, e⟫) • e)) := by
    have h1 : ContDiff ℝ ∞ (fun p : V × ℝ ↦ ⟪p.1, e⟫) := contDiff_fst.inner ℝ contDiff_const
    exact h1.mul (hg.comp (contDiff_fst.sub
      (((contDiff_const.sub contDiff_snd).mul h1).smul contDiff_const)))
  exact ContDiff.parametric_intervalIntegral hf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The primitive as an integral over `[0, ⟪y,e⟫]`. -/
theorem primAlong_eq (g : V → ℝ) (e y : V) :
    primAlong g e y = ∫ t in (0 : ℝ)..⟪y, e⟫, g (y - ⟪y, e⟫ • e + t • e) := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun t ↦ g (y - ⟪y, e⟫ • e + t • e)) ⟪y, e⟫
  simp only [mul_zero, mul_one] at h
  rw [← h, primAlong, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  congr 2
  rw [sub_mul, one_mul, sub_smul, mul_comm]
  abel

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fderiv_primAlong_apply {g : V → ℝ} (hg : ContDiff ℝ ∞ g) {e : V} (he : ‖e‖ = 1)
    (y : V) : fderiv ℝ (primAlong g e) y e = g y := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  set a := ⟪y, e⟫ with ha
  set z := y - a • e with hz
  have hline : ∀ h : ℝ, primAlong g e (y + h • e) = ∫ t in (0 : ℝ)..(a + h), g (z + t • e) := by
    intro h
    have e1 : ⟪y + h • e, e⟫ = a + h := by rw [inner_add_left, inner_smul_left, hee]; simp [ha]
    rw [primAlong_eq, e1]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hz]
    congr 1
    rw [add_smul]
    abel
  have hgc : Continuous fun t : ℝ ↦ g (z + t • e) :=
    hg.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hD1 : HasDerivAt (fun h : ℝ ↦ ∫ t in (0 : ℝ)..(a + h), g (z + t • e)) (g (z + a • e)) 0 := by
    have hl : HasDerivAt (fun h : ℝ ↦ a + h) 1 0 := (hasDerivAt_id 0).const_add a
    have := ((hgc.integral_hasStrictDerivAt 0 (a + 0)).hasDerivAt.comp (0 : ℝ) hl)
    rw [add_zero, mul_one] at this
    exact this
  have hD2 : HasDerivAt (fun h : ℝ ↦ primAlong g e (y + h • e)) (fderiv ℝ (primAlong g e) y e) 0 := by
    have hP := ((contDiff_primAlong hg e).differentiable (by simp) (y + (0 : ℝ) • e)).hasFDerivAt
    have hl : HasDerivAt (fun h : ℝ ↦ y + h • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have := hP.comp_hasDerivAt (0 : ℝ) hl
    rw [zero_smul, add_zero] at this
    exact this
  simp_rw [hline] at hD2
  rw [hD2.unique hD1, hz, sub_add_cancel]

/-! ### Gluing local representatives -/

/-- Smooth local representatives glue to a smooth representative on `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_local {Ω : Set V} {u : V → ℝ}
    (h : ∀ y ∈ Ω, ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ Ω ∧
      ∃ ũ : V → ℝ, ContDiffOn ℝ ∞ ũ W ∧ ∀ᵐ x, x ∈ W → ũ x = u x) :
    ∃ ũ : V → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ ∀ᵐ x, x ∈ Ω → ũ x = u x := by
  choose! W hWo hyW hWΩ ũ hũ hae using h
  have heq : ∀ y ∈ Ω, EqOn (fun x ↦ ũ x x) (ũ y) (W y) := by
    intro y hy x hx
    have hxΩ : x ∈ Ω := hWΩ y hy hx
    have hO : IsOpen (W x ∩ W y) := (hWo x hxΩ).inter (hWo y hy)
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hO
      ((hũ x hxΩ).continuousOn.mono inter_subset_left)
      ((hũ y hy).continuousOn.mono inter_subset_right) ⟨hyW x hxΩ, hx⟩
    refine (ae_restrict_iff' hO.measurableSet).2 ?_
    filter_upwards [hae x hxΩ, hae y hy] with w h1 h2 hw
    rw [h1 hw.1, h2 hw.2]
  refine ⟨fun x ↦ ũ x x, fun y hy ↦ ?_, ?_⟩
  · have hc : ContDiffAt ℝ ∞ (ũ y) y :=
      (hũ y hy).contDiffAt ((hWo y hy).mem_nhds (hyW y hy))
    refine (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(hWo y hy).mem_nhds (hyW y hy)] with x hx
    exact heq y hy hx
  · refine ae_of_forall_nhds fun y hy ↦ ⟨W y, (hWo y hy).mem_nhds (hyW y hy), ?_⟩
    filter_upwards [hae y hy] with x hx hxW _
    have h1 := heq y hy hxW
    simp only at h1
    rw [h1]
    exact hx hxW

/-! ### Regularity for the Poisson equation -/

/-- Local step: on a small ball around `y₀`, `u` has a smooth representative. -/
theorem exists_local_rep_of_poisson {Ω : Set V} (hΩ : IsOpen Ω) {A : V → V →L[ℝ] V}
    (hA : ContDiffOn ℝ ∞ A Ω)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {f : V → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) {u : V → ℝ} {G : V → V} (hG : HasWeakGradOn Ω u G)
    (hu : MemLpLoc Ω 2 u) (hG2 : MemLpLoc Ω 2 G)
    (heq : ∀ φ : V → ℝ, IsTestFunctionOn Ω φ →
      ∫ x, ⟪A x (G x), gradient φ x⟫ = -∫ x, f x * φ x)
    {e : V} (he : ‖e‖ = 1) {y₀ : V} (hy₀ : y₀ ∈ Ω) :
    ∃ W, IsOpen W ∧ y₀ ∈ W ∧ W ⊆ Ω ∧
      ∃ ũ : V → ℝ, ContDiffOn ℝ ∞ ũ W ∧ ∀ᵐ x, x ∈ W → ũ x = u x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ y₀ hy₀
  set χ : ContDiffBump y₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩ with hχ
  have hχΩ : tsupport χ ⊆ Ω := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by simp [hχ]; linarith)).trans hball
  have hχt : IsTestFunctionOn Ω χ := ⟨χ.contDiff, χ.hasCompactSupport, hχΩ⟩
  set g : V → ℝ := fun x ↦ f x * χ x with hgdef
  have hgt : IsTestFunctionOn Ω g := hχt.mul_contDiffOn hΩ hf
  set W := ball y₀ (ε / 4) with hW
  have hWo : IsOpen W := isOpen_ball
  have hWΩ : W ⊆ Ω := (ball_subset_ball (by linarith)).trans hball
  have hgW : ∀ x ∈ W, g x = f x := fun x hx ↦ by
    simp [hgdef, χ.one_of_mem_closedBall (ball_subset_closedBall hx)]
  set P := primAlong g e with hP
  have hPc : ContDiff ℝ ∞ P := contDiff_primAlong hgt.1 e
  set F : V → V := fun x ↦ P x • e with hF
  have hFc : ContDiff ℝ ∞ F := hPc.smul contDiff_const
  have hsol : IsWeakSolutionDivOn W A F u G := by
    refine ⟨fun v ↦ (hG v).mono hWΩ, fun K hK hc ↦ hu K (hK.trans hWΩ) hc,
      fun K hK hc ↦ hG2 K (hK.trans hWΩ) hc,
      fun K _ hc ↦ memLp_two_of_continuousOn hc hFc.continuous.continuousOn, fun φ hφ ↦ ?_⟩
    have hφΩ : IsTestFunctionOn Ω φ := hφ.mono hWΩ
    have hK : IsCompact (tsupport φ) := hφ.2.1
    have hgr : Continuous (gradient φ) :=
      continuousOn_univ.1 (continuousOn_gradient isOpen_univ (hφ.1.contDiffOn.of_le (by simp)))
    have hgrK : tsupport (gradient φ) ⊆ tsupport φ :=
      tsupport_subset_of_eq_zero (isClosed_tsupport _) fun y hy ↦ by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hy).gradient_eq]; simp [gradient]
    have hAG : MemLp (fun x ↦ A x (G x)) 2 (volume.restrict (tsupport φ)) :=
      (MemLpLoc.clm_apply hA.continuousOn hG2) _ (hφ.2.2.trans hWΩ) hK
    have hi1 : Integrable fun x ↦ ⟪A x (G x), gradient φ x⟫ :=
      integrable_inner_of_tsupport hK hAG hgr hgrK
    have hi2 : Integrable fun x ↦ ⟪F x, gradient φ x⟫ :=
      integrable_inner_of_tsupport hK (memLp_two_of_continuousOn hK hFc.continuous.continuousOn)
        hgr hgrK
    have hibp := integral_mul_fderiv_of_contDiffOn isOpen_univ
      (hPc.of_le (by simp)).contDiffOn (hφ.mono (subset_univ W)) e
    have e1 : ∫ x, ⟪F x, gradient φ x⟫ = ∫ x, P x * fderiv ℝ φ x e := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [hF]
      rw [real_inner_smul_left, real_inner_comm, inner_gradient_apply']
    have e2 : ∫ x, fderiv ℝ P x e * φ x = ∫ x, f x * φ x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only
      rw [hP, fderiv_primAlong_apply hgt.1 he]
      by_cases hx : x ∈ tsupport φ
      · rw [hgW x (hφ.2.2 hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp_rw [inner_sub_left]
    rw [integral_sub hi1 hi2, heq φ hφΩ, e1, hibp, e2]
    ring
  have hell' : ∀ K ⊆ W, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫ :=
    fun K hK hc ↦ hell K (hK.trans hWΩ) hc
  have hFk : ∀ k e', MemWLoc W 2 k (fun x ↦ ⟪F x, e'⟫) := fun k e' ↦
    memWLoc_of_contDiffOn hWo k (hFc.inner ℝ contDiff_const).contDiffOn
  have hGk : ∀ k e', MemWLoc W 2 k (fun x ↦ ⟪G x, e'⟫) := fun k e' ↦
    hsol.memWLoc_inner hWo (hA.mono hWΩ) hell' k (hFk k) e'
  refine ⟨W, hWo, mem_ball_self (by positivity), hWΩ,
    exists_contDiffOn_ae_eq_of_memWLoc_two hWo fun k ↦ ?_⟩
  cases k with
  | zero => exact hsol.2.1
  | succ k => exact ⟨hsol.2.1, fun v ↦ ⟨_, hsol.1 v, hGk k v⟩⟩

/-- **Interior regularity for `div (A ∇u) = f`**, `f` smooth: `u` has a `C^∞` representative. -/
theorem exists_contDiffOn_ae_eq_of_poisson {Ω : Set V} (hΩ : IsOpen Ω) {A : V → V →L[ℝ] V}
    (hA : ContDiffOn ℝ ∞ A Ω)
    (hell : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    {f : V → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) {u : V → ℝ} {G : V → V} (hG : HasWeakGradOn Ω u G)
    (hu : MemLpLoc Ω 2 u) (hG2 : MemLpLoc Ω 2 G)
    (heq : ∀ φ : V → ℝ, IsTestFunctionOn Ω φ →
      ∫ x, ⟪A x (G x), gradient φ x⟫ = -∫ x, f x * φ x) :
    ∃ ũ : V → ℝ, ContDiffOn ℝ ∞ ũ Ω ∧ ∀ᵐ x, x ∈ Ω → ũ x = u x := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨fun _ ↦ u 0, contDiffOn_const, Eventually.of_forall fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x 0]
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have he : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm hv
    exact exists_contDiffOn_ae_eq_of_local fun y hy ↦
      exists_local_rep_of_poisson hΩ hA hell hf hG hu hG2 heq he hy

end IntermediateCurvature.PDE
