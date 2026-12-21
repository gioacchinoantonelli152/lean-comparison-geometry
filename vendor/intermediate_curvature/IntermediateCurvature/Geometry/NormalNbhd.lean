module

public import IntermediateCurvature.Geometry.ExpMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Normal neighbourhoods (G5)

Let `M` be a Hausdorff Riemannian manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional) and
`p : M`. We identify `T_pM` with `E` (definitionally), but measure balls with the
**Riemannian norm** of `T_pM`, i.e. `Metric.ball (0 : TangentSpace 𝓘(ℝ, E) p) r`.

Main results:
* `exists_normalBall`: there is `r > 0` and an `OpenPartialHomeomorph E M` with source the
  Riemannian ball `B_r(0) ⊆ T_pM`, equal to `exp_p` on it (the ball lies in the domain of
  `exp_p`), with `p` in its (open) target, and smooth with smooth inverse;
* `normalBallDiffeo`: the same packaged as a Mathlib `PartialDiffeomorph`.

Proof: in the chart `φ` at `p`, `f = φ ∘ exp_p` is `C^∞` near `0` with `Df(0) = id`
(`hasMFDerivAt_expMap_zero`); the inverse function theorem gives a local inverse, which is
`C^∞` where `Df` is invertible; shrink to a Riemannian ball and compose with `φ⁻¹`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M]

/-- The exponential map at `p` read in the preferred chart at `p`. -/
abbrev expChart (p : M) (v : E) : E :=
  extChartAt 𝓘(ℝ, E) p (expMap (E := E) p v)

lemma contDiffAt_expChart {p : M} {v : E}
    (hv : (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M)
    (hs : expMap (E := E) p v ∈ (chartAt E p).source) :
    ContDiffAt ℝ ∞ (expChart p) v := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun w : E ↦ expMap (E := E) p w) v :=
    (contMDiffOn_expMap_fiber p).contMDiffAt ((isOpen_expDomain_fiber p).mem_nhds hv)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p) (expMap (E := E) p v) :=
    contMDiffAt_extChartAt' hs
  exact contMDiffAt_iff_contDiffAt.mp (h2.comp v h1)

lemma hasFDerivAt_expChart_zero (p : M) :
    HasFDerivAt (expChart p) (ContinuousLinearMap.id ℝ E) (0 : E) := by
  have h1 := hasMFDerivAt_expMap_zero (E := E) p
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (expMap (E := E) p 0)
      (ContinuousLinearMap.id ℝ E) := by
    rw [expMap_zero]
    have h := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E p)).hasMFDerivAt
    rwa [mfderiv_extChartAt_self] at h
  have h3 := h2.comp (0 : E) h1
  exact hasMFDerivAt_iff_hasFDerivAt.mp h3

variable (E) in
/-- The ball of radius `r` about `0` in `T_pM ≅ E` **for the Riemannian norm of `T_pM`** (the
type argument fixes the norm instance: that of the `RiemannianBundle`, not the norm of `E`). -/
abbrev tangentBall (p : M) (r : ℝ) : Set E :=
  @Metric.ball (TangentSpace 𝓘(ℝ, E) p) _ 0 r

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
/-- Membership in `tangentBall` in terms of the Riemannian inner product `g_p`. -/
lemma mem_tangentBall_iff {p : M} {r : ℝ} (hr : 0 ≤ r) {v : TangentSpace 𝓘(ℝ, E) p} :
    v ∈ tangentBall E p r ↔ @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ v v < r ^ 2 := by
  have h1 : v ∈ tangentBall E p r ↔ @dist (TangentSpace 𝓘(ℝ, E) p) _ v 0 < r := Iff.rfl
  rw [h1, dist_zero_right, real_inner_self_eq_norm_sq]
  exact (sq_lt_sq₀ (norm_nonneg _) hr).symm

variable (E) in
/-- **Normal ball data.** `e` is an open partial homeomorphism `E ≅ T_pM → M` whose source is
the ball of radius `r` about `0` **for the Riemannian norm of `T_pM`**, which lies in the domain
of `exp_p`, on which `e = exp_p`; `p` lies in the (open) target, and `e`, `e.symm` are `C^∞`
on source and target. -/
structure IsNormalBall (p : M) (r : ℝ) (e : OpenPartialHomeomorph E M) : Prop where
  source_eq : e.source = tangentBall E p r
  mem_target : p ∈ e.target
  mem_expDomain : ∀ v ∈ e.source, (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M
  eq_expMap : ∀ v ∈ e.source, e v = expMap (E := E) p v
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target

/-- **G5: normal balls exist.** For every `p` there are `r > 0` and a normal ball of radius `r`:
`exp_p` restricted to the Riemannian ball `B_r(0) ⊆ T_pM` is a diffeomorphism onto an open
neighbourhood of `p`. -/
theorem exists_isNormalBall (p : M) : ∃ r > (0 : ℝ), ∃ e, IsNormalBall E p r e := by
  set f := expChart (E := E) p with hfdef
  set D := {v : E | (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M} with hD
  have hDo : IsOpen D := isOpen_expDomain_fiber p
  have h0D : (0 : E) ∈ D := zero_mem_expDomain p
  have hexp_cont : ContinuousOn (fun v : E ↦ expMap (E := E) p v) D :=
    (contMDiffOn_expMap_fiber p).continuousOn
  set S := D ∩ (fun v : E ↦ expMap (E := E) p v) ⁻¹' (chartAt E p).source with hS
  have hSo : IsOpen S := hexp_cont.isOpen_inter_preimage hDo (chartAt E p).open_source
  have h0S : (0 : E) ∈ S := by
    refine ⟨h0D, ?_⟩
    show expMap (E := E) p 0 ∈ (chartAt E p).source
    rw [expMap_zero]
    exact mem_chart_source E p
  have hfS : ∀ v ∈ S, ContDiffAt ℝ ∞ f v := fun v hv ↦ contDiffAt_expChart hv.1 hv.2
  have hf0 := hfS 0 h0S
  have hf' : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 :=
    hasFDerivAt_expChart_zero p
  set h := hf0.toOpenPartialHomeomorph f hf' (by simp) with hh
  have hhf : ∀ v, h v = f v := fun v ↦ rfl
  -- the derivative is invertible near `0`
  have hW : {v : E | fderiv ℝ f v ∈ range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)} ∈ 𝓝 (0 : E) := by
    have hc : ContinuousAt (fderiv ℝ f) 0 :=
      (hf0.fderiv_right (m := 1) (by simp)).continuousAt
    have hmem : fderiv ℝ f 0 ∈ range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) :=
      ⟨ContinuousLinearEquiv.refl ℝ E, hf'.fderiv.symm⟩
    exact hc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hmem)
  have hU : h.source ∩ S ∩ {v : E | fderiv ℝ f v ∈ range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)} ∈
      𝓝 (0 : E) :=
    inter_mem (inter_mem (h.open_source.mem_nhds
      (hf0.mem_toOpenPartialHomeomorph_source hf' (by simp))) (hSo.mem_nhds h0S)) hW
  obtain ⟨r, hr, hball⟩ :=
    (Metric.nhds_basis_ball (x := (0 : TangentSpace 𝓘(ℝ, E) p))).mem_iff.mp hU
  set B : Set E := tangentBall E p r with hBdef
  have hBo : IsOpen B := by
    have := Metric.isOpen_ball (α := TangentSpace 𝓘(ℝ, E) p) (x := 0) (ε := r)
    exact this
  have h0B : (0 : E) ∈ B := by
    have := mem_ball_self (α := TangentSpace 𝓘(ℝ, E) p) (x := 0) hr
    exact this
  have hBU : ∀ v ∈ B, (v ∈ h.source ∧ v ∈ S) ∧
      fderiv ℝ f v ∈ range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) := fun v hv ↦ hball hv
  set e₁ := h.restrOpen B hBo with he₁
  have hfv : ∀ v ∈ S, f v = chartAt E p (expMap (E := E) p v) := fun v _ ↦ rfl
  have hftgt : ∀ v ∈ S, f v ∈ (chartAt E p).target := fun v hv ↦ by
    rw [hfv v hv]; exact (chartAt E p).map_source hv.2
  set e := e₁.trans (chartAt E p).symm with he
  have hesrc : e.source = B := by
    ext v
    simp only [he, he₁, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      OpenPartialHomeomorph.symm_source, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨⟨_, hvB⟩, _⟩; exact hvB
    · intro hvB
      exact ⟨⟨(hBU v hvB).1.1, hvB⟩, hftgt v (hBU v hvB).1.2⟩
  have heval : ∀ v ∈ B, e v = expMap (E := E) p v := fun v hv ↦ by
    show (chartAt E p).symm (f v) = _
    rw [hfv v (hBU v hv).1.2]
    exact (chartAt E p).left_inv (hBU v hv).1.2.2
  refine ⟨r, hr, e, ⟨hesrc, ?_, fun v hv ↦ ?_, fun v hv ↦ heval v (hesrc ▸ hv), ?_, ?_⟩⟩
  · -- `p ∈ target`
    have hf0p : f 0 = chartAt E p p := by
      show extChartAt 𝓘(ℝ, E) p (expMap (E := E) p 0) = _
      rw [expMap_zero]; rfl
    simp only [he, he₁, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, mem_inter_iff, mem_preimage]
    refine ⟨mem_chart_source E p, ?_, ?_⟩
    · rw [← hf0p]; exact hf0.image_mem_toOpenPartialHomeomorph_target hf' (by simp)
    · have : h.symm (f 0) = 0 :=
        h.left_inv (hf0.mem_toOpenPartialHomeomorph_source hf' (by simp))
      show h.symm (chartAt E p p) ∈ B
      rw [← hf0p, this]; exact h0B
  · rw [hesrc] at hv; exact (hBU v hv).1.2.1
  · rw [hesrc]
    exact ((contMDiffOn_expMap_fiber p).mono fun v hv ↦ (hBU v hv).1.2.1).congr heval
  · intro q hq
    simp only [he, he₁, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, mem_inter_iff, mem_preimage] at hq
    obtain ⟨hq₁, hq₂, hq₃⟩ := hq
    set a := chartAt E p q with ha
    set v := h.symm a with hv
    have hvB : v ∈ B := hq₃
    obtain ⟨⟨hvsrc, hvS⟩, L, hL⟩ := hBU v hvB
    have hfa : f v = a := h.right_inv hq₂
    have hdiff : HasFDerivAt h ((L : E ≃L[ℝ] E) : E →L[ℝ] E) (h.symm a) := by
      rw [hL]
      exact ((hfS v hvS).differentiableAt (by simp)).hasFDerivAt
    have hsymm : ContDiffAt ℝ ∞ h.symm a := h.contDiffAt_symm hq₂ hdiff (hfS v hvS)
    have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p : M → E) q :=
      contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) hq₁
    exact ((contMDiffAt_iff_contDiffAt.mpr hsymm).comp q hchart).contMDiffWithinAt

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
lemma isOpen_tangentBall (p : M) (r : ℝ) : IsOpen (tangentBall E p r) := by
  have := Metric.isOpen_ball (α := TangentSpace 𝓘(ℝ, E) p) (x := 0) (ε := r)
  exact this

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
lemma zero_mem_tangentBall (p : M) {r : ℝ} (hr : 0 < r) : (0 : E) ∈ tangentBall E p r := by
  have := mem_ball_self (α := TangentSpace 𝓘(ℝ, E) p) (x := 0) hr
  exact this

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
lemma tangentBall_mono (p : M) {s r : ℝ} (hsr : s ≤ r) : tangentBall E p s ⊆ tangentBall E p r := by
  have := ball_subset_ball (α := TangentSpace 𝓘(ℝ, E) p) (x := 0) hsr
  exact this

namespace IsNormalBall

variable {p : M} {r : ℝ} {e : OpenPartialHomeomorph E M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
lemma zero_mem_source (h : IsNormalBall E p r e) (hr : 0 < r) : (0 : E) ∈ e.source := by
  rw [h.source_eq]; exact zero_mem_tangentBall p hr

lemma apply_zero (h : IsNormalBall E p r e) (hr : 0 < r) : e 0 = p :=
  (h.eq_expMap 0 (h.zero_mem_source hr)).trans (expMap_zero p)

lemma symm_apply_self (h : IsNormalBall E p r e) (hr : 0 < r) : e.symm p = 0 := by
  conv_lhs => rw [← h.apply_zero hr]
  exact e.left_inv (h.zero_mem_source hr)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
/-- The target of a normal ball is the image of the Riemannian ball under `exp_p`; it is an open
neighbourhood of `p`. -/
lemma target_eq_image (h : IsNormalBall E p r e) :
    e.target = (fun v : E ↦ expMap (E := E) p v) '' tangentBall E p r := by
  rw [← h.source_eq, ← e.image_source_eq_target]
  exact image_congr fun v hv ↦ h.eq_expMap v hv

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
lemma injOn_expMap (h : IsNormalBall E p r e) :
    InjOn (fun v : E ↦ expMap (E := E) p v) (tangentBall E p r) := by
  rw [← h.source_eq]
  exact e.injOn.congr fun v hv ↦ h.eq_expMap v hv

/-- A normal ball of radius `r` restricts to a normal ball of any radius `0 < s ≤ r`. -/
theorem restr (h : IsNormalBall E p r e) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    IsNormalBall E p s (e.restrOpen (tangentBall E p s) (isOpen_tangentBall p s)) where
  source_eq := by
    rw [OpenPartialHomeomorph.restrOpen_source, h.source_eq]
    exact inter_eq_right.mpr (tangentBall_mono p hsr)
  mem_target := by
    refine ⟨h.mem_target, ?_⟩
    show e.symm p ∈ tangentBall E p s
    rw [h.symm_apply_self (hs.trans_le hsr)]
    exact zero_mem_tangentBall p hs
  mem_expDomain v hv := h.mem_expDomain v hv.1
  eq_expMap v hv := h.eq_expMap v hv.1
  contMDiffOn := h.contMDiffOn.mono inter_subset_left
  contMDiffOn_symm := h.contMDiffOn_symm.mono inter_subset_left

/-- A normal ball as a Mathlib `PartialDiffeomorph` (smooth, with smooth inverse). -/
def toPartialDiffeomorph (h : IsNormalBall E p r e) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞ where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := h.contMDiffOn
  contMDiffOn_invFun := h.contMDiffOn_symm

end IsNormalBall

/-- **G5, all small radii.** There is `r > 0` such that for every `0 < s ≤ r`, `exp_p` restricted
to the Riemannian ball `B_s(0) ⊆ T_pM` is a diffeomorphism onto an open neighbourhood of `p`. -/
theorem exists_isNormalBall_forall_le (p : M) :
    ∃ r > (0 : ℝ), ∀ s, 0 < s → s ≤ r → ∃ e, IsNormalBall E p s e := by
  obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := E) p
  exact ⟨r, hr, fun s hs hsr ↦ ⟨_, he.restr hs hsr⟩⟩

end IntermediateCurvature
