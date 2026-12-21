module

public import RicciGeometry.Soul.SubmanifoldTangent
public import IntermediateCurvature.Geometry.ExpLocalInverse
public import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Immersion implies local embedding; a local inverse of `exp` smooth near a point

* `exists_isOpen_isEmbedding_of_injective_mfderiv` -- a map `ψ : 𝔼 m → M`, `C^∞` near `a`, whose
  differential at `a` is injective, is a `C^∞` immersion and a topological embedding on an open
  neighbourhood of `a` (a left inverse `P` of `Dψ(a)` in the chart at `ψ a`, the inverse function
  theorem for `P ∘ chart ∘ ψ`);
* `isEmbeddedSubmanifold_image_of_isOpen` -- the image of an open subset of such a neighbourhood
  is an embedded submanifold (`IsEmbeddedSubmanifold`);
* `exists_expMap_localInverse_nhds` -- the local inverse of `exp_q` at a nondegenerate vector, in
  the form of `IntermediateCurvature.exists_expMap_localInverse` but `C^∞` at every point of a
  neighbourhood (`ContMDiffAt ∞` at a single point does not give smoothness nearby).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Immersion implies local embedding.** If `ψ : 𝔼 m → M` is `C^∞` near `a` and `Dψ(a)` is
injective, there is an open `W ∋ a` on which `ψ` is `C^∞`, has injective differential, and is a
topological embedding. -/
theorem exists_isOpen_isEmbedding_of_injective_mfderiv {m : ℕ} {ψ : (𝔼 m) → M} {a : 𝔼 m}
    (hψ : ∀ᶠ w in 𝓝 a, ContMDiffAt 𝓘(ℝ, 𝔼 m) 𝓘(ℝ, 𝔼 n) ∞ ψ w)
    (hinj : Injective (mfderiv 𝓘(ℝ, 𝔼 m) 𝓘(ℝ, 𝔼 n) ψ a)) :
    ∃ W : Set (𝔼 m), IsOpen W ∧ a ∈ W ∧ ContMDiffOn 𝓘(ℝ, 𝔼 m) 𝓘(ℝ, 𝔼 n) ∞ ψ W ∧
      (∀ w ∈ W, Injective (mfderiv 𝓘(ℝ, 𝔼 m) 𝓘(ℝ, 𝔼 n) ψ w)) ∧
      IsEmbedding (W.domRestrict ψ) := by
  have hψa : ContMDiffAt 𝓘(ℝ, 𝔼 m) 𝓘(ℝ, 𝔼 n) ∞ ψ a := hψ.self_of_nhds
  obtain ⟨hψc, hψd⟩ := hasFDerivAt_extChartAt_comp (n := n) hψa
  set e : M → 𝔼 n := ⇑(extChartAt 𝓘(ℝ, 𝔼 n) (ψ a)) with he
  set D : (𝔼 m) →L[ℝ] (𝔼 n) := (mfderiv 𝓘(ℝ, 𝔼 m) 𝓘(ℝ, 𝔼 n) ψ a : (𝔼 m) →L[ℝ] (𝔼 n)) with hD
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := D) hinj
  set h : (𝔼 m) → (𝔼 m) := fun w ↦ P (e (ψ w)) with hh
  have hhc : ContDiffAt ℝ ∞ h a := P.contDiff.contDiffAt.comp a hψc
  have hhd : HasFDerivAt h (P.comp D) a := P.hasFDerivAt.comp a hψd
  have hPD : P.comp D = ((ContinuousLinearEquiv.refl ℝ (𝔼 m) : (𝔼 m) ≃L[ℝ] (𝔼 m)) :
      (𝔼 m) →L[ℝ] (𝔼 m)) := ContinuousLinearMap.ext hP
  rw [hPD] at hhd
  let R := hhc.toOpenPartialHomeomorph h hhd (by simp)
  have haR : a ∈ R.source := hhc.mem_toOpenPartialHomeomorph_source hhd (by simp)
  have hfc : ContinuousAt (fderiv ℝ h) a := (hhc.fderiv_right (m := 0) (by simp)).continuousAt
  have E5 : ∀ᶠ w in 𝓝 a, fderiv ℝ h w ∈
      Set.range ((↑) : ((𝔼 m) ≃L[ℝ] (𝔼 m)) → ((𝔼 m) →L[ℝ] (𝔼 m))) :=
    hfc.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_, hhd.fderiv.symm⟩)
  have E3 : ∀ᶠ w in 𝓝 a, ψ w ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (ψ a)).source :=
    hψa.continuousAt.eventually_mem
      ((isOpen_extChartAt_source (ψ a)).mem_nhds (mem_extChartAt_source (ψ a)))
  have E1 : ∀ᶠ w in 𝓝 a, w ∈ R.source := R.open_source.mem_nhds haR
  obtain ⟨W, hWsub, hWo, haW⟩ := _root_.mem_nhds_iff.1 (hψ.and (E3.and (E1.and E5)))
  refine ⟨W, hWo, haW, fun w hw ↦ (hWsub hw).1.contMDiffWithinAt, ?_, ?_⟩
  · intro w hw
    obtain ⟨hwC, hwchart, hwR, e', he'⟩ := hWsub hw
    have hwchart' : ψ w ∈ (chartAt (𝔼 n) (ψ a)).source := by
      simpa [extChartAt_source] using hwchart
    have hmd : MDifferentiableAt 𝓘(ℝ, 𝔼 m) 𝓘(ℝ, 𝔼 n) ψ w := hwC.mdifferentiableAt (by simp)
    have h1 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, 𝔼 n)) (x := ψ a)
      hwchart').hasMFDerivAt.comp w hmd.hasMFDerivAt
    have h2 := hasMFDerivAt_iff_hasFDerivAt.1 h1
    have h3 : HasFDerivAt h _ w := P.hasFDerivAt.comp w h2
    intro (ξ : 𝔼 m) (η : 𝔼 m) hξη
    have h4 : (fderiv ℝ h w) ξ = (fderiv ℝ h w) η := by
      rw [h3.fderiv]
      exact congrArg (fun x : TangentSpace 𝓘(ℝ, 𝔼 n) (ψ w) ↦
        P ((mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (extChartAt 𝓘(ℝ, 𝔼 n) (ψ a)) (ψ w)) x)) hξη
    rw [← he'] at h4
    exact e'.injective h4
  · have hWR : W ⊆ R.source := fun w hw ↦ (hWsub hw).2.2.1
    let O : Set M := (extChartAt 𝓘(ℝ, 𝔼 n) (ψ a)).source
    let ψr : W → O := fun w ↦ ⟨ψ w, (hWsub w.2).2.1⟩
    have hψcont : ContinuousOn ψ W := fun w hw ↦ (hWsub hw).1.continuousAt.continuousWithinAt
    have hψr_cont : Continuous ψr := Continuous.subtype_mk hψcont.domRestrict _
    let g : O → 𝔼 m := fun x ↦ P (e x.1)
    have hg : Continuous g :=
      P.continuous.comp ((continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼 n)) (ψ a)).comp_continuous
        continuous_subtype_val (fun x ↦ x.2))
    have hgψ : IsEmbedding (g ∘ ψr) :=
      R.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion hWR)
    exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hψr_cont hg hgψ)

/-- The image of an open subset `S` of a neighbourhood as in
`exists_isOpen_isEmbedding_of_injective_mfderiv` is an embedded `m`-submanifold. -/
theorem isEmbeddedSubmanifold_image_of_isOpen {m : ℕ} {ψ : (𝔼 m) → M} {W : Set (𝔼 m)}
    (hWc : ContMDiffOn 𝓘(ℝ, 𝔼 m) 𝓘(ℝ, 𝔼 n) ∞ ψ W)
    (hWi : ∀ w ∈ W, Injective (mfderiv 𝓘(ℝ, 𝔼 m) 𝓘(ℝ, 𝔼 n) ψ w))
    (hWe : IsEmbedding (W.domRestrict ψ)) {S : Set (𝔼 m)} (hS : IsOpen S) (hSW : S ⊆ W) :
    IsEmbeddedSubmanifold (n := n) m (ψ '' S) := by
  rintro p ⟨s, hs, rfl⟩
  refine ⟨univ, S, ψ, ⟨isOpen_univ, hS, hWc.mono hSW, fun w hw ↦ hWi w (hSW hw),
    (inter_univ _).symm, ?_⟩, mem_univ _⟩
  exact hWe.comp (IsEmbedding.inclusion hSW)

section LocalInverse

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Smooth local inverse of `exp_q`, smooth near the point.** As
`IntermediateCurvature.exists_expMap_localInverse`, with `V` moreover `C^∞` at every point of a
neighbourhood of `exp_q w`. -/
theorem exists_expMap_localInverse_nhds {q : M} {w : 𝔼 n} (hw : Injective (dExp q w)) :
    ∃ V : M → 𝔼 n,
      (∀ᶠ y in 𝓝 (expMap (E := 𝔼 n) q w), ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ V y) ∧
      V (expMap (E := 𝔼 n) q w) = w ∧
      (∀ᶠ y in 𝓝 (expMap (E := 𝔼 n) q w), expMap (E := 𝔼 n) q (V y) = y) ∧
      ∀ᶠ v in 𝓝 w, V (expMap (E := 𝔼 n) q v) = v := by
  set x := expMap (E := 𝔼 n) q w with hx
  set F : (𝔼 n) → (𝔼 n) := fun v ↦ extChartAt 𝓘(ℝ, 𝔼 n) x (expMap (E := 𝔼 n) q v) with hFdef
  have hdom := mem_expDomain_of_completeSpace (E := 𝔼 n) q w
  have hF : ContDiffAt ℝ ∞ F w := contDiffAt_chart_expMap hdom (mem_chart_source (𝔼 n) x)
  set L : (𝔼 n) →L[ℝ] (𝔼 n) := fderiv ℝ F w with hLdef
  have hLv : ∀ v, L v = dExp q w v := fun v ↦ by
    rw [hLdef, hFdef, fderiv_chart_expMap hdom (mem_chart_source (𝔼 n) x)]
    exact tangentCoordChange_self (mem_extChartAt_source x)
  have hLinj : Injective L := fun u v huv ↦ hw (by rw [← hLv, ← hLv]; exact huv)
  have hLsurj : Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : (𝔼 n) →ₗ[ℝ] (𝔼 n)))).mp hLinj
  set f' : (𝔼 n) ≃L[ℝ] (𝔼 n) := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLinj) (LinearMap.range_eq_top.mpr hLsurj) with hf'
  have hf'L : (f' : (𝔼 n) →L[ℝ] (𝔼 n)) = L := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hFd : HasFDerivAt F (f' : (𝔼 n) →L[ℝ] (𝔼 n)) w := by
    rw [hf'L]; exact (hF.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hF.hasStrictFDerivAt hFd hn
  set G : (𝔼 n) → (𝔼 n) := hF.localInverse hFd hn with hG
  have hGs : G = hs.localInverse F f' w := rfl
  have hFw : F w = extChartAt 𝓘(ℝ, 𝔼 n) x x := rfl
  have hGc : ContDiffAt ℝ ∞ G (extChartAt 𝓘(ℝ, 𝔼 n) x x) := by
    rw [← hFw]; exact hF.to_localInverse hFd hn
  have hGx : G (extChartAt 𝓘(ℝ, 𝔼 n) x x) = w := by
    rw [← hFw]; exact hF.localInverse_apply_image hFd hn
  -- smoothness of `G` near `F w`
  set R := hs.toOpenPartialHomeomorph F with hR
  have hGR : G = R.symm := rfl
  have haR : w ∈ R.source := hs.mem_toOpenPartialHomeomorph_source
  have hFwT : F w ∈ R.target := R.map_source haR
  have hA1 : ∀ᶠ v' in 𝓝 w, ContDiffAt ℝ ∞ F v' := by
    have hch : ∀ᶠ v' in 𝓝 w, expMap (E := 𝔼 n) q v' ∈ (chartAt (𝔼 n) x).source :=
      (continuous_expMap_fiber (E := 𝔼 n) q).continuousAt.eventually_mem
        ((chartAt (𝔼 n) x).open_source.mem_nhds (mem_chart_source (𝔼 n) x))
    filter_upwards [hch] with v' hv'
    exact contDiffAt_chart_expMap (mem_expDomain_of_completeSpace (E := 𝔼 n) q v') hv'
  have hfc : ContinuousAt (fderiv ℝ F) w := (hF.fderiv_right (m := 0) (by simp)).continuousAt
  have hA3 : ∀ᶠ v' in 𝓝 w, fderiv ℝ F v' ∈
      Set.range ((↑) : ((𝔼 n) ≃L[ℝ] (𝔼 n)) → ((𝔼 n) →L[ℝ] (𝔼 n))) :=
    hfc.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ⟨f', hFd.fderiv.symm⟩)
  have hA : ∀ᶠ c in 𝓝 (F w), ContDiffAt ℝ ∞ R.symm c := by
    have hc : ContinuousAt R.symm (F w) := R.continuousAt_symm hFwT
    have hev : ∀ᶠ v' in 𝓝 (R.symm (F w)), ContDiffAt ℝ ∞ F v' ∧ fderiv ℝ F v' ∈
        Set.range ((↑) : ((𝔼 n) ≃L[ℝ] (𝔼 n)) → ((𝔼 n) →L[ℝ] (𝔼 n))) := by
      rw [show R.symm (F w) = w from hGx]
      exact hA1.and hA3
    filter_upwards [hc.eventually hev, R.open_target.mem_nhds hFwT] with c hc1 hcT
    obtain ⟨h1, e, he⟩ := hc1
    refine R.contDiffAt_symm hcT (f₀' := e) ?_ h1
    rw [he]
    exact (h1.differentiableAt (by simp)).hasFDerivAt
  have h3 : ∀ᶠ y in 𝓝 x, y ∈ (chartAt (𝔼 n) x).source :=
    (chartAt (𝔼 n) x).open_source.mem_nhds (mem_chart_source (𝔼 n) x)
  have hnb : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞
      (fun y ↦ G (extChartAt 𝓘(ℝ, 𝔼 n) x y)) y := by
    have h1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ R.symm (extChartAt 𝓘(ℝ, 𝔼 n) x y) :=
      (continuousAt_extChartAt x).eventually (by rw [← hFw]; exact hA)
    filter_upwards [h1, h3] with y hy1 hy3
    exact hy1.contMDiffAt.comp y (contMDiffAt_extChartAt' hy3)
  refine ⟨fun y ↦ G (extChartAt 𝓘(ℝ, 𝔼 n) x y), hnb, hGx, ?_, ?_⟩
  · have hcV : ContinuousAt (fun y ↦ G (extChartAt 𝓘(ℝ, 𝔼 n) x y)) x :=
      hGc.continuousAt.comp (continuousAt_extChartAt x)
    have hexp : ContinuousAt (fun y ↦ expMap (E := 𝔼 n) q (G (extChartAt 𝓘(ℝ, 𝔼 n) x y))) x := by
      have hc : ContinuousAt (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) q v)
          (G (extChartAt 𝓘(ℝ, 𝔼 n) x x)) := (continuous_expMap_fiber (E := 𝔼 n) q).continuousAt
      exact ContinuousAt.comp (g := fun v : 𝔼 n ↦ expMap (E := 𝔼 n) q v)
        (f := fun y ↦ G (extChartAt 𝓘(ℝ, 𝔼 n) x y)) (x := x) hc hcV
    have h1 : ∀ᶠ y in 𝓝 x, expMap (E := 𝔼 n) q (G (extChartAt 𝓘(ℝ, 𝔼 n) x y)) ∈
        (extChartAt 𝓘(ℝ, 𝔼 n) x).source := by
      refine hexp.preimage_mem_nhds ?_
      rw [hGx]
      exact (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
    have h2 : ∀ᶠ y in 𝓝 x, F (G (extChartAt 𝓘(ℝ, 𝔼 n) x y)) = extChartAt 𝓘(ℝ, 𝔼 n) x y := by
      have h := hs.eventually_right_inverse
      rw [← hGs, hFw] at h
      exact (continuousAt_extChartAt x).eventually h
    have h3' : ∀ᶠ y in 𝓝 x, y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x).source :=
      (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
    filter_upwards [h1, h2, h3'] with y hy1 hy2 hy3
    have := congrArg (extChartAt 𝓘(ℝ, 𝔼 n) x).symm hy2
    rwa [hFdef, (extChartAt 𝓘(ℝ, 𝔼 n) x).left_inv hy1, (extChartAt 𝓘(ℝ, 𝔼 n) x).left_inv hy3]
      at this
  · have h := hs.eventually_left_inverse
    rw [← hGs] at h
    exact h

end LocalInverse

end RicciGeometry
