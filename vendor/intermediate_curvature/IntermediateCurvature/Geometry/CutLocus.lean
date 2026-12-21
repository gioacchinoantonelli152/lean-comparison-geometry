module

public import IntermediateCurvature.Geometry.HopfRinowRiemannian

/-!
# Uniform normal balls (BG4, toward the cut locus)

**`exists_uniform_isNormalBall`**: every point `x₀` of a Hausdorff Riemannian manifold modelled on
`𝓘(ℝ, E)` has a neighbourhood all of whose points `y` admit a normal ball (`IsNormalBall`) of one
common radius `ρ > 0`. Proof: inverse function theorem for the map
`(y, v) ↦ (y, exp_y v)` read in the chart of `TM` at `(x₀, 0)` and the chart of `M` at `x₀`
(its derivative at `(x₀, 0)` is block triangular with identity diagonal blocks, since
`D(exp_{x₀})(0) = id`), then slicing the local inverse at fixed `y`.

This is the uniformity needed for the barrier argument showing that minimizing geodesics carry no
interior conjugate points (`CutLocus3.lean`, `det_jacobiGram_pos`).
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

/-- **Uniform normal balls**: there are `ρ > 0` and a neighbourhood of `x₀` all of whose points
`y` admit a normal ball of radius `ρ`. -/
theorem exists_uniform_isNormalBall (x₀ : M) :
    ∃ ρ > (0 : ℝ), ∀ᶠ y in 𝓝 x₀, ∃ e : OpenPartialHomeomorph E M, IsNormalBall E y ρ e := by
  set Φ := extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M) with hΦ
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  have hΦsymm : ∀ y ∈ (chartAt E x₀).source, ∀ v : E,
      Φ.symm (φ y, tangentCoordChange 𝓘(ℝ, E) y x₀ y v) = ⟨y, v⟩ := by
    intro y hy v
    have hsrc : (⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Φ.source :=
      (mem_extChartAt_tangent_source_iff _ _).mpr hy
    have h1 : Φ ⟨y, v⟩ = (φ y, tangentCoordChange 𝓘(ℝ, E) y x₀ y v) :=
      extChartAt_tangent_apply _ _
    rw [← h1]
    exact Φ.left_inv hsrc
  set expT : TangentBundle 𝓘(ℝ, E) M → M := fun q ↦ expMap q.1 q.2 with hexpT
  set O : Set (E × E) := Φ.target ∩ Φ.symm ⁻¹' (expDomain E M ∩ expT ⁻¹' (chartAt E x₀).source)
    with hO
  have hOo : IsOpen O :=
    (continuousOn_extChartAt_symm _).isOpen_inter_preimage (isOpen_extChartAt_target _)
      ((contMDiffOn_expMap (E := E) (M := M)).continuousOn.isOpen_inter_preimage
        isOpen_expDomain (chartAt E x₀).open_source)
  set G : E × E → E := fun z ↦ φ (expT (Φ.symm z)) with hG
  set F : E × E → E × E := fun z ↦ (z.1, G z) with hF
  have hGs : ∀ z ∈ O, ContDiffAt ℝ ∞ G z := by
    intro z hz
    have h1 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ Φ.symm z :=
      (contMDiffOn_extChartAt_symm _).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds hz.1)
    have h2 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ expT (Φ.symm z) :=
      (contMDiffOn_expMap (E := E) (M := M)).contMDiffAt
        ((isOpen_expDomain (E := E) (M := M)).mem_nhds hz.2.1)
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (expT (Φ.symm z)) :=
      contMDiffAt_extChartAt' hz.2.2
    exact contMDiffAt_iff_contDiffAt.mp ((h3.comp _ h2).comp z h1)
  have hFs : ∀ z ∈ O, ContDiffAt ℝ ∞ F z := fun z hz ↦ contDiffAt_fst.prodMk (hGs z hz)
  -- the base point
  set z₀ : E × E := (φ x₀, 0) with hz₀
  have hx₀s : x₀ ∈ (chartAt E x₀).source := mem_chart_source E x₀
  have hτ₀ : ∀ b : E, tangentCoordChange 𝓘(ℝ, E) x₀ x₀ x₀ b = b := fun b ↦
    tangentCoordChange_self (mem_extChartAt_source x₀)
  have hΦx₀ : ∀ b : E, Φ.symm (φ x₀, b) = ⟨x₀, b⟩ := fun b ↦ by
    have := hΦsymm x₀ hx₀s b
    rwa [hτ₀] at this
  have hz₀O : z₀ ∈ O := by
    refine ⟨?_, ?_⟩
    · rw [extChartAt_tangent_target]
      exact ⟨mem_extChartAt_target x₀, mem_univ _⟩
    · show Φ.symm (φ x₀, 0) ∈ expDomain E M ∩ expT ⁻¹' (chartAt E x₀).source
      rw [hΦx₀]
      refine ⟨zero_mem_expDomain x₀, ?_⟩
      show expMap (E := E) x₀ (0 : E) ∈ (chartAt E x₀).source
      have h0 : expMap (E := E) x₀ (0 : E) = x₀ := expMap_zero x₀
      rw [h0]; exact hx₀s
  -- the derivative at the base point is invertible
  have hGd := ((hGs z₀ hz₀O).differentiableAt (by simp)).hasFDerivAt
  set G' := fderiv ℝ G z₀ with hG'
  have hslice : (fun b : E ↦ G (φ x₀, b)) = expChart (E := E) x₀ := by
    funext b
    show φ (expT (Φ.symm (φ x₀, b))) = _
    rw [hΦx₀]
  have hG'inr : ∀ b : E, G' (0, b) = b := by
    intro b
    have h1 : HasFDerivAt (fun b : E ↦ G (φ x₀, b)) (G'.comp (ContinuousLinearMap.inr ℝ E E)) 0 :=
      hGd.comp (0 : E) (hasFDerivAt_prodMk_right (φ x₀) 0)
    rw [hslice] at h1
    have h2 := (hasFDerivAt_expChart_zero (E := E) x₀).unique h1
    have := congrArg (fun L : E →L[ℝ] E ↦ L b) h2
    exact this.symm
  set D : (E × E) →L[ℝ] (E × E) := (ContinuousLinearMap.fst ℝ E E).prod G' with hD
  have hFd : HasFDerivAt F D z₀ := hasFDerivAt_fst.prodMk hGd
  have hDinj : Injective D := by
    intro z₁ z₂ h
    have h' : D (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
    have ha : (z₁ - z₂).1 = 0 := congrArg Prod.fst h'
    have hb : G' (z₁ - z₂) = 0 := congrArg Prod.snd h'
    have hz : z₁ - z₂ = (0, (z₁ - z₂).2) := Prod.ext ha rfl
    rw [hz, hG'inr] at hb
    exact sub_eq_zero.mp (Prod.ext ha hb)
  set D' : (E × E) ≃L[ℝ] (E × E) :=
    (LinearEquiv.ofInjectiveEndo (D : (E × E) →ₗ[ℝ] (E × E)) hDinj).toContinuousLinearEquiv
    with hD'
  have hD'D : ((D' : (E × E) ≃L[ℝ] (E × E)) : (E × E) →L[ℝ] (E × E)) = D := rfl
  have hFd' : HasFDerivAt F ((D' : (E × E) ≃L[ℝ] (E × E)) : (E × E) →L[ℝ] (E × E)) z₀ := by
    rw [hD'D]; exact hFd
  set H := (hFs z₀ hz₀O).toOpenPartialHomeomorph F hFd' (by simp) with hH
  have hHF : ∀ z, H z = F z := fun z ↦ rfl
  -- invertible derivatives near `z₀`
  have hW : {z : E × E | fderiv ℝ F z ∈ range ((↑) : ((E × E) ≃L[ℝ] (E × E)) →
      (E × E) →L[ℝ] (E × E))} ∈ 𝓝 z₀ := by
    have hc : ContinuousAt (fderiv ℝ F) z₀ :=
      ((hFs z₀ hz₀O).fderiv_right (m := 1) (by simp)).continuousAt
    have hmem : fderiv ℝ F z₀ ∈ range ((↑) : ((E × E) ≃L[ℝ] (E × E)) →
        (E × E) →L[ℝ] (E × E)) := ⟨D', hFd'.fderiv.symm⟩
    exact hc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hmem)
  have hU : H.source ∩ O ∩ {z : E × E | fderiv ℝ F z ∈ range ((↑) : ((E × E) ≃L[ℝ] (E × E)) →
      (E × E) →L[ℝ] (E × E))} ∈ 𝓝 z₀ :=
    inter_mem (inter_mem (H.open_source.mem_nhds
      ((hFs z₀ hz₀O).mem_toOpenPartialHomeomorph_source hFd' (by simp))) (hOo.mem_nhds hz₀O)) hW
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hU
  -- uniform norm comparison
  obtain ⟨C, hC, hCev⟩ := eventually_norm_tangentCoordChange_le (E := E) x₀
  set ρ := a / (2 * C) with hρ
  refine ⟨ρ, by positivity, ?_⟩
  filter_upwards [hCev, (chartAt E x₀).open_source.mem_nhds hx₀s,
    (continuousAt_extChartAt x₀).preimage_mem_nhds (ball_mem_nhds (φ x₀) ha)] with y hyC hys hya
  set τ : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) y x₀ y with hτ
  set σ : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x₀ y y with hσ
  have hyex : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rw [extChartAt_source]; exact hys
  have hyey : y ∈ (extChartAt 𝓘(ℝ, E) y).source := mem_extChartAt_source y
  have hστ : ∀ v, σ (τ v) = v := fun v ↦
    (tangentCoordChange_comp ⟨⟨hyey, hyex⟩, hyey⟩).trans (tangentCoordChange_self hyey)
  have hτσ : ∀ b, τ (σ b) = b := fun b ↦
    (tangentCoordChange_comp ⟨⟨hyex, hyey⟩, hyex⟩).trans (tangentCoordChange_self hyex)
  set B := tangentBall E y ρ with hB
  -- the slice points
  have hzball : ∀ v ∈ B, ((φ y, τ v) : E × E) ∈ ball z₀ a := by
    intro v hv
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    refine ⟨hya, ?_⟩
    have h1 := hyC v
    have h2 : @norm (TangentSpace 𝓘(ℝ, E) y) _ v < ρ := mem_tangentBall_iff_norm.mp hv
    calc ‖τ v‖ ≤ C * @norm (TangentSpace 𝓘(ℝ, E) y) _ v := h1
      _ < C * ρ := mul_lt_mul_of_pos_left h2 hC
      _ = a / 2 := by rw [hρ]; field_simp
      _ < a := by linarith
  have hzO : ∀ v ∈ B, ((φ y, τ v) : E × E) ∈ O := fun v hv ↦ (hball (hzball v hv)).1.2
  have hzH : ∀ v ∈ B, ((φ y, τ v) : E × E) ∈ H.source := fun v hv ↦ (hball (hzball v hv)).1.1
  have hΦy : ∀ v, Φ.symm (φ y, τ v) = ⟨y, v⟩ := hΦsymm y hys
  have hdom : ∀ v ∈ B, (⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M := fun v hv ↦ by
    have := (hzO v hv).2.1
    rwa [hΦy] at this
  have hexps : ∀ v ∈ B, expMap (E := E) y v ∈ (chartAt E x₀).source := fun v hv ↦ by
    have := (hzO v hv).2.2
    rw [mem_preimage, hΦy] at this
    exact this
  have hFz : ∀ v, F (φ y, τ v) = (φ y, φ (expMap (E := E) y v)) := fun v ↦ by
    show (φ y, φ (expT (Φ.symm (φ y, τ v)))) = _
    rw [hΦy]
  have hHsymm : ∀ v ∈ B, H.symm (φ y, φ (expMap (E := E) y v)) = (φ y, τ v) := fun v hv ↦ by
    rw [← hFz, ← hHF]; exact H.left_inv (hzH v hv)
  -- the inverse on the target
  set g : M → E × E := fun x ↦ (φ y, φ x) with hg
  have hgc : ContinuousOn g (chartAt E x₀).source :=
    continuousOn_const.prodMk ((continuousOn_extChartAt x₀).mono (by rw [extChartAt_source]))
  set U₁ := (chartAt E x₀).source ∩ g ⁻¹' H.target with hU₁
  have hU₁o : IsOpen U₁ := hgc.isOpen_inter_preimage (chartAt E x₀).open_source H.open_target
  set k : M → E := fun x ↦ σ (H.symm (g x)).2 with hk
  have hkc : ContinuousOn k U₁ :=
    σ.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
      (H.continuousOn_symm.comp (hgc.mono inter_subset_left) fun x hx ↦ hx.2))
  have hright : ∀ x ∈ U₁, k x ∈ B → (H.symm (g x)) = (φ y, τ (k x)) ∧
      expMap (E := E) y (k x) = x := by
    intro x hx hkx
    set z' := H.symm (g x) with hz'
    have hz'2 : z'.2 = τ (k x) := (hτσ _).symm
    have hHz' : H z' = g x := H.right_inv hx.2
    have hz'1 : z'.1 = φ y := by
      have := congrArg Prod.fst hHz'
      rw [hHF] at this
      exact this
    have hz'eq : z' = (φ y, τ (k x)) := Prod.ext hz'1 hz'2
    refine ⟨hz'eq, ?_⟩
    have h1 : F (φ y, τ (k x)) = g x := by rw [← hz'eq, ← hHF]; exact hHz'
    rw [hFz] at h1
    have h2 : φ (expMap (E := E) y (k x)) = φ x := congrArg Prod.snd h1
    refine (extChartAt 𝓘(ℝ, E) x₀).injOn ?_ ?_ h2
    · rw [extChartAt_source]; exact hexps _ hkx
    · rw [extChartAt_source]; exact hx.1
  let e : OpenPartialHomeomorph E M :=
    { toFun := fun v ↦ expMap (E := E) y v
      invFun := k
      source := B
      target := U₁ ∩ k ⁻¹' B
      map_source' := by
        intro v hv
        have hk : k (expMap (E := E) y v) = v := by
          simp only [hk, hg, hHsymm v hv, hστ]
        refine ⟨⟨hexps v hv, ?_⟩, by rw [mem_preimage, hk]; exact hv⟩
        show (φ y, φ (expMap (E := E) y v)) ∈ H.target
        rw [← hFz, ← hHF]
        exact H.map_source (hzH v hv)
      map_target' := fun x hx ↦ hx.2
      left_inv' := by
        intro v hv
        simp only [hk, hg, hHsymm v hv, hστ]
      right_inv' := fun x hx ↦ (hright x hx.1 hx.2).2
      open_source := isOpen_tangentBall y ρ
      open_target := hkc.isOpen_inter_preimage hU₁o (isOpen_tangentBall y ρ)
      continuousOn_toFun := (contMDiffOn_expMap_fiber (E := E) y).continuousOn.mono
        fun v hv ↦ hdom v hv
      continuousOn_invFun := hkc.mono inter_subset_left }
  have he_apply : ∀ v, e v = expMap (E := E) y v := fun v ↦ rfl
  have h0B : (0 : E) ∈ B := zero_mem_tangentBall y (by positivity)
  refine ⟨e, ⟨rfl, ?_, fun v hv ↦ hdom v hv, fun v _ ↦ rfl, ?_, ?_⟩⟩
  · have := e.map_source (x := 0) h0B
    have h0 : expMap (E := E) y (0 : E) = y := expMap_zero y
    rwa [he_apply, h0] at this
  · exact (contMDiffOn_expMap_fiber (E := E) y).mono fun v hv ↦ hdom v hv
  · intro x hx
    obtain ⟨hz'eq, -⟩ := hright x hx.1 hx.2
    have hz'W := (hball (hzball (k x) hx.2)).2
    obtain ⟨L, hL⟩ := hz'W
    have hgx : g x ∈ H.target := hx.1.2
    have hdiff : HasFDerivAt H ((L : (E × E) ≃L[ℝ] (E × E)) : (E × E) →L[ℝ] (E × E))
        (H.symm (g x)) := by
      rw [hL, hz'eq]
      exact ((hFs _ (hzO _ hx.2)).differentiableAt (by simp)).hasFDerivAt
    have hsymm : ContDiffAt ℝ ∞ H.symm (g x) :=
      H.contDiffAt_symm hgx hdiff (by rw [hz'eq]; exact hFs _ (hzO _ hx.2))
    have hpair : ContDiffAt ℝ ∞ (fun u : E ↦ ((φ y, u) : E × E)) (φ x) :=
      contDiffAt_const.prodMk contDiffAt_id
    have hu : ContDiffAt ℝ ∞ (fun u : E ↦ σ (H.symm (φ y, u)).2) (φ x) :=
      σ.contDiff.contDiffAt.comp _ (contDiffAt_snd.comp _ (hsymm.comp (φ x) hpair))
    have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ x := contMDiffAt_extChartAt' hx.1.1
    exact ((contMDiffAt_iff_contDiffAt.mpr hu).comp x hchart).contMDiffWithinAt

end IntermediateCurvature
