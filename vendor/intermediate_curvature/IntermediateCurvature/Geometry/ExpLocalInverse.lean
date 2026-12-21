module

public import IntermediateCurvature.Geometry.GeodesicReverse

/-!
# A smooth local inverse of `exp_q` at a nondegenerate point

**`exists_expMap_localInverse`**: if `D exp_q(w)` is injective (complete `M`), there is
`V : M → T_qM`, smooth at `x = exp_q w`, with `V x = w`, `exp_q (V y) = y` for `y` near `x`
and `V (exp_q v) = v` for `v` near `w` (inverse function theorem in the chart at `x`).

**`edist_le_norm_localInverse`**: for such `V`, `d(q, y) ≤ ‖V y‖_q` near `x` (length of the
radial geodesic).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

/-- **Smooth local inverse of `exp_q`** at a point where `D exp_q` is injective. -/
theorem exists_expMap_localInverse {q : M} {w : E} (hw : Injective (dExp q w)) :
    ∃ V : M → E, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ V (expMap (E := E) q w) ∧
      V (expMap (E := E) q w) = w ∧
      (∀ᶠ y in 𝓝 (expMap (E := E) q w), expMap (E := E) q (V y) = y) ∧
      ∀ᶠ v in 𝓝 w, V (expMap (E := E) q v) = v := by
  set x := expMap (E := E) q w with hx
  set F : E → E := fun v ↦ extChartAt 𝓘(ℝ, E) x (expMap (E := E) q v) with hFdef
  have hdom := mem_expDomain_of_completeSpace (E := E) q w
  have hF : ContDiffAt ℝ ∞ F w := contDiffAt_chart_expMap hdom (mem_chart_source E x)
  set L : E →L[ℝ] E := fderiv ℝ F w with hLdef
  have hLv : ∀ v, L v = dExp q w v := fun v ↦ by
    rw [hLdef, hFdef, fderiv_chart_expMap hdom (mem_chart_source E x)]
    exact tangentCoordChange_self (mem_extChartAt_source x)
  have hLinj : Injective L := fun u v huv ↦ hw (by rw [← hLv, ← hLv]; exact huv)
  have hLsurj : Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : E →ₗ[ℝ] E))).mp hLinj
  set f' : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLinj) (LinearMap.range_eq_top.mpr hLsurj) with hf'
  have hf'L : (f' : E →L[ℝ] E) = L := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hFd : HasFDerivAt F (f' : E →L[ℝ] E) w := by
    rw [hf'L]; exact (hF.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hF.hasStrictFDerivAt hFd hn
  set G : E → E := hF.localInverse hFd hn with hG
  have hGs : G = hs.localInverse F f' w := rfl
  have hFw : F w = extChartAt 𝓘(ℝ, E) x x := rfl
  have hGc : ContDiffAt ℝ ∞ G (extChartAt 𝓘(ℝ, E) x x) := by
    rw [← hFw]; exact hF.to_localInverse hFd hn
  refine ⟨fun y ↦ G (extChartAt 𝓘(ℝ, E) x y), ?_, ?_, ?_, ?_⟩
  · exact hGc.contMDiffAt.comp x (contMDiffAt_extChartAt (n := ∞))
  · show G (extChartAt 𝓘(ℝ, E) x x) = w
    rw [← hFw]; exact hF.localInverse_apply_image hFd hn
  · have hcV : ContinuousAt (fun y ↦ G (extChartAt 𝓘(ℝ, E) x y)) x :=
      hGc.continuousAt.comp (continuousAt_extChartAt x)
    have hGx : G (extChartAt 𝓘(ℝ, E) x x) = w := by
      rw [← hFw]; exact hF.localInverse_apply_image hFd hn
    have hexp : ContinuousAt (fun y ↦ expMap (E := E) q (G (extChartAt 𝓘(ℝ, E) x y))) x := by
      have hc : ContinuousAt (fun v : E ↦ expMap (E := E) q v)
          (G (extChartAt 𝓘(ℝ, E) x x)) := (continuous_expMap_fiber q).continuousAt
      exact ContinuousAt.comp (g := fun v : E ↦ expMap (E := E) q v)
        (f := fun y ↦ G (extChartAt 𝓘(ℝ, E) x y)) (x := x) hc hcV
    have h1 : ∀ᶠ y in 𝓝 x, expMap (E := E) q (G (extChartAt 𝓘(ℝ, E) x y)) ∈
        (extChartAt 𝓘(ℝ, E) x).source := by
      refine hexp.preimage_mem_nhds ?_
      rw [hGx]
      exact (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
    have h2 : ∀ᶠ y in 𝓝 x, F (G (extChartAt 𝓘(ℝ, E) x y)) = extChartAt 𝓘(ℝ, E) x y := by
      have h := hs.eventually_right_inverse
      rw [← hGs, hFw] at h
      exact (continuousAt_extChartAt x).eventually h
    have h3 : ∀ᶠ y in 𝓝 x, y ∈ (extChartAt 𝓘(ℝ, E) x).source :=
      (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    have := congrArg (extChartAt 𝓘(ℝ, E) x).symm hy2
    rwa [hFdef, (extChartAt 𝓘(ℝ, E) x).left_inv hy1, (extChartAt 𝓘(ℝ, E) x).left_inv hy3]
      at this
  · have h := hs.eventually_left_inverse
    rw [← hGs] at h
    exact h

/-- `d(q, exp_q v) ≤ ‖v‖_q`, in `ℝ`. -/
theorem edist_expMap_toReal_le (q : M) (v : E) :
    (edist q (expMap (E := E) q v)).toReal ≤ @norm (TangentSpace 𝓘(ℝ, E) q) _ v := by
  have h := riemannianEDist_expMap_le (mem_expDomain_of_completeSpace (E := E) q v)
  rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) q (expMap (E := E) q v)] at h
  exact ENNReal.toReal_le_of_le_ofReal (tnorm_nonneg q v) h

end IntermediateCurvature
