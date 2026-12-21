module

public import IntermediateCurvature.Geometry.GeodesicReverse
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Non-conjugacy at the far end of a minimizing segment (reversal trick)

Let `sν ∈ segDom x` (`ν` unit) and `0 < t₀ < s`. Put `q = γ(t₀)` (`γ(τ) = exp_x(τν)`) and
`θ = -γ'(t₀)`, so `τ ↦ exp_q(τθ) = γ(t₀ - τ)` runs back to `x`. **`injective_dExp_reverse`**:
`D exp_q(t₀θ)` is injective, i.e. `x` is not conjugate to `q` along the reversed segment.

Proof (no Jacobi-ODE uniqueness): if `D exp_q(t₀θ)[a] = 0`, `a ≠ 0`, consider the smooth curve
`c₁(σ) = N Φ_{t₀}(q, θ + σa)` in `TM` (`Φ` the geodesic flow, `N` fibre negation). Its chart
derivative at `0` is `(0, b)`. The maps `Ψ_τ = π ∘ Φ_τ` are smooth, and
`Ψ_τ(c₁ σ) = exp_q((t₀ - τ)(θ + σa))`. Comparing with the fibre curve `c₂(σ) = c₁ 0 + σ b`
(same chart derivative) at `τ = t₀` gives `D exp_x(t₀ν)[b] = 0`, so `b = 0`
(`injective_dExp_of_segDom` at `x`); then `τ = t₀/2` gives `D exp_q((t₀/2)θ)[a] = 0`, a
contradiction (`injective_dExp_of_segDom` at `q`).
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

local notation "TM" => TangentBundle 𝓘(ℝ, E) M

/-- The time-`τ` geodesic flow is smooth on all of `TM` (complete `M`). -/
theorem contMDiff_geodesicFlow (τ : ℝ) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞ (fun ξ : TM ↦ geodesicFlow ξ τ) := by
  have h := contMDiffOn_geodesicFlow (E := E) (M := M) τ
  have hu : {q : TM | τ ∈ geodesicDomain q.1 q.2} = univ :=
    eq_univ_of_forall fun q ↦ mem_geodesicDomain_univ (E := E) q.1 q.2 τ
  rw [hu] at h
  exact contMDiffOn_univ.mp h

/-- `Ψ_τ = π ∘ Φ_τ` is smooth. -/
theorem contMDiff_geodesicFlow_proj (τ : ℝ) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (fun ξ : TM ↦ (geodesicFlow ξ τ).1) :=
  (contMDiff_proj (TangentSpace 𝓘(ℝ, E) : M → Type _)).comp (contMDiff_geodesicFlow τ)

omit [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M] in
/-- **Chain rule through `TM` in charts.** -/
lemma hasDerivAt_chart_comp_tangent {Ψ : TM → M} {ξ : TM}
    (hΨ : MDifferentiableAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) Ψ ξ) {c : ℝ → TM} (hc : ContinuousAt c 0)
    (hc0 : c 0 = ξ) {D : E × E}
    (hD : HasDerivAt (fun σ ↦ extChartAt 𝓘(ℝ, E).tangent ξ (c σ)) D 0) :
    HasDerivAt (fun σ ↦ extChartAt 𝓘(ℝ, E) (Ψ ξ) (Ψ (c σ)))
      (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ξ Ψ)
        (extChartAt 𝓘(ℝ, E).tangent ξ ξ) D) 0 := by
  have hrange : range (𝓘(ℝ, E).tangent : ModelProd E E → E × E) = univ := by
    rw [show (𝓘(ℝ, E).tangent : ModelWithCorners ℝ (E × E) (ModelProd E E)) = 𝓘(ℝ, E × E) from
      (modelWithCornersSelf_prod).symm]
    exact ModelWithCorners.range_eq_univ _
  have hW : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ξ Ψ)
      (extChartAt 𝓘(ℝ, E).tangent ξ ξ) := by
    have h := hΨ.differentiableWithinAt_writtenInExtChartAt
    rw [hrange] at h
    exact h.differentiableAt univ_mem
  have hD' : HasDerivAt (fun σ ↦ extChartAt 𝓘(ℝ, E).tangent ξ (c σ)) D 0 := hD
  have hcomp := hW.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hD' (by rw [hc0])
  refine hcomp.congr_of_eventuallyEq ?_
  have hsrc : ∀ᶠ σ in 𝓝 (0 : ℝ), c σ ∈ (extChartAt 𝓘(ℝ, E).tangent ξ).source := by
    refine hc.preimage_mem_nhds ?_
    rw [hc0]
    exact (isOpen_extChartAt_source ξ).mem_nhds (mem_extChartAt_source ξ)
  filter_upwards [hsrc] with σ hσ
  simp only [Function.comp_apply, writtenInExtChartAt]
  rw [(extChartAt 𝓘(ℝ, E).tangent ξ).left_inv hσ]

omit [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M] in
/-- `σ ↦ φ_{x₀}(exp_q(t(v + σa)))` has derivative the chart image of `D exp_q(tv)[ta]` at `0`. -/
lemma hasDerivAt_chart_expMap_line [T2Space M] {q x₀ : M} {v a : E} {t : ℝ}
    (hv : (⟨q, t • v⟩ : TM) ∈ expDomain E M)
    (hx : expMap (E := E) q (t • v : E) ∈ (chartAt E x₀).source) :
    HasDerivAt (fun σ : ℝ ↦ extChartAt 𝓘(ℝ, E) x₀ (expMap (E := E) q (t • (v + σ • a) : E)))
      (tangentCoordChange 𝓘(ℝ, E) (expMap (E := E) q (t • v : E)) x₀
        (expMap (E := E) q (t • v : E)) (dExp q (t • v : E) (t • a))) 0 := by
  have h := hasDerivAt_along_line (d := (t • a : E))
    (((contDiffAt_chart_expMap hv hx).differentiableAt (by simp)).hasFDerivAt)
  rw [fderiv_chart_expMap hv hx] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ ?_)
  simp only [smul_add, smul_comm t σ a]

/-- The reversed flow point `N Φ_{t₀}(q, v)`. -/
def revPt (q : M) (t₀ : ℝ) (v : E) : TM :=
  ⟨(geodesicFlow (⟨q, v⟩ : TM) t₀).1, (-1 : ℝ) • (geodesicFlow (⟨q, v⟩ : TM) t₀).2⟩

lemma revPt_fst (q : M) (t₀ : ℝ) (v : E) : (revPt q t₀ v).1 = geodesic q v t₀ := rfl

lemma geodesic_revPt (q : M) (t₀ : ℝ) (v : E) (τ : ℝ) :
    geodesic (revPt q t₀ v).1 (revPt q t₀ v).2 τ = geodesic q v (t₀ - τ) := by
  have h := geodesic_reverse (⟨q, v⟩ : TM) t₀ τ
  have hneg : ((-1 : ℝ) • (geodesicFlow (⟨q, v⟩ : TM) t₀).2 : E) =
      -(geodesicFlow (⟨q, v⟩ : TM) t₀).2 := neg_one_smul ℝ _
  show geodesic (geodesicFlow (⟨q, v⟩ : TM) t₀).1
    ((-1 : ℝ) • (geodesicFlow (⟨q, v⟩ : TM) t₀).2) τ = _
  rw [hneg]
  exact h

lemma tnorm_revPt (q : M) (t₀ : ℝ) (v : E) :
    @norm (TangentSpace 𝓘(ℝ, E) (revPt q t₀ v).1) _ (revPt q t₀ v).2 =
      @norm (TangentSpace 𝓘(ℝ, E) q) _ v := by
  have h1 := tnorm_smul (E := E) (revPt q t₀ v).1 (-1 : ℝ)
    ((geodesicFlow (⟨q, v⟩ : TM) t₀).2 : E)
  have h2 := tnorm_geodesicFlow (E := E) q v t₀
  rw [abs_neg, abs_one, one_mul] at h1
  exact h1.trans h2

/-- The smooth curve `σ ↦ N Φ_{t₀}(q, θ + σ a)` in `TM`. -/
theorem contMDiff_reverseCurve (q : M) (θ a : E) (t₀ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent ∞ (fun σ : ℝ ↦ revPt q t₀ (θ + σ • a)) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun σ : ℝ ↦ θ + σ • a) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have h3 := (contMDiff_geodesicFlow (E := E) (M := M) t₀).comp
    ((contMDiff_tangentBundle_mk (E := E) (M := M) q).comp h1)
  have h4 := (contMDiff_tangent_smul (E := E) (M := M)).comp
    (h3.prodMk (contMDiff_const (c := (-1 : ℝ))))
  exact h4

lemma expMap_smul_eq (p : M) (v : E) (t : ℝ) :
    expMap (E := E) p (t • v : E) = geodesic p v t :=
  expMap_smul (mem_geodesicDomain_univ (E := E) p v t)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M] in
/-- `exp` at the image point of the flow, chart image of the derivative: helper for the two
chain-rule comparisons. -/
lemma tangentCoordChange_eq_self_of_eq {z x₀ : M} (h : z = x₀) (v : E) :
    tangentCoordChange 𝓘(ℝ, E) z x₀ z v = v := by
  subst h
  exact tangentCoordChange_self (mem_extChartAt_source z)

/-- **Endpoint non-conjugacy along a reversed minimizing segment.** If `sν ∈ segDom x`
(`ν` unit) and `0 < t₀ < s`, then, with `q = γ(t₀)`, `θ = -γ'(t₀)` (`γ(τ) = exp_x(τν)`),
`D exp_q(t₀θ)` is injective. -/
theorem injective_dExp_reverse {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {x : M} {ν : E}
    (hν : @norm (TangentSpace 𝓘(ℝ, E) x) _ ν = 1) {s t₀ : ℝ} (hs : (s • ν : E) ∈ segDom E x)
    (ht₀ : t₀ ∈ Ioo 0 s) :
    Injective (dExp (E := E) (geodesicFlow (⟨x, ν⟩ : TM) t₀).1
      (t₀ • (-(geodesicFlow (⟨x, ν⟩ : TM) t₀).2) : E)) := by
  set q : M := (geodesicFlow (⟨x, ν⟩ : TM) t₀).1 with hq
  set θ : E := -(geodesicFlow (⟨x, ν⟩ : TM) t₀).2 with hθdef
  have hrev : ∀ τ, geodesic q θ τ = geodesic x ν (t₀ - τ) := fun τ ↦
    geodesic_reverse (⟨x, ν⟩ : TM) t₀ τ
  have hθ : @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1 := by
    have h1 := tnorm_geodesicFlow (E := E) x ν t₀
    have h2 : @norm (TangentSpace 𝓘(ℝ, E) q) _ (-(geodesicFlow (⟨x, ν⟩ : TM) t₀).2) =
        @norm (TangentSpace 𝓘(ℝ, E) q) _ (geodesicFlow (⟨x, ν⟩ : TM) t₀).2 := norm_neg _
    exact h2.trans (h1.trans hν)
  have hxq : expMap (E := E) q (t₀ • θ : E) = x := by
    rw [expMap_smul_eq, hrev, sub_self]
    exact geodesic_zero _ _
  have hqexp : q = expMap (E := E) x (t₀ • ν : E) := (expMap_smul_eq x ν t₀).symm
  have hsegq : (t₀ • θ : E) ∈ segDom E q := by
    show edist q (expMap (E := E) q (t₀ • θ : E)) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) q) _ (t₀ • θ : E))
    rw [hxq, tnorm_unit_smul q hθ ht₀.1.le, hqexp]
    have h := edist_expMap_smul_of_mem_segDom hν hs (a := t₀) (b := 0) ⟨ht₀.1.le, ht₀.2.le⟩
      ⟨le_rfl, (ht₀.1.trans ht₀.2).le⟩
    rw [expMap_zero_smul, sub_zero, abs_of_pos ht₀.1] at h
    exact h
  have hinjq := injective_dExp_of_segDom hdim hθ hsegq (t := t₀ / 2)
    ⟨half_pos ht₀.1, half_lt_self ht₀.1⟩
  refine (injective_iff_map_eq_zero (dExp q (t₀ • θ : E))).mpr fun (a : E) ha ↦ ?_
  by_contra ha0
  -- the reversed curve in `TM`
  set c₁ : ℝ → TM := fun σ ↦ revPt q t₀ (θ + σ • a) with hc₁
  have hc₁s : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent ∞ c₁ := contMDiff_reverseCurve q θ a t₀
  have hc₁c : ContinuousAt c₁ 0 := hc₁s.continuous.continuousAt
  set ξ₁ : TM := revPt q t₀ θ with hξ₁
  have hc₁0 : c₁ 0 = ξ₁ := by
    show revPt q t₀ (θ + (0 : ℝ) • a) = revPt q t₀ θ
    rw [zero_smul, add_zero]
  obtain ⟨ν₁, hν₁def⟩ : ∃ v : E, v = ξ₁.2 := ⟨_, rfl⟩
  have hξ₁eta : ξ₁ = (⟨ξ₁.1, ν₁⟩ : TM) := by rw [hν₁def]
  have hgeo₁ : ∀ τ, geodesic (E := E) ξ₁.1 ν₁ τ = geodesic x ν τ := fun τ ↦ by
    rw [hν₁def, hξ₁, geodesic_revPt, hrev]
    congr 1
    ring
  have hξ₁x : ξ₁.1 = x :=
    ((geodesic_zero (E := E) ξ₁.1 ν₁).symm.trans (hgeo₁ 0)).trans (geodesic_zero (E := E) x ν)
  have hν₁ : @norm (TangentSpace 𝓘(ℝ, E) ξ₁.1) _ ν₁ = 1 := by
    rw [hν₁def, hξ₁, tnorm_revPt]; exact hθ
  have hseg₁ : (s • ν₁ : E) ∈ segDom E ξ₁.1 := by
    have hs0 : 0 ≤ s := (ht₀.1.trans ht₀.2).le
    show edist ξ₁.1 (expMap (E := E) ξ₁.1 (s • ν₁ : E)) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) ξ₁.1) _ (s • ν₁ : E))
    rw [tnorm_unit_smul ξ₁.1 hν₁ hs0, expMap_smul_eq, hgeo₁, ← expMap_smul_eq, hξ₁x, hs,
      tnorm_unit_smul x hν hs0]
  have hinjx := injective_dExp_of_segDom hdim hν₁ hseg₁ ht₀
  -- the chart derivative of `c₁`
  set κ := extChartAt 𝓘(ℝ, E).tangent ξ₁ with hκ
  have hdiff : DifferentiableAt ℝ (fun σ ↦ κ (c₁ σ)) 0 := by
    have h := ((hc₁s 0).mdifferentiableAt (by simp)).differentiableWithinAt_writtenInExtChartAt
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, hc₁0] at h
    exact h.differentiableAt univ_mem
  set D := deriv (fun σ ↦ κ (c₁ σ)) 0 with hDdef
  have hD : HasDerivAt (fun σ ↦ κ (c₁ σ)) D 0 := hdiff.hasDerivAt
  have hξ₁q : expMap (E := E) q (t₀ • θ : E) = ξ₁.1 := hxq.trans hξ₁x.symm
  have hza : dExp q (t₀ • θ : E) (t₀ • a) = 0 :=
    ((dExp q (t₀ • θ : E)).map_smul t₀ a).trans
      ((congrArg (fun z ↦ t₀ • z) ha).trans (smul_zero t₀))
  have hD1 : D.1 = 0 := by
    have h1 : HasDerivAt (fun σ ↦ (κ (c₁ σ)).1) D.1 0 :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt 0 hD
    have hx' : expMap (E := E) q (t₀ • θ : E) ∈ (chartAt E ξ₁.1).source := by
      rw [hξ₁q]; exact mem_chart_source E _
    have h := hasDerivAt_chart_expMap_line (a := a) (mem_expDomain_of_completeSpace q (t₀ • θ))
      hx'
    rw [hza] at h
    refine h1.unique ((h.congr_deriv (map_zero _)).congr_of_eventuallyEq
      (Eventually.of_forall fun σ ↦ ?_))
    show (κ (c₁ σ)).1 = extChartAt 𝓘(ℝ, E) ξ₁.1 (expMap (E := E) q (t₀ • (θ + σ • a) : E))
    rw [hκ, extChartAt_tangent_apply]
    show extChartAt 𝓘(ℝ, E) ξ₁.1 (revPt q t₀ (θ + σ • a)).1 = _
    exact congrArg _ (expMap_smul_eq (E := E) q (θ + σ • a) t₀).symm
  -- the fibre curve `c₂`
  set c₂ : ℝ → TM := fun σ ↦ ⟨ξ₁.1, ν₁ + σ • D.2⟩ with hc₂
  have hc₂c : ContinuousAt c₂ 0 :=
    ((contMDiff_tangentBundle_mk (E := E) (M := M) ξ₁.1).continuous.comp
      (by fun_prop : Continuous fun σ : ℝ ↦ (ν₁ + σ • D.2 : E))).continuousAt
  have hc₂0 : c₂ 0 = ξ₁ := by
    show (⟨ξ₁.1, ν₁ + (0 : ℝ) • D.2⟩ : TM) = ξ₁
    rw [zero_smul, add_zero, ← hξ₁eta]
  have hD₂ : HasDerivAt (fun σ ↦ κ (c₂ σ)) D 0 := by
    have h := HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (extChartAt 𝓘(ℝ, E) ξ₁.1 ξ₁.1))
      (((hasDerivAt_id' (0 : ℝ)).smul_const D.2).const_add ν₁)
    refine (HasDerivAt.congr_deriv h (Prod.ext (by simp [hD1]) (one_smul ℝ _))).congr_of_eventuallyEq
      (Eventually.of_forall fun σ ↦ ?_)
    show κ (c₂ σ) = (extChartAt 𝓘(ℝ, E) ξ₁.1 ξ₁.1, ν₁ + σ • D.2)
    rw [hκ, extChartAt_tangent_apply]
    exact Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source _))
  -- comparison at `τ = t₀`
  have hΨ := ((contMDiff_geodesicFlow_proj (E := E) (M := M) t₀) ξ₁).mdifferentiableAt
    (by simp)
  have L1 := hasDerivAt_chart_comp_tangent hΨ hc₁c hc₁0 hD
  have L2 := hasDerivAt_chart_comp_tangent hΨ hc₂c hc₂0 hD₂
  have hΨξ : expMap (E := E) ξ₁.1 (t₀ • ν₁ : E) = (geodesicFlow ξ₁ t₀).1 := by
    rw [expMap_smul_eq]
    show geodesic (E := E) ξ₁.1 ν₁ t₀ = geodesic ξ₁.1 ξ₁.2 t₀
    rw [hν₁def]
  have hconst : (fun σ ↦ extChartAt 𝓘(ℝ, E) (geodesicFlow ξ₁ t₀).1
      (geodesicFlow (c₁ σ) t₀).1) = fun _ ↦ extChartAt 𝓘(ℝ, E) (geodesicFlow ξ₁ t₀).1 q := by
    funext σ
    show extChartAt 𝓘(ℝ, E) _ (geodesic (revPt q t₀ (θ + σ • a)).1
      (revPt q t₀ (θ + σ • a)).2 t₀) = _
    rw [geodesic_revPt, sub_self]
    exact congrArg _ (geodesic_zero (E := E) q _)
  rw [hconst] at L1
  have hLD := L1.unique (hasDerivAt_const _ _)
  have hx2 : expMap (E := E) ξ₁.1 (t₀ • ν₁ : E) ∈ (chartAt E (geodesicFlow ξ₁ t₀).1).source := by
    rw [hΨξ]; exact mem_chart_source E _
  have h3 := hasDerivAt_chart_expMap_line (a := D.2)
    (mem_expDomain_of_completeSpace ξ₁.1 (t₀ • ν₁)) hx2
  have h4 := L2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by
    show extChartAt 𝓘(ℝ, E) _ (geodesic (E := E) ξ₁.1 (ν₁ + σ • D.2) t₀) = _
    exact congrArg _ (expMap_smul_eq (E := E) ξ₁.1 (ν₁ + σ • D.2) t₀).symm))
  rw [hLD] at h4
  have hD2 : D.2 = 0 := by
    have h4' := (h4.trans (tangentCoordChange_eq_self_of_eq (E := E) hΨξ _)).trans
      ((dExp ξ₁.1 (t₀ • ν₁ : E)).map_smul t₀ D.2)
    have h6 := (smul_eq_zero.mp h4'.symm).resolve_left ht₀.1.ne'
    exact hinjx (h6.trans (map_zero _).symm)
  have hD0 : D = 0 := Prod.ext hD1 hD2
  -- comparison at `τ = t₀ / 2`
  have hΨ' := ((contMDiff_geodesicFlow_proj (E := E) (M := M) (t₀ / 2)) ξ₁).mdifferentiableAt
    (by simp)
  have L3 := hasDerivAt_chart_comp_tangent hΨ' hc₁c hc₁0 hD
  rw [hD0, map_zero] at L3
  have hΨ'ξ : expMap (E := E) q ((t₀ / 2) • θ : E) = (geodesicFlow ξ₁ (t₀ / 2)).1 := by
    show _ = geodesic (revPt q t₀ θ).1 (revPt q t₀ θ).2 (t₀ / 2)
    rw [geodesic_revPt, show t₀ - t₀ / 2 = t₀ / 2 by ring]
    exact expMap_smul_eq (E := E) q θ (t₀ / 2)
  have hx3 : expMap (E := E) q ((t₀ / 2) • θ : E) ∈
      (chartAt E (geodesicFlow ξ₁ (t₀ / 2)).1).source := by
    rw [hΨ'ξ]; exact mem_chart_source E _
  have h6 := hasDerivAt_chart_expMap_line (a := a)
    (mem_expDomain_of_completeSpace q ((t₀ / 2) • θ)) hx3
  have h7 := L3.unique (h6.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by
    show extChartAt 𝓘(ℝ, E) _ (geodesic (revPt q t₀ (θ + σ • a)).1
      (revPt q t₀ (θ + σ • a)).2 (t₀ / 2)) = _
    rw [geodesic_revPt, show t₀ - t₀ / 2 = t₀ / 2 by ring]
    exact congrArg _ (expMap_smul_eq (E := E) q (θ + σ • a) (t₀ / 2)).symm))
  have h7' := (h7.trans (tangentCoordChange_eq_self_of_eq (E := E) hΨ'ξ _)).trans
    ((dExp q ((t₀ / 2) • θ : E)).map_smul (t₀ / 2) a)
  have h8 := (smul_eq_zero.mp h7'.symm).resolve_left (half_pos ht₀.1).ne'
  exact ha0 (hinjq (h8.trans (map_zero _).symm))

end IntermediateCurvature
