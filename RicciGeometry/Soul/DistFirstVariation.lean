module

public import RicciGeometry.Soul.ClosestPoint
public import RicciGeometry.Soul.PropagationAux
public import IntermediateCurvature.Analysis.LaplacianComparison

/-!
# Upper Dini bound for the distance to a set

Lecture notes, p. 79, step (4) of the sketch of Theorem 13.1.

`dist_upperDini`: let `γ` be differentiable at `0` with `γ 0 ∉ S` and velocity `v`, and let
`u` be a unit vector at `γ 0` whose geodesic of length `d_S(γ 0)` ends in `S`. Then the upper Dini
derivative of `t ↦ d_S(γ t)` at `0⁺` is at most `-⟪v, u⟫`.

The endpoint of the minimal segment is never differentiated at (it may be conjugate). Instead
`q = c(t₀)`, `t₀ = d_S/2`, is an interior point of the segment, `exp_q` is a local diffeomorphism at
`v₀ = -t₀ c'(t₀)` (`injective_dExp_reverse`), and with a local inverse `V` one has
`d_S(y) ≤ ‖V y‖ + d_S(γ 0) - t₀` near `γ 0`, with equality at `γ 0`; Gauss' lemma gives
`(‖V ∘ γ‖)'(0) = -⟪v, u⟫`.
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
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Upper Dini bound for `d_S`** (first variation, p. 79 step (4)). If `γ` has velocity `v` at
`0`, `γ 0 ∉ S`, `u` is a unit vector at `γ 0` with `geodesic (γ 0) u d_S(γ 0) ∈ S`, then for every
`ε > 0` the difference quotient of `t ↦ d_S(γ t)` at `0⁺` is eventually at most `-⟪v, u⟫ + ε`
(i.e. `limsup_{t↓0} (d_S(γ t) - d_S(γ 0))/t ≤ -⟪v, u⟫`). -/
theorem dist_upperDini {S : Set M} {γ : ℝ → M}
    {v u : TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)}
    (hx : γ 0 ∉ S)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ u = 1)
    (hS : geodesic (γ 0) u (Metric.infEDist (γ 0) S).toReal ∈ S) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((Metric.infEDist (γ t) S).toReal - (Metric.infEDist (γ 0) S).toReal) / t ≤
        -(@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ v u) + ε := by
  intro ε hε
  set u' : 𝔼 n := u with hu'def
  set ℓ : ℝ := (Metric.infEDist (γ 0) S).toReal with hℓdef
  have hℓ0 : 0 < ℓ := by
    rcases ENNReal.toReal_nonneg.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx
      have h' : ℓ = 0 := h.symm
      have h'' := hS
      rw [h', geodesic_zero] at h''
      exact h''
  set z : M := geodesic (γ 0) u' ℓ with hzdef
  have hz : expMap (E := 𝔼 n) (γ 0) (ℓ • u' : 𝔼 n) = z := expMap_smul_eq (E := 𝔼 n) _ _ _
  have hzn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ (ℓ • u' : 𝔼 n) = ℓ := by
    rw [tnorm_smul, hu, mul_one, abs_of_pos hℓ0]
  have hedz : edist (γ 0) z ≤ ENNReal.ofReal ℓ := by
    have := edist_expMap_le (E := 𝔼 n) (γ 0) (ℓ • u' : 𝔼 n)
    rwa [hz, hzn] at this
  have hinf : Metric.infEDist (γ 0) S = ENNReal.ofReal ℓ :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Metric.infEDist_le_edist_of_mem hS).trans hedz))).symm
  have hseg : (ℓ • u' : 𝔼 n) ∈ segDom (𝔼 n) (γ 0) := by
    show edist (γ 0) (expMap (E := 𝔼 n) (γ 0) (ℓ • u' : 𝔼 n)) = ENNReal.ofReal _
    rw [hz, hzn]
    refine le_antisymm hedz ?_
    rw [← hinf]
    exact Metric.infEDist_le_edist_of_mem hS
  have hu0 : u' ≠ 0 := by
    intro h
    have h0 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ u' = 0 := by rw [h]; exact norm_zero
    exact zero_ne_one (h0.symm.trans hu)
  have hnpos : 0 < n := by
    have : Nontrivial (𝔼 n) := ⟨⟨u, 0, hu0⟩⟩
    have := Module.finrank_pos (R := ℝ) (M := 𝔼 n)
    rwa [finrank_euclideanSpace_fin] at this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℝ (𝔼 n) = m + 1 :=
    ⟨n - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
  set t₀ : ℝ := ℓ / 2 with ht₀def
  have ht₀ : t₀ ∈ Ioo 0 ℓ := ⟨by rw [ht₀def]; positivity, by rw [ht₀def]; linarith⟩
  obtain ⟨hθ, hxq, hsegq, hdist⟩ := reverse_facts (E := 𝔼 n) hu hseg ht₀
  have hinj := injective_dExp_reverse (E := 𝔼 n) hm hu hseg ht₀
  have hrad := dExp_reverse_radial (n := n) (M := M) (γ 0) u' t₀
  set q : M := (geodesicFlow (⟨γ 0, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).1 with hq
  set θ : 𝔼 n := -(geodesicFlow (⟨γ 0, u⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).2 with hθdef
  rw [hz] at hdist
  have hqS : Metric.infEDist q S ≤ ENNReal.ofReal (ℓ - t₀) :=
    (Metric.infEDist_le_edist_of_mem hS).trans hdist.le
  have hnv₀ : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (t₀ • θ : 𝔼 n) = t₀ := by
    rw [tnorm_smul, hθ, mul_one, abs_of_pos ht₀.1]
  obtain ⟨V, hVs, hVv, hVr, -⟩ := exists_expMap_localInverse (E := 𝔼 n) hinj
  rw [hxq] at hVs hVv hVr
  -- the upper bound
  have hbound : ∀ᶠ t in 𝓝 (0 : ℝ), Metric.infEDist (γ t) S ≤
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ t)) + (ℓ - t₀)) := by
    filter_upwards [hγ.continuousAt.eventually hVr] with t ht
    calc Metric.infEDist (γ t) S ≤ edist (γ t) q + Metric.infEDist q S :=
          Metric.infEDist_le_edist_add_infEDist
      _ ≤ ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ t))) +
            ENNReal.ofReal (ℓ - t₀) := by
          refine add_le_add ?_ hqS
          rw [edist_comm]
          have := edist_expMap_le (E := 𝔼 n) q (V (γ t))
          rwa [ht] at this
      _ = _ := (ENNReal.ofReal_add (norm_nonneg _) (by linarith)).symm
  -- derivative of `t ↦ ‖V (γ t)‖`
  have hVd : HasMFDerivAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) V (γ 0)
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) V (γ 0)) :=
    (hVs.mdifferentiableAt (by simp)).hasMFDerivAt
  set D := mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) V (γ 0) with hDdef
  have hcomp := HasMFDerivAt.comp (0 : ℝ) hVd hγ
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℝ →L[ℝ] 𝔼 n, Lc = D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    ⟨_, rfl⟩
  have hA : HasFDerivAt (fun t ↦ V (γ t)) Lc 0 := by
    rw [hLc]; exact hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  set w : 𝔼 n := Lc 1 with hwdef
  obtain ⟨B, hB⟩ := exists_innerBilin (n := n) q
  have hg := B.hasFDerivAt_of_bilinear hA hA
  have hgd := hg.hasDerivAt
  have hBn : ∀ a : 𝔼 n, B a a = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ a ^ 2 := fun a ↦ by
    rw [hB]; exact @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ _ a
  have hBc : ∀ a b : 𝔼 n, B a b = B b a := fun a b ↦ by
    rw [hB, hB]; exact real_inner_comm _ _
  have hVγ0 : V (γ 0) = (t₀ • θ : 𝔼 n) := hVv
  have hg0 : B (V (γ 0)) (V (γ 0)) = t₀ ^ 2 := by rw [hBn, hVγ0, hnv₀]
  have hgv : HasDerivAt (fun t ↦ B (V (γ t)) (V (γ t)))
      (2 * B (t₀ • θ : 𝔼 n) w) 0 := by
    refine hgd.congr_deriv ?_
    simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, hVγ0]
    rw [hBc w (t₀ • θ : 𝔼 n)]
    ring
  have hf : HasDerivAt (fun t ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ t)))
      ((2 * B (t₀ • θ : 𝔼 n) w) / (2 * t₀)) 0 := by
    have h1 := hgv.sqrt (by rw [hg0]; positivity)
    have h2 : Real.sqrt (B (V (γ 0)) (V (γ 0))) = t₀ := by
      rw [hg0]; exact Real.sqrt_sq ht₀.1.le
    rw [h2] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    show _ = Real.sqrt (B (V (γ t)) (V (γ t)))
    rw [hBn]
    exact (Real.sqrt_sq (tnorm_nonneg q _)).symm
  -- Gauss' lemma
  have hexp := hasMFDerivAt_expMap_fiber (E := 𝔼 n)
    (mem_expDomain_of_completeSpace (E := 𝔼 n) q (V (γ 0)))
  have hc2 := HasMFDerivAt.comp (γ 0) hexp hVd
  have hc3 : HasMFDerivAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (id : M → M) (γ 0) _ :=
    hc2.congr_of_eventuallyEq (hVr.mono fun y hy ↦ hy.symm)
  have hL : (dExp q (t₀ • θ : 𝔼 n)).comp D = ContinuousLinearMap.id ℝ _ := by
    rw [← hVγ0]
    have := hc3.mfderiv
    rw [mfderiv_id] at this
    exact this.symm
  have hdw : dExp q (t₀ • θ : 𝔼 n) w = v := by
    have h1 := DFunLike.congr_fun hL ((1 : ℝ →L[ℝ] ℝ).smulRight v 1)
    have h2 : w = D ((1 : ℝ →L[ℝ] ℝ).smulRight v 1) := by rw [hwdef, hLc]; rfl
    rw [h2]
    refine h1.trans ?_
    simp
    exact rfl
  have hgauss := inner_dExp_gauss (mem_expDomain_of_completeSpace (E := 𝔼 n) q (t₀ • θ : 𝔼 n)) w
  have hin : ∀ a b : 𝔼 n,
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) q (t₀ • θ : 𝔼 n))) _ a b =
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ a b := fun a b ↦
    congrArg (fun p : M ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ a b) hxq
  have hg2 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ (-(t₀ • u') : 𝔼 n) v =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (t₀ • θ : 𝔼 n) w :=
    (congrArg₂ (fun a b : 𝔼 n ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ a b) hrad hdw).symm.trans
      ((hin _ _).symm.trans hgauss)
  have e2 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ (-(t₀ • u') : 𝔼 n) v =
      -(t₀ * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ v u) :=
    (@inner_neg_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ _ _ (t₀ • u' : 𝔼 n) v).trans
      (congrArg Neg.neg
        ((@real_inner_smul_left (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ _ u' v t₀).trans
          (congrArg (fun r : ℝ ↦ t₀ * r) (real_inner_comm _ _))))
  have hBa : B (t₀ • θ : 𝔼 n) w =
      -(t₀ * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ v u) := by
    rw [hB]
    exact hg2.symm.trans e2
  have hval : (2 * B (t₀ • θ : 𝔼 n) w) / (2 * t₀) =
      -(@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (γ 0)) _ v u) := by
    have ht0' : t₀ ≠ 0 := ht₀.1.ne'
    rw [hBa]
    field_simp
  rw [hval] at hf
  -- conclusion
  have hslope := (hf.tendsto_slope).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hlt := hslope.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [hlt, self_mem_nhdsWithin,
    nhdsWithin_le_nhds hbound] with t ht ht0 htb
  have htpos : 0 < t := ht0
  have hfin : Metric.infEDist (γ t) S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htb
  have h1 : (Metric.infEDist (γ t) S).toReal ≤
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ t)) + (ℓ - t₀) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htb
    have h0 := tnorm_nonneg q (V (γ t))
    have h3 : t₀ < ℓ := ht₀.2
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hf0 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ 0)) = t₀ := by rw [hVγ0, hnv₀]
  have h2 : (Metric.infEDist (γ t) S).toReal - ℓ ≤
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ t)) - @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ 0)) := by
    rw [hf0]; linarith
  have h3 : slope (fun t ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ t))) 0 t =
      (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ t)) -
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ 0))) / t := by
    rw [slope_def_field, sub_zero]
  calc ((Metric.infEDist (γ t) S).toReal - ℓ) / t
      ≤ (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ t)) -
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (V (γ 0))) / t :=
        div_le_div_of_nonneg_right h2 htpos.le
    _ = slope _ 0 t := h3.symm
    _ ≤ _ := ht.le

end RicciGeometry
