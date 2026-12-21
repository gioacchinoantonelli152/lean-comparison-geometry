module

public import RicciGeometry.Splitting.CGPythagoras
public import IntermediateCurvature.Geometry.ExpLocalInverse
public import IntermediateCurvature.Geometry.SegmentDomain
public import IntermediateCurvature.Geometry.HopfRinowRiemannian

/-!
# Lemma 5.2: a distance-preserving smooth map has isometric differential (Aux)

On a complete connected
Riemannian manifold, small vectors lie in the segment domain (`cgSmall_mem_segDom`), and a smooth
map `F` with `edist (F x) (F y) = edist x y` satisfies `|dF_x v| = |v|` (`cgNorm_mfderiv_of_edist`),
by comparing `d(x, exp_x(s v))/s` with `d(F x, F(exp_x(s v)))/s` through a local inverse of the
exponential map at `F x`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- Small vectors (in the Riemannian norm) lie in the segment domain, together with a local
inverse of `exp_q` at `0`. -/
theorem cgLocalChart (q : M) :
    ∃ (V : M → 𝔼 n) (r : ℝ), 0 < r ∧ ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ V q ∧ V q = 0 ∧
      (∀ᶠ y in 𝓝 q, expMap (E := 𝔼 n) q (V y) = y) ∧
      (∀ᶠ θ in 𝓝 (0 : 𝔼 n), V (expMap (E := 𝔼 n) q θ) = θ) ∧
      ∀ θ : 𝔼 n, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ θ < r → θ ∈ segDom (𝔼 n) q := by
  have hinj : Injective (dExp (E := 𝔼 n) q 0) := by
    rw [show dExp (E := 𝔼 n) q 0 = ContinuousLinearMap.id ℝ (𝔼 n) from mfderiv_expMap_zero q]
    exact fun a b h ↦ h
  obtain ⟨V, hVs, hV0, hVr, hVl⟩ := exists_expMap_localInverse (E := 𝔼 n) hinj
  have e0 : expMap (E := 𝔼 n) q (0 : 𝔼 n) = q := expMap_zero q
  rw [e0] at hVs hV0 hVr
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hVl
  refine ⟨V, ρ, hρ, hVs, hV0, hVr, hVl, fun θ hθ ↦ ?_⟩
  have hsm : ∀ X : 𝔼 n, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ X ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ θ →
      X ∈ ball (0 : TangentSpace 𝓘(ℝ, 𝔼 n) q) ρ := fun X hX ↦
    (mem_ball_zero_iff (E := TangentSpace 𝓘(ℝ, 𝔼 n) q)).2 (hX.trans_lt hθ)
  obtain ⟨θ', hseg, hexp⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) q (expMap (E := 𝔼 n) q θ)
  have hle : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ θ' ≤ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ θ := by
    have h1 : edist q (expMap (E := 𝔼 n) q θ') = ENNReal.ofReal
        (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ θ') := hseg
    have h2 := edist_expMap_le (E := 𝔼 n) q θ
    rw [← hexp, h1] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (tnorm_nonneg q θ)).1 h2
  have hθ1 : V (expMap (E := 𝔼 n) q θ) = θ := hball θ (hsm θ le_rfl)
  have hθ2 : V (expMap (E := 𝔼 n) q θ') = θ' := hball θ' (hsm θ' hle)
  rw [hexp, hθ1] at hθ2
  rw [hθ2]
  exact hseg


section Derivative

variable {F : M → M} (hF : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ F)

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] in
include hF in
/-- The curve `s ↦ V (F (exp_x (s v)))`, `V` a local inverse of `exp_{F x}`, has derivative
`dF_x v` at `0`. -/
theorem cgHasDerivAt_localInverse {V : M → 𝔼 n} (x : M) (v : 𝔼 n)
    (hVs : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ V (F x))
    (hVl : ∀ᶠ θ in 𝓝 (0 : 𝔼 n), V (expMap (E := 𝔼 n) (F x) θ) = θ) :
    HasDerivAt (fun s : ℝ ↦ V (F (expMap (E := 𝔼 n) x (s • v : 𝔼 n))))
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F x v : 𝔼 n) 0 := by
  have e0 : ∀ p : M, expMap (E := 𝔼 n) p (0 : 𝔼 n) = p := fun p ↦ expMap_zero p
  have hexp : ∀ p : M, HasMFDerivAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n)
      (fun θ : 𝔼 n ↦ expMap (E := 𝔼 n) p θ) 0 (ContinuousLinearMap.id ℝ (𝔼 n)) :=
    fun p ↦ hasMFDerivAt_expMap_zero p
  have hFd : ∀ y, MDiffAt F y := fun y ↦ (hF y).mdifferentiableAt (by simp)
  have hVd : ∀ y, y = F x → MDiffAt V y := by
    rintro y rfl; exact hVs.mdifferentiableAt (by simp)
  have key1 : ∀ y, y = x → (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F y : (𝔼 n) →L[ℝ] (𝔼 n)) =
      mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F x := by
    rintro y rfl; rfl
  have key2 : ∀ y, y = expMap (E := 𝔼 n) (F x) 0 →
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) V y : (𝔼 n) →L[ℝ] (𝔼 n)) = ContinuousLinearMap.id ℝ (𝔼 n) := by
    rintro y rfl
    have hV : MDiffAt V (expMap (E := 𝔼 n) (F x) 0) := hVd _ (e0 _)
    have h4 := hV.hasMFDerivAt.comp (0 : 𝔼 n) (hexp (F x))
    have h5 : HasMFDerivAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (id : (𝔼 n) → (𝔼 n)) 0
        (ContinuousLinearMap.id ℝ (𝔼 n)) := hasMFDerivAt_id 0
    have h6 := h5.congr_of_eventuallyEq_abuse (f₁ := fun θ : 𝔼 n ↦ V (expMap (E := 𝔼 n) (F x) θ))
      hVl
    have := hasMFDerivAt_unique h4 h6
    exact ContinuousLinearMap.ext fun w ↦ DFunLike.congr_fun this w
  have hc := (hVd (F (expMap (E := 𝔼 n) x 0)) (congrArg F (e0 x))).hasMFDerivAt.comp
    (expMap (E := 𝔼 n) x 0) (hFd (expMap (E := 𝔼 n) x 0)).hasMFDerivAt
  have hd := hc.comp (0 : 𝔼 n) (hexp x)
  have hfd := hd.hasFDerivAt
  have ka := key2 (F (expMap (E := 𝔼 n) x 0)) ((congrArg F (e0 x)).trans (e0 (F x)).symm)
  have kb := key1 (expMap (E := 𝔼 n) x 0) (e0 x)
  have hL : (((mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) V (F (expMap (E := 𝔼 n) x 0))).comp
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F (expMap (E := 𝔼 n) x 0))).comp
        (ContinuousLinearMap.id ℝ (𝔼 n)) : (𝔼 n) →L[ℝ] (𝔼 n)) =
      mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F x := by
    rw [ka, kb]; ext w; rfl
  have hs : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hfd hs (zero_smul ℝ v).symm
  exact this.congr_deriv (congrArg (fun L : (𝔼 n) →L[ℝ] (𝔼 n) ↦ L v) hL)



include hF in
/-- **A distance-preserving smooth map has isometric differential**: if `F` is smooth with
`edist (F a) (F b) = edist a b`, then `|dF_x v| = |v|` in the Riemannian norms. -/
theorem cgNorm_mfderiv_of_edist (hd : ∀ a b, edist (F a) (F b) = edist a b) (x : M) (v : 𝔼 n) :
    @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (F x)) _ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F x v : 𝔼 n) =
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v := by
  obtain ⟨V, r', hr', hVs, hV0, hVr, hVl, hseg'⟩ := cgLocalChart (n := n) (F x)
  obtain ⟨V₀, r, hr, -, -, -, -, hseg⟩ := cgLocalChart (n := n) x
  have hG := cgHasDerivAt_localInverse hF x v hVs hVl
  set G : ℝ → 𝔼 n := fun s ↦ V (F (expMap (E := 𝔼 n) x (s • v : 𝔼 n))) with hGdef
  have e0 : ∀ p : M, expMap (E := 𝔼 n) p (0 : 𝔼 n) = p := fun p ↦ expMap_zero p
  have hc0 : F (expMap (E := 𝔼 n) x ((0 : ℝ) • v : 𝔼 n)) = F x := by rw [zero_smul]; exact congrArg F (e0 x)
  have hG0 : G 0 = 0 := by rw [hGdef]; dsimp only; rw [hc0, hV0]
  have hcc : ContinuousAt (fun s : ℝ ↦ F (expMap (E := 𝔼 n) x (s • v : 𝔼 n))) 0 := by
    have h1 : ContinuousAt (fun s : ℝ ↦ expMap (E := 𝔼 n) x (s • v : 𝔼 n)) 0 :=
      ((continuous_expMap_fiber (E := 𝔼 n) x).comp (continuous_id.smul continuous_const)).continuousAt
    have h2 : ContinuousAt F (expMap (E := 𝔼 n) x ((0 : ℝ) • v : 𝔼 n)) :=
      (hF _).continuousAt
    exact ContinuousAt.comp (g := F) (f := fun s : ℝ ↦ expMap (E := 𝔼 n) x (s • v : 𝔼 n)) h2 h1
  have hcT : Tendsto (fun s : ℝ ↦ F (expMap (E := 𝔼 n) x (s • v : 𝔼 n))) (𝓝 0) (𝓝 (F x)) := by
    have := hcc.tendsto
    rwa [hc0] at this
  have hb1 : ∀ᶠ s : ℝ in 𝓝 0, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (s • v : 𝔼 n) < r := by
    have ht : Tendsto (fun s : ℝ ↦ |s| * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v) (𝓝 0) (𝓝 0) := by
      have := (continuous_abs.mul_const (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v)).tendsto 0
      simpa using this
    filter_upwards [ht.eventually_lt_const hr] with s hs
    rwa [tnorm_smul]
  have hb2 : ∀ᶠ s : ℝ in 𝓝 0, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (F x)) _ (G s) < r' := by
    have hGc : Tendsto G (𝓝 0) (𝓝 (0 : 𝔼 n)) := by
      have := hG.continuousAt.tendsto
      rwa [hG0] at this
    have hn : Tendsto (fun s ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (F x)) _ (G s)) (𝓝 0) (𝓝 0) := by
      have := ((continuous_norm (E := TangentSpace 𝓘(ℝ, 𝔼 n) (F x))).tendsto 0).comp hGc
      rw [norm_zero] at this
      exact this
    exact hn.eventually_lt_const hr'
  have hb3 := hcT.eventually hVr
  have hmain : ∀ᶠ s : ℝ in 𝓝[>] 0,
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (F x)) _ ((s⁻¹ : ℝ) • G s) =
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hb1.and (hb2.and hb3)),
      self_mem_nhdsWithin] with s ⟨h1, h2, h3⟩ (hs : 0 < s)
    have e1 : edist x (expMap (E := 𝔼 n) x (s • v : 𝔼 n)) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (s • v : 𝔼 n)) := hseg _ h1
    have e2 : edist (F x) (F (expMap (E := 𝔼 n) x (s • v : 𝔼 n))) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) (F x)) _ (G s)) := by
      have h4 : G s ∈ segDom (𝔼 n) (F x) := hseg' _ h2
      have h5 : edist (F x) (expMap (E := 𝔼 n) (F x) (G s)) =
          ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) (F x)) _ (G s)) := h4
      rw [← h5]
      exact congrArg (edist (F x)) h3.symm
    rw [hd, e1, tnorm_smul, abs_of_pos hs] at e2
    have e3 := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hs.le (tnorm_nonneg x v))
      (tnorm_nonneg (F x) (G s))).1 e2
    rw [tnorm_smul, abs_of_pos (inv_pos.2 hs), ← e3]
    field_simp
  have hlim := hG.tendsto_slope_zero_right
  have hlim2 : Tendsto (fun s : ℝ ↦ @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (F x)) _
      ((s⁻¹ : ℝ) • G s)) (𝓝[>] 0)
      (𝓝 (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) (F x)) _ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) F x v : 𝔼 n))) := by
    have h := ((continuous_norm (E := TangentSpace 𝓘(ℝ, 𝔼 n) (F x))).tendsto _).comp hlim
    refine h.congr fun s ↦ ?_
    simp only [zero_add, hG0, sub_zero]
    rfl
  exact tendsto_nhds_unique hlim2 (tendsto_const_nhds.congr' (hmain.mono fun s hs ↦ hs.symm))

end Derivative

end RicciGeometry
