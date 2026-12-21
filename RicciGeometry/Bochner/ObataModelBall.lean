module

public import RicciGeometry.Bochner.ObataTwoPoints
public import RicciGeometry.Bochner.ObataModelBallAux
public import RicciGeometry.Comparison.LaplacianRigidity
public import RicciGeometry.Analysis.Liouville
public import IntermediateCurvature.Splitting.Hessian
public import IntermediateCurvature.PDE.Sobolev

/-!
# Obata rigidity, Step 3a: the model ball of radius `π/√k`
(lecture notes, Theorem 5.6, p. 25)

* `inner_rgrad_add_mul_sq_eq`: if `Hess f = -k f g` and `∇f(p) = 0` then
  `|∇f|² + k f² = k f(p)²` on a complete connected manifold.
* `obata_isModelBall`: for `p, q` as in `obata_two_points` (maximum and minimum point, `f = f(p)
  cos(√k d(p, ·))`, `d(p, ·) + d(q, ·) = π/√k`, cut time `≥ π/√k`), the normal coordinates at `p`
  give a model ball `IsModelBall k (π/√k) p L` for every orthonormal `L`, and `M = B_{π/√k}(p) ∪ {q}`.

Proof: `distFn p = arccos(f/A)/√k` (`A = f p`) globally; on `U_p ∖ {p}` the value `f x` lies in
`(-A, A)`, `rlap_comp` with `Δf = -(m+1) k f`, `|∇f|² = k (A² - f²)` gives
`Δ distFn p = m cs_k/sn_k`, and `model_metric_of_rlap_eq` gives the model metric.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal Real

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Gradient

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **The first integral of `Hess f = -k f g`.** On a complete connected manifold, if
`Hess f = -k f g` and `∇f(p) = 0`, then `|∇f|² + k f² = k f(p)²`. -/
theorem inner_rgrad_add_mul_sq_eq {k : ℝ} {f : M → ℝ} (hf : CMDiff ∞ f)
    (hH : ∀ x, rhess (𝔼 n) f x =
      (-k * f x) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
    {p : M} (hp : rgrad (E := 𝔼 n) f p = 0) (x : M) :
    ⟪rgrad (E := 𝔼 n) f x, rgrad (E := 𝔼 n) f x⟫ + k * f x ^ 2 = k * f p ^ 2 := by
  have hf2 : CMDiff 2 f := hf.of_le (by simp)
  have hmd : ∀ z, MDiffAt f z := fun z ↦ (hf z).mdifferentiableAt (by simp)
  have hg2 : CMDiff 2 (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) f z⟫) :=
    contMDiff_inner_rgrad_self hf
  have hgd : ∀ z, MDiffAt (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) f z⟫) z :=
    fun z ↦ (hg2 z).mdifferentiableAt (by simp)
  set u : M → ℝ := (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) f z⟫) +
    (fun z ↦ (fun t : ℝ ↦ k * t ^ 2) (f z)) with hu
  have hhd : ∀ z, DifferentiableAt ℝ (fun t : ℝ ↦ k * t ^ 2) (f z) := fun z ↦ by fun_prop
  have hsd : ∀ z, MDiffAt (fun z ↦ (fun t : ℝ ↦ k * t ^ 2) (f z)) z := fun z ↦
    (contMDiffAt_const.mul ((hf z).pow 2)).mdifferentiableAt (by simp)
  have hud : ∀ z, MDiffAt u z := fun z ↦ (hgd z).add (hsd z)
  have hgr : ∀ z, rgrad (E := 𝔼 n) u z = 0 := by
    intro z
    rw [hu, PDE.rgrad_add (hgd z) (hsd z), rgrad_comp (hhd z) (hmd z),
      rgrad_inner_rgrad_self hf2 z, hH z]
    have hd : deriv (fun t : ℝ ↦ k * t ^ 2) (f z) = 2 * k * f z := by
      simp [mul_comm, mul_left_comm]
    rw [hd, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [← add_smul]
    have : (2 : ℝ) * (-k * f z) + 2 * k * f z = 0 := by ring
    rw [this, zero_smul]
  obtain ⟨c, hc⟩ := eq_const_of_rgrad_eq_zero hud hgr
  have h1 := hc x
  have h2 := hc p
  simp only [hu, Pi.add_apply, hp, inner_zero_left] at h1 h2
  linarith

end Gradient

section Main

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]

/-- **Obata, Step 3a** (Theorem 5.6, equality case, p. 25): let `f` satisfy `Hess f = -k f g` on a
complete connected manifold of dimension `n = m + 1 ≥ 2` with `Ric ≥ m k`, and let `p, q` be as
in `obata_two_points` (`p` a maximum point, `f = f(p) cos(√k d(p, ·))`, `d(p, ·) + d(q, ·) = π/√k`,
every unit geodesic from `p` minimizing up to time `π/√k`).  Then the normal coordinates at `p`
form a model ball of radius `π/√k` (for the constant curvature `k`) for every orthonormal `L`, and
`M = B_{π/√k}(p) ∪ {q}`. -/
theorem obata_isModelBall (hm : 0 < m) {k : ℝ} (hk : 0 < k) (hRic : RicciGE (m + 1) M (m * k))
    {f : M → ℝ} (hf : CMDiff ∞ f)
    (hH : ∀ x, rhess (𝔼 (m + 1)) f x =
      (-k * f x) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x))
    {p q : M} (hApos : 0 < f p) (hpM : ∀ x, f x ≤ f p)
    (hcos : ∀ x, f x = f p * Real.cos (√k * distFn p x))
    (hsum : ∀ x, distFn p x + distFn q x = π / √k)
    (hcut : ∀ θ : 𝔼 (m + 1), @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ θ = 1 →
      ENNReal.ofReal (π / √k) ≤ cutTime p θ) :
    (∀ L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)), IsOrthonormalCoord p L →
        IsModelBall k (π / √k) p L) ∧
      ∀ x : M, ENNReal.ofReal (π / √k) ≤ edist p x → x = q := by
  set s := √k with hs
  have hsk : 0 < s := Real.sqrt_pos.2 hk
  have hks : s ^ 2 = k := Real.sq_sqrt hk.le
  set A := f p with hAdef
  have hmd : ∀ x, MDiffAt f x := fun x ↦ (hf x).mdifferentiableAt (by simp)
  have hgp : rgrad (E := 𝔼 (m + 1)) f p = 0 :=
    rgrad_eq_zero_of_isLocalMax (hmd p) (Filter.Eventually.of_forall hpM)
  have hdiam : ∀ x y : M, edist x y ≤ ENNReal.ofReal (π / s) := fun x y ↦
    (Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)).trans
      (bonnetMyers hm hk hRic)
  have hpis : 0 ≤ π / s := div_nonneg Real.pi_pos.le hsk.le
  have hdle : ∀ x y : M, distFn x y ≤ π / s := fun x y ↦
    ENNReal.toReal_le_of_le_ofReal hpis (hdiam x y)
  have hdnn : ∀ x y : M, 0 ≤ distFn x y := fun _ _ ↦ ENNReal.toReal_nonneg
  have hedist : ∀ x y : M, edist x y = ENNReal.ofReal (distFn x y) := fun x y ↦
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam x y))).symm
  have hd0 : ∀ x y : M, distFn x y = 0 → x = y := fun x y h ↦
    edist_eq_zero.1 (by rw [hedist, h]; simp)
  have hang : ∀ x : M, s * distFn p x ∈ Set.Icc (0 : ℝ) π := fun x ↦
    ⟨mul_nonneg hsk.le (hdnn p x), by
      have := (le_div_iff₀ hsk).1 (hdle p x); linarith⟩
  -- the cutTime hypothesis for `L θ`
  have hcut' : ∀ L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)), IsOrthonormalCoord p L →
      ∀ θ : 𝔼 (m + 1), ‖θ‖ = 1 → ENNReal.ofReal (π / s) ≤ cutTime p (L θ) :=
    fun L hL θ hθ ↦ hcut (L θ) ((hL.tnorm θ).trans hθ)
  -- first integral and Laplacian of `f`
  have hgrad : ∀ x, ⟪rgrad (E := 𝔼 (m + 1)) f x, rgrad (E := 𝔼 (m + 1)) f x⟫ =
      s ^ 2 * (A ^ 2 - f x ^ 2) := by
    intro x
    have := inner_rgrad_add_mul_sq_eq hf hH hgp x
    rw [hks]; linarith
  have hlap : ∀ x, rlap (𝔼 (m + 1)) f x = -(((m : ℝ) + 1) * s ^ 2) * f x := by
    intro x
    have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) = m + 1 :=
      finrank_euclideanSpace_fin
    rw [rlap_eq_trace_rhess, hH x]
    have e : ((-k * f x) • ContinuousLinearMap.id ℝ
        (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)).toLinearMap =
        (-k * f x) • LinearMap.id := rfl
    rw [e, map_smul, LinearMap.trace_id, hdim, hks.symm]
    simp only [smul_eq_mul]
    push_cast
    ring
  -- `distFn p = h ∘ f`
  have hdistf : ∀ z, distFn p z = obataProfile A s (f z) := by
    intro z
    have h1 : f z / A = Real.cos (s * distFn p z) := by
      rw [hcos z, mul_div_cancel_left₀ _ hApos.ne']
    unfold obataProfile
    rw [h1, Real.arccos_cos (hang z).1 (hang z).2]
    field_simp
  -- the Laplacian of `distFn p` on `U_p ∖ {p}`
  have hΔ : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) ''
      segInt (𝔼 (m + 1)) p, x ≠ p →
      rlap (𝔼 (m + 1)) (distFn p) x = m * cs k (distFn p x) / sn k (distFn p x) := by
    rintro x ⟨v, hv, rfl⟩ hxp
    set x := expMap (E := 𝔼 (m + 1)) p v with hx
    have hdpos : 0 < distFn p x := by
      rcases (hdnn p x).lt_or_eq with h | h
      · exact h
      · exact absurd (hd0 p x h.symm).symm hxp
    have hvd : distFn p x = @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v := by
      have h : edist p x = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ v) :=
        segInt_subset_segDom hv
      rw [distFn, h, ENNReal.toReal_ofReal (tnorm_nonneg p v)]
    obtain ⟨c, hc, hcv⟩ := hv
    have hlt : distFn p x < π / s := by
      have h : edist p (expMap (E := 𝔼 (m + 1)) p (c • v : 𝔼 (m + 1))) =
          ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (c • v : 𝔼 (m + 1))) := hcv
      have h2 := hdiam p (expMap (E := 𝔼 (m + 1)) p (c • v : 𝔼 (m + 1)))
      rw [h] at h2
      have h3 := (ENNReal.ofReal_le_ofReal_iff hpis).1 h2
      rw [tnorm_smul, abs_of_pos (by linarith), ← hvd] at h3
      nlinarith
    have hθ0 : 0 < s * distFn p x := mul_pos hsk hdpos
    have hθπ : s * distFn p x < π := by
      have := (lt_div_iff₀ hsk).1 hlt; linarith
    set θ := s * distFn p x with hθ
    have hfx : f x = A * Real.cos θ := hcos x
    have hcl : Real.cos θ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ0
      rwa [Real.cos_zero] at this
    have hcg : -1 < Real.cos θ := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ
      rwa [Real.cos_pi] at this
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hft : f x ∈ Ioo (-A) A := by
      rw [hfx]; constructor <;> nlinarith
    have hR : √(A ^ 2 - f x ^ 2) = A * Real.sin θ := by
      rw [hfx, show A ^ 2 - (A * Real.cos θ) ^ 2 = (A * Real.sin θ) ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq θ]]
      exact Real.sqrt_sq (mul_pos hApos hsin).le
    have hf2x : CMDiffAt 2 f x := (hf x).of_le (by simp)
    have hhd := obataProfile_contDiffAt (s := s) hApos hft
    have hcomp : CMDiffAt 2 (fun z ↦ obataProfile A s (f z)) x := hhd.comp_contMDiffAt hf2x
    have hev : distFn p =ᶠ[𝓝 x] fun z ↦ obataProfile A s (f z) :=
      Filter.Eventually.of_forall hdistf
    rw [rlap_congr hcomp hev, rlap_comp hhd hf2x, hlap x, hgrad x]
    have := obataProfile_lap (s := s) m hApos hsk hft
    rw [this, hR, cs_of_pos hk, sn_of_pos hk, hfx]
    simp only
    rw [← hs]
    have e : s * distFn p (expMap (E := 𝔼 (m + 1)) p v) = θ := rfl
    rw [e]
    have h1 := hApos.ne'
    have h2 := hsin.ne'
    field_simp
  refine ⟨fun L hL ↦ ?_, fun x hx ↦ ?_⟩
  · have hc := hcut' L hL
    refine
      { cutTime_ge := hc
        smooth := isModelBall_smooth _
        injOn := isModelBall_injOn hc
        image_eq := isModelBall_image_eq hL
        smooth_inv := isModelBall_smooth_inv hL hc
        metric := ?_ }
    intro v hv a b
    exact model_metric_of_rlap_eq hm hRic p hΔ hL (map_mem_segInt hc hv) a b
  · have h1 : edist p x = ENNReal.ofReal (π / s) := le_antisymm (hdiam p x) hx
    have h2 : distFn p x = π / s := by
      rw [distFn, h1, ENNReal.toReal_ofReal hpis]
    have h3 := hsum x
    rw [h2] at h3
    exact (hd0 q x (by linarith)).symm

end Main

end RicciGeometry
