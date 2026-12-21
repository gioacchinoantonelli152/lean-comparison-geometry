module

public import RicciGeometry.Comparison.RigidityRay
public import RicciGeometry.Comparison.ModelBall
public import RicciGeometry.Comparison.HessianComparison

/-!
# Laplacian rigidity in polar form on `U_p` (Bishop–Gromov rigidity)

Lecture notes, Remark 8.2 (second bullet, p. 44-45).

* `model_metric_of_rlap_eq`: if `Ric ≥ (n-1) κ` and `Δr = (n-1) cs_κ(r)/sn_κ(r)` on `U_p ∖ {p}`,
  then on `U_p = exp_p(seg°(p))` the metric is the model metric `dr² + sn_κ(r)² g_{S^{n-1}}`, i.e.
  `g(D exp_p(Lv) La, D exp_p(Lv) Lb) = modelPolarInner κ v a b` for `L v ∈ segInt`.

Route: along a ray, `Δr(γ(t)) = jacobiMeanCurv` (`LocalExpInverse.rlap_eq`), so the hypothesis
gives `u = m cs/sn`; then `jacobiGramDeriv_eq_of_riccati_eq` gives `G′ = (2 cs/sn) G`, so
`G = sn² · 1` (`jacobiGram_eq_of_meanCurv_eq`); finally the frame computation of
`inner_dExp_eq_modelPolarInner`, restated for a single ray (`inner_dExp_eq_modelPolarInner_ray`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Ray rigidity from the mean curvature**: along a ray without conjugate points before `T`,
with `Ric(γ′, γ′) ≥ m κ`, the equality `u = m cs_κ / sn_κ` of the mean curvature forces
`G = sn_κ² · 1` on `(0, T)`. -/
theorem jacobiGram_eq_of_meanCurv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [T2Space M] {m : ℕ} (hm : 0 < m)
    (hdim : Module.finrank ℝ E = m + 1) {p : M} {θ : E} {w : Fin m → E}
    (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1)
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0)
    {κ T : ℝ} (hT0 : 0 < T) (hT : ∀ t ∈ Ioo 0 T, t ∈ geodesicDomain p θ)
    (hdet : ∀ t ∈ Ioo 0 T, 0 < (jacobiGram (E := E) p θ w t).det)
    (hRic : ∀ t ∈ Ioo 0 T, (m : ℝ) * κ ≤
      (curvTensor (expMap (E := E) p (t • θ : E))).ricci (radialVel (E := E) p θ t)
        (radialVel (E := E) p θ t))
    (hueq : ∀ t ∈ Ioo 0 T, jacobiMeanCurv (E := E) p θ w t = m * cs κ t / sn κ t) :
    ∀ t ∈ Ioo 0 T, jacobiGram (E := E) p θ w t = (sn κ t ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hsn, -, -⟩ := jacobiDensity_comparison hm hdim hθ hw hwθ hT hdet hRic
  have hu : ∀ t ∈ Ioo 0 T, HasDerivAt (jacobiMeanCurv (E := E) p θ w)
      (jacobiMeanCurvDeriv (E := E) p θ w t) t := fun t ht ↦
    hasDerivAt_jacobiMeanCurv (hT t ht) (hdet t ht).ne'
  -- the Gram matrix satisfies `G' = 2 (cs / sn) G`
  have hG' : ∀ t ∈ Ioo 0 T, ∀ i j, jacobiGramDeriv (E := E) p θ w t i j =
      2 * (cs κ t / sn κ t) * jacobiGram (E := E) p θ w t i j := by
    intro t ht i j
    have hsnt := (hsn t ht).ne'
    have hev : jacobiMeanCurv (E := E) p θ w =ᶠ[𝓝 t] fun s ↦ m * (cs κ s / sn κ s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hueq s hs, mul_div_assoc]
    have hd1 : HasDerivAt (jacobiMeanCurv (E := E) p θ w) (m * (-(cs κ t / sn κ t) ^ 2 - κ)) t :=
      ((hasDerivAt_cs_div_sn κ t hsnt).const_mul (m : ℝ)).congr_of_eventuallyEq hev
    have hud := (hu t ht).unique hd1
    have hut : jacobiMeanCurv (E := E) p θ w t = m * (cs κ t / sn κ t) := by
      rw [hueq t ht, mul_div_assoc]
    have hE : 0 ≤ jacobiMeanCurvDeriv (E := E) p θ w t +
        jacobiMeanCurv (E := E) p θ w t ^ 2 / m +
        (curvTensor (expMap (E := E) p (t • θ : E))).ricci (radialVel (E := E) p θ t)
          (radialVel (E := E) p θ t) := by
      rw [hud, hut]
      have : ((m : ℝ) * (cs κ t / sn κ t)) ^ 2 / m = m * (cs κ t / sn κ t) ^ 2 := by
        field_simp
      rw [this]
      linarith [hRic t ht]
    have hder := jacobiGramDeriv_eq_of_riccati_eq hm hdim hθ hwθ (hT t ht) ht.1.ne'
      (hdet t ht).ne' hE
    rw [hder, hut]
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp
  -- `G / sn²` is constant on `(0, T)`
  have hconstG : ∀ i j, ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T,
      jacobiGram (E := E) p θ w s i j / sn κ s ^ 2 =
        jacobiGram (E := E) p θ w t i j / sn κ t ^ 2 := by
    intro i j
    have hd : ∀ t ∈ Ioo 0 T, HasDerivAt
        (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) 0 t := by
      intro t ht
      have h1 := (hasDerivAt_jacobiGram (w := w) (hT t ht) i j).div
        ((hasDerivAt_sn κ t).pow 2) (pow_ne_zero 2 (hsn t ht).ne')
      refine h1.congr_deriv ?_
      have := hG' t ht i j
      have hsnt := (hsn t ht).ne'
      rw [this]
      simp only [Nat.cast_ofNat, Pi.pow_apply, Nat.reduceSub, pow_one]
      field_simp
      ring
    intro s hs t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hd t ht).deriv) hs ht
  -- the constant is `δ_ij`
  intro t ht
  ext i j
  have hlim : Tendsto (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) (𝓝[>] 0)
      (𝓝 ((1 : Matrix (Fin m) (Fin m) ℝ) i j)) := by
    have hc : Tendsto (fun s ↦ jacobiGramUnit (E := E) p θ w s i j) (𝓝[>] 0)
        (𝓝 ((1 : Matrix (Fin m) (Fin m) ℝ) i j)) := by
      have h0 := (continuousAt_pi.mp (continuousAt_pi.mp
        (continuousAt_jacobiGramUnit (E := E) (p := p) (θ := θ) (w := w)) i) j).tendsto
      rw [jacobiGramUnit_zero hw] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hsn' : Tendsto (fun s ↦ sn κ s / s) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_sn_div_self κ).mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) ↦ hx.ne')
    have := hc.div (hsn'.pow 2) (by simp)
    rw [one_pow, div_one] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T from hT0)] with s hs
    have hsn0 : sn κ s ≠ 0 := (hsn s hs).ne'
    have hs0 : s ≠ 0 := hs.1.ne'
    simp only [Pi.div_apply, jacobiGram_eq_smul, Matrix.smul_apply, smul_eq_mul, div_pow]
    field_simp
  have hevc : (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) =ᶠ[𝓝[>] 0]
      fun _ ↦ jacobiGram (E := E) p θ w t i j / sn κ t ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T from hT0)] with s hs
    exact hconstG i j s hs t ht
  have hconstlim := (tendsto_const_nhds.congr' hevc.symm : Tendsto
    (fun s ↦ jacobiGram (E := E) p θ w s i j / sn κ s ^ 2) (𝓝[>] 0)
    (𝓝 (jacobiGram (E := E) p θ w t i j / sn κ t ^ 2)))
  have hval := tendsto_nhds_unique hconstlim hlim
  have hsnt := (hsn t ht).ne'
  rw [Matrix.smul_apply, smul_eq_mul]
  rw [div_eq_iff (pow_ne_zero 2 hsnt)] at hval
  rw [hval]
  ring

section Proof

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

/-- The pulled-back metric along one ray: if `G = sn_κ² · 1` on `(0, T)` for every orthonormal
frame of `(Lθ)^⊥`, then `D exp_p(t Lθ)` pulls `g` back to `modelPolarInner` for `t ∈ (0, T)`. -/
theorem inner_dExp_eq_modelPolarInner_ray [CompleteSpace M] {κ T : ℝ}
    (hL : IsOrthonormalCoord p L) {θ : 𝔼 (m + 1)} (hθ : ‖θ‖ = 1)
    (hjac : ∀ w : Fin m → 𝔼 (m + 1),
      (∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) (w j) =
        if i = j then 1 else 0) →
      (∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (w i) = 0) →
      ∀ t ∈ Ioo 0 T, jacobiGram (E := 𝔼 (m + 1)) p (L θ) w t =
        (sn κ t ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (a c : 𝔼 (m + 1)) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1)))) _
      (dExp (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1)) (L a))
      (dExp (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1)) (L c)) =
      modelPolarInner κ (t • θ) a c := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have hθ' : tinner p (L θ) (L θ) = 1 := (hL θ θ).trans (inner_unit_self hθ)
  have hdom : t ∈ geodesicDomain p (L θ) := mem_geodesicDomain_univ p (L θ) t
  set u : 𝔼 (m + 1) := t • L θ with hu
  have hframe : ∀ w : Fin m → 𝔼 (m + 1),
      (∀ i j, tinner p (w i) (w j) = if i = j then 1 else 0) →
      (∀ i, tinner p (L θ) (w i) = 0) →
      jacobiGramUnit (E := 𝔼 (m + 1)) p (L θ) w t =
        ((sn κ t / t) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    intro w hw hwθ
    have h := hjac w hw hwθ t ht
    rw [jacobiGram_eq_smul] at h
    ext i j
    have h2 := congrFun (congrFun h i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at h2 ⊢
    rw [div_pow]
    field_simp
    linarith
  -- decomposition of `a` and `c`
  set α : ℝ := ⟪a, θ⟫ with hα
  set β : ℝ := ⟪c, θ⟫ with hβ
  set a' : 𝔼 (m + 1) := a - α • θ with ha'
  set c' : 𝔼 (m + 1) := c - β • θ with hc'
  have hLa : L a = α • L θ + L a' := by
    rw [ha', map_sub, map_smul]; abel
  have hLc : L c = β • L θ + L c' := by
    rw [hc', map_sub, map_smul]; abel
  have hθa' : ⟪θ, a'⟫ = 0 := by
    rw [ha', inner_sub_right, real_inner_smul_right, inner_unit_self hθ, real_inner_comm, ← hα]
    ring
  have hθc' : ⟪θ, c'⟫ = 0 := by
    rw [hc', inner_sub_right, real_inner_smul_right, inner_unit_self hθ, real_inner_comm, ← hβ]
    ring
  have hxa : tinner p (L θ) (L a') = 0 := (hL θ a').trans hθa'
  have hxc : tinner p (L θ) (L c') = 0 := (hL θ c').trans hθc'
  have hT11 : qinner (expMap (E := 𝔼 (m + 1)) p u) (dExp (E := 𝔼 (m + 1)) p u (L θ))
      (dExp (E := 𝔼 (m + 1)) p u (L θ)) = 1 := by
    have := inner_dExp_smul_self (E := 𝔼 (m + 1)) (p := p) (u := L θ) hdom
    exact this.trans hθ'
  have hT12 : ∀ y : 𝔼 (m + 1), tinner p (L θ) y = 0 →
      qinner (expMap (E := 𝔼 (m + 1)) p u) (dExp (E := 𝔼 (m + 1)) p u (L θ))
        (dExp (E := 𝔼 (m + 1)) p u y) = 0 := by
    intro y hy
    exact (inner_dExp_radial (E := 𝔼 (m + 1)) (p := p) (θ := L θ) hdom ht0 y).trans hy
  have hT22 : qinner (expMap (E := 𝔼 (m + 1)) p u) (dExp (E := 𝔼 (m + 1)) p u (L a'))
      (dExp (E := 𝔼 (m + 1)) p u (L c')) = (sn κ t / t) ^ 2 * (⟪a, c⟫ - α * β) := by
    have h := jacobiGramUnitEntry_eq_of_frames (E := 𝔼 (m + 1)) (m := m)
      finrank_euclideanSpace_fin hθ' (t := t) (c := (sn κ t / t) ^ 2) hframe hxa hxc
    have h' : qinner (expMap (E := 𝔼 (m + 1)) p u) (dExp (E := 𝔼 (m + 1)) p u (L a'))
        (dExp (E := 𝔼 (m + 1)) p u (L c')) =
        jacobiGramUnitEntry (E := 𝔼 (m + 1)) p (L θ) (L a') (L c') t := rfl
    rw [h', h, hL a' c']
    have hθc : ⟪θ, c⟫ = β := (real_inner_comm θ c).symm
    rw [ha', hc']
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_unit_self hθ, hθc, ← hα]
    ring
  have ea : dExp (E := 𝔼 (m + 1)) p u (L a) = α • dExp (E := 𝔼 (m + 1)) p u (L θ) +
      dExp (E := 𝔼 (m + 1)) p u (L a') := by
    have e1 : dExp (E := 𝔼 (m + 1)) p u (α • L θ + L a') =
        dExp (E := 𝔼 (m + 1)) p u (α • L θ) + dExp (E := 𝔼 (m + 1)) p u (L a') := map_add _ _ _
    have e2 : dExp (E := 𝔼 (m + 1)) p u (α • L θ) = α • dExp (E := 𝔼 (m + 1)) p u (L θ) :=
      map_smul _ _ _
    rw [hLa, e1, e2]
  have ec : dExp (E := 𝔼 (m + 1)) p u (L c) = β • dExp (E := 𝔼 (m + 1)) p u (L θ) +
      dExp (E := 𝔼 (m + 1)) p u (L c') := by
    have e1 : dExp (E := 𝔼 (m + 1)) p u (β • L θ + L c') =
        dExp (E := 𝔼 (m + 1)) p u (β • L θ) + dExp (E := 𝔼 (m + 1)) p u (L c') := map_add _ _ _
    have e2 : dExp (E := 𝔼 (m + 1)) p u (β • L θ) = β • dExp (E := 𝔼 (m + 1)) p u (L θ) :=
      map_smul _ _ _
    rw [hLc, e1, e2]
  have hT21 := hT12 _ hxa
  show qinner (expMap (E := 𝔼 (m + 1)) p u) (dExp (E := 𝔼 (m + 1)) p u (L a))
      (dExp (E := 𝔼 (m + 1)) p u (L c)) = _
  rw [ea, ec, qinner_add_left, qinner_add_right, qinner_add_right]
  simp only [qinner_smul_left, qinner_smul_right]
  rw [hT11, hT12 _ hxc, hT22,
    qinner_comm _ (dExp (E := 𝔼 (m + 1)) p u (L a')) (dExp (E := 𝔼 (m + 1)) p u (L θ)), hT21]
  have htθ : t • θ ≠ 0 := smul_ne_zero ht0 (norm_pos_iff.mp (by rw [hθ]; exact one_pos))
  have hn : ‖t • θ‖ = t := by rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
  simp only [modelPolarInner, htθ, ↓reduceIte]
  rw [hn, real_inner_smul_right, real_inner_smul_right, ← hα, ← hβ]
  field_simp
  ring

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- The radial Ricci bound along a ray, from `RicciGE`. -/
theorem ricci_radial_ge_of_ricciGE [CompleteSpace M] {κ T : ℝ} (hRic : RicciGE (m + 1) M (m * κ))
    {u : 𝔼 (m + 1)} (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ u = 1)
    (hdom : ∀ t ∈ Ioo 0 T, t ∈ geodesicDomain p u) :
    ∀ t ∈ Ioo 0 T, (m : ℝ) * κ ≤
      (curvTensor (expMap (E := 𝔼 (m + 1)) p (t • u : 𝔼 (m + 1)))).ricci
        (radialVel (E := 𝔼 (m + 1)) p u t) (radialVel (E := 𝔼 (m + 1)) p u t) := by
  intro t ht
  set x := expMap (E := 𝔼 (m + 1)) p (t • u : 𝔼 (m + 1)) with hx
  obtain ⟨e⟩ := exists_orthonormalBasis_tangent (m := m) x
  have h1 := hRic x e (radialVel (E := 𝔼 (m + 1)) p u t)
  have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _ (radialVel (E := 𝔼 (m + 1)) p u t) =
      1 := (norm_dExp_smul_self (hdom t ht)).trans hu
  rw [h2, one_pow, mul_one, sum_inner_riemannCurvature_eq_ricci] at h1
  exact_mod_cast h1

/-- **Laplacian rigidity in polar form on `U_p`** (Lecture notes, Remark 8.2, second bullet): if
`Ric ≥ (n-1) κ` and `Δr = (n-1) cs_κ(r)/sn_κ(r)` on `U_p ∖ {p}`, then for `L v ∈ segInt` the
pull-back of `g` by `exp_p ∘ L` at `v` is the model metric `modelPolarInner κ v`. -/
theorem model_metric_of_rlap_eq [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m) {κ : ℝ}
    (hRic : RicciGE (m + 1) M (m * κ)) (p : M)
    (hΔ : ∀ x ∈ (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p v) '' segInt (𝔼 (m + 1)) p,
      x ≠ p → rlap (𝔼 (m + 1)) (distFn p) x = m * cs κ (distFn p x) / sn κ (distFn p x))
    {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} (hL : IsOrthonormalCoord p L) {v : 𝔼 (m + 1)}
    (hv : (L v : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p) (a b : 𝔼 (m + 1)) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p (L v))) _
        (dExp p (L v : 𝔼 (m + 1)) (L a)) (dExp p (L v : 𝔼 (m + 1)) (L b)) =
      modelPolarInner κ v a b := by
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  by_cases h0 : v = 0
  · subst h0
    have key : ∀ u : 𝔼 (m + 1), u = 0 →
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p u)) _
          (dExp (E := 𝔼 (m + 1)) p u (L a)) (dExp (E := 𝔼 (m + 1)) p u (L b)) = ⟪a, b⟫ := by
      rintro u rfl
      have h1 : dExp (E := 𝔼 (m + 1)) p (0 : 𝔼 (m + 1)) = ContinuousLinearMap.id ℝ _ :=
        mfderiv_expMap_zero p
      rw [h1]
      exact (inner_tangentSpace_eq_of_eq (expMap_zero p) (L a) (L b)).trans (hL a b)
    have hmp0 : modelPolarInner κ (0 : 𝔼 (m + 1)) a b = ⟪a, b⟫ := by
      simp [modelPolarInner]
    rw [hmp0]
    exact key _ (map_zero L)
  obtain ⟨θ, hθ, hvθ⟩ := exists_unit_smul_eq_of_ne_zero h0
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr h0
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  have hu' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (L θ) = 1 := by
    rw [hL θ θ, real_inner_self_eq_norm_sq, hθ, one_pow]
  have hLv : L v = ‖v‖ • L θ := by rw [← map_smul, ← hvθ]
  rw [hLv] at hv
  obtain ⟨s, hs1, hsv⟩ := hv
  set T : ℝ := s * ‖v‖ with hTdef
  have hT : (T • L θ : 𝔼 (m + 1)) ∈ segDom (𝔼 (m + 1)) p := by
    rw [hTdef, ← smul_smul]; exact hsv
  have hvT : ‖v‖ < T := lt_mul_left hpos hs1
  have hT0 : 0 < T := hpos.trans hvT
  have hdom : ∀ t ∈ Ioo 0 T, t ∈ geodesicDomain p (L θ) := fun t _ ↦ by
    rw [geodesicDomain_eq_univ]; trivial
  have hRic' := ricci_radial_ge_of_ricciGE (p := p) hRic hu hdom
  have hjac : ∀ w : Fin m → 𝔼 (m + 1),
      (∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) (w j) =
        if i = j then 1 else 0) →
      (∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (w i) = 0) →
      ∀ t ∈ Ioo 0 T, jacobiGram (E := 𝔼 (m + 1)) p (L θ) w t =
        (sn κ t ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    intro w hw hwθ
    have hdet : ∀ t ∈ Ioo 0 T, 0 < (jacobiGram (E := 𝔼 (m + 1)) p (L θ) w t).det :=
      fun t ht ↦ det_jacobiGram_pos hdim hu hw hwθ hT ht
    refine jacobiGram_eq_of_meanCurv_eq hm hdim hu' hw hwθ hT0 hdom hdet hRic' ?_
    intro t ht
    have ht0 : 0 < t := ht.1
    have hvI : (t • L θ : 𝔼 (m + 1)) ∈ segInt (𝔼 (m + 1)) p := by
      refine ⟨T / t, (one_lt_div ht0).mpr ht.2, ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ ht0.ne']
      exact hT
    have hdist : distFn p (expMap (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1))) = t := by
      rw [distFn, show edist p (expMap (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1))) = _ from
        segInt_subset_segDom hvI, tnorm_unit_smul p hu ht0.le, ENNReal.toReal_ofReal ht0.le]
    have hxp : expMap (E := 𝔼 (m + 1)) p (t • L θ : 𝔼 (m + 1)) ≠ p := by
      intro h
      rw [h, distFn_self] at hdist
      exact ht0.ne hdist
    have hΔt := hΔ _ ⟨_, hvI, rfl⟩ hxp
    rw [hdist] at hΔt
    obtain ⟨V, hVs, hVx, -, hVl⟩ := exists_expMap_localInverse
      (injective_dExp_of_segDom hdim hu hT ht)
    have hLI : LocalExpInverse p (L θ) t V := ⟨hu, ht0, hVs, hVx, hVl⟩
    have heq := distFn_eventuallyEq_localRadius hvI hVl
    rw [rlap_congr hLI.contMDiffAt_two heq, hLI.rlap_eq hdim hwθ (hdet t ht)] at hΔt
    exact hΔt
  have h := inner_dExp_eq_modelPolarInner_ray hL hθ hjac (t := ‖v‖) ⟨hpos, hvT⟩ a b
  rw [← hvθ] at h
  have key : ∀ u : 𝔼 (m + 1), u = ‖v‖ • L θ →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p u)) _
        (dExp (E := 𝔼 (m + 1)) p u (L a)) (dExp (E := 𝔼 (m + 1)) p u (L b)) =
          modelPolarInner κ v a b := by
    rintro u rfl
    exact h
  exact key _ hLv

end Proof

end RicciGeometry
