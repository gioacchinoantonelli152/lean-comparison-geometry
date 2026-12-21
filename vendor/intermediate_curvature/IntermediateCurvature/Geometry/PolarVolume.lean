module

public import IntermediateCurvature.Geometry.PolarCoordinates2

/-!
# Polar coordinates, part 3: the polar volume formula (BG4)

Setting: `M` modelled on `𝓘(ℝ, 𝔼 n)`, complete and connected, extended distance = Riemannian
distance, `μ` the Riemannian volume (`IsRiemannianVolume n M μ`), `p : M`.

* `lintegral_eq_lintegral_sphere`: polar decomposition of Lebesgue measure on `𝔼 n`
  (`Measure.toSphere`, `homeomorphUnitSphereProd`): `∫⁻ F = ∫⁻_{S^{n-1}} ∫⁻_0^∞ t^{n-1} F(tθ) dt dσ`;
* `IsOrthonormalCoord p L`: `L : 𝔼 n ≃L 𝔼 n` maps the standard inner product to `g_p`
  (`exists_isOrthonormalCoord`); `orthoJac p L v = √det g(D exp_p(v) L eᵢ, D exp_p(v) L eⱼ)`, the
  Riemannian Jacobian of `exp_p` in orthonormal coordinates, `orthoJac_eq`:
  `orthoJac p L v = |det L| · √det (expGram p v)`;
* `truncCutTime p θ R = min (c(θ), R)` (real), `polarDensity p L θ t = t^{n-1} orthoJac p L (t L θ)`;
* **`measure_inter_eball_eq_polar`** (BG4 main formula): for measurable `A ⊆ M` and `R : ℝ`,
  `μ (A ∩ B(p, R)) = ∫⁻_{θ ∈ S^{n-1}} ∫⁻_{0}^{min(c(Lθ), R)} 1_A(exp_p(t Lθ)) polarDensity p L θ t dt dσ(θ)`,
  where `c = cutTime p` and `dσ = volume.toSphere` (total mass `n |B₁|`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal Pointwise RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Polar decomposition of Lebesgue measure -/

/-- **Polar coordinates on `𝔼 n`** (`n > 0`): for measurable `F ≥ 0`,
`∫⁻ F = ∫⁻_{θ ∈ S^{n-1}} ∫⁻_{t > 0} t^{n-1} F(t θ) dt dσ(θ)`, `σ = volume.toSphere`. -/
theorem lintegral_eq_lintegral_sphere {n : ℕ} (hn : 0 < n) {F : (𝔼 n) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ a, F a = ∫⁻ θ : sphere (0 : 𝔼 n) 1, (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (n - 1)) * F (t • (θ : 𝔼 n))) ∂(volume : Measure (𝔼 n)).toSphere := by
  have hdim : Module.finrank ℝ (𝔼 n) = n := finrank_euclideanSpace_fin
  have : Nontrivial (𝔼 n) := by
    rw [← Module.finrank_pos_iff (R := ℝ), hdim]; exact hn
  have h0 : ∫⁻ a, F a = ∫⁻ a in ({0}ᶜ : Set (𝔼 n)), F a := by
    rw [restrict_compl_singleton]
  rw [h0, ← lintegral_subtype_comap (measurableSet_singleton 0).compl]
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (𝔼 n))
  rw [hdim] at hmp
  set h := homeomorphUnitSphereProd (𝔼 n) with hh
  have hcs : Continuous fun y : sphere (0 : 𝔼 n) 1 × Ioi (0 : ℝ) ↦ ((h.symm y : _) : 𝔼 n) :=
    continuous_subtype_val.comp h.symm.continuous
  have hGm : Measurable fun y : sphere (0 : 𝔼 n) 1 × Ioi (0 : ℝ) ↦ F (h.symm y) :=
    hF.comp hcs.measurable
  have h1 : ∫⁻ x : ({0}ᶜ : Set (𝔼 n)), F x ∂(volume.comap Subtype.val) =
      ∫⁻ y, F (h.symm y) ∂((volume : Measure (𝔼 n)).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.lintegral_comp_emb h.measurableEmbedding]
    simp only [Homeomorph.symm_apply_apply]
  rw [h1, lintegral_prod _ hGm.aemeasurable]
  refine lintegral_congr fun θ ↦ ?_
  have hm1 : Measurable fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ (n - 1)) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  have hm2 : Measurable fun r : Ioi (0 : ℝ) ↦ F (h.symm (θ, r)) :=
    hGm.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
  have h2 : ∀ r : Ioi (0 : ℝ), ((fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ (n - 1))) *
      fun r ↦ F (h.symm (θ, r))) r =
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 1)) * F (t • (θ : 𝔼 n))) r := fun r ↦ by
    simp [hh, homeomorphUnitSphereProd_symm_apply_coe]
  rw [lintegral_congr h2]
  exact lintegral_subtype_comap (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
    (fun t ↦ ENNReal.ofReal (t ^ (n - 1)) * F (t • (θ : 𝔼 n)))

/-! ### Orthonormal coordinates on `T_pM` -/

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `L : 𝔼 n ≃L 𝔼 n ≅ T_pM` is an **orthonormal coordinate system** on `(T_pM, g_p)`:
`g_p(L a, L b) = ⟪a, b⟫` (standard inner product of `𝔼 n`). -/
def IsOrthonormalCoord (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) : Prop :=
  ∀ a b : 𝔼 n, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (L a) (L b) = ⟪a, b⟫

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- Orthonormal coordinates exist (an orthonormal basis of `(T_pM, g_p)`). -/
theorem exists_isOrthonormalCoord (p : M) : ∃ L : (𝔼 n) ≃L[ℝ] (𝔼 n), IsOrthonormalCoord p L := by
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) = n := finrank_euclideanSpace_fin
  set b := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p)).reindex (finCongr hdim) with hb
  set e := b.repr with he
  let Lₗ : (𝔼 n) ≃ₗ[ℝ] (𝔼 n) :=
    { toFun := fun a ↦ (e.symm a : TangentSpace 𝓘(ℝ, 𝔼 n) p)
      invFun := fun v ↦ e (v : TangentSpace 𝓘(ℝ, 𝔼 n) p)
      map_add' := fun a c ↦ e.symm.map_add a c
      map_smul' := fun r a ↦ e.symm.map_smul r a
      left_inv := fun a ↦ e.apply_symm_apply a
      right_inv := fun v ↦ e.symm_apply_apply v }
  refine ⟨Lₗ.toContinuousLinearEquiv, fun a c ↦ ?_⟩
  exact e.symm.inner_map_map a c

variable {p : M} {L : (𝔼 n) ≃L[ℝ] (𝔼 n)}

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem IsOrthonormalCoord.tnorm (hL : IsOrthonormalCoord p L) (a : 𝔼 n) :
    @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (L a) = ‖a‖ := by
  have h1 := hL a a
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (L a) (L a) =
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (L a) ^ 2 :=
    @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ _ (L a)
  rw [h2] at h1
  exact (sq_eq_sq₀ (tnorm_nonneg p _) (norm_nonneg a)).mp h1

theorem det_orthoCoord_ne_zero (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) :
    LinearMap.det ((L : (𝔼 n) →L[ℝ] (𝔼 n)) : (𝔼 n) →ₗ[ℝ] (𝔼 n)) ≠ 0 :=
  (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

/-- **Change of variables by a linear isomorphism** of `𝔼 n`:
`∫⁻ G = ∫⁻ |det L| G(L a) da`. -/
theorem lintegral_eq_lintegral_comp_orthoCoord (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) (G : (𝔼 n) → ℝ≥0∞) :
    ∫⁻ v, G v = ∫⁻ a, ENNReal.ofReal |(L : (𝔼 n) →L[ℝ] (𝔼 n)).det| * G (L a) := by
  set d := LinearMap.det ((L : (𝔼 n) →L[ℝ] (𝔼 n)) : (𝔼 n) →ₗ[ℝ] (𝔼 n)) with hd
  have hd0 : d ≠ 0 := det_orthoCoord_ne_zero L
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (𝔼 n)) hd0
  have h1 : ∫⁻ a, G (L a) = ENNReal.ofReal |d⁻¹| * ∫⁻ v, G v := by
    have := lintegral_map_equiv G L.toHomeomorph.toMeasurableEquiv (μ := (volume : Measure (𝔼 n)))
    have hco : (⇑L.toHomeomorph.toMeasurableEquiv : (𝔼 n) → (𝔼 n)) =
        ⇑((L : (𝔼 n) →L[ℝ] (𝔼 n)) : (𝔼 n) →ₗ[ℝ] (𝔼 n)) := rfl
    rw [hco, hmap, lintegral_smul_measure] at this
    exact this.symm.trans (by rfl)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← mul_assoc]
  have hd' : (L : (𝔼 n) →L[ℝ] (𝔼 n)).det = d := rfl
  rw [hd', ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hd0, abs_one,
    ENNReal.ofReal_one, one_mul]

/-- The **Riemannian Jacobian of `exp_p` in orthonormal coordinates**:
`√det (g(D exp_p(v) L eᵢ, D exp_p(v) L eⱼ))ᵢⱼ`. -/
def orthoJac (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) (v : 𝔼 n) : ℝ :=
  √(Matrix.of fun i j ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) p v)) _
    (dExp p v (L (stdVec i))) (dExp p v (L (stdVec j)))).det

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem orthoJac_nonneg (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) (v : 𝔼 n) : 0 ≤ orthoJac p L v :=
  Real.sqrt_nonneg _

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- `orthoJac p L v = |det L| · √det (expGram p v)`. -/
theorem orthoJac_eq (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) (v : 𝔼 n) :
    orthoJac p L v = |(L : (𝔼 n) →L[ℝ] (𝔼 n)).det| * √(expGram p v).det := by
  set J := stdMatrix (L : (𝔼 n) →L[ℝ] (𝔼 n)) with hJ
  set u : Fin n → TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) p v) := fun k ↦ dExp p v (stdVec k)
    with hu
  have hcol : ∀ i, dExp p v (L (stdVec i)) = ∑ k, J k i • u k := fun i ↦ by
    have h := apply_single_eq_sum (L : (𝔼 n) →L[ℝ] (𝔼 n)) i
    have h' : (L (stdVec i) : 𝔼 n) = ∑ k, J k i • stdVec k := h
    exact (congrArg (dExp p v) h').trans ((map_sum (dExp p v) _ _).trans
      (Finset.sum_congr rfl fun k _ ↦ (dExp p v).map_smul _ _))
  have hG : (Matrix.of fun i j ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) p v)) _
      (dExp p v (L (stdVec i))) (dExp p v (L (stdVec j)))) = Jᵀ * expGram p v * J := by
    have h2 := gram_sum_smul (V := TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) p v)) u J
    refine Eq.trans ?_ (h2.trans rfl)
    ext i j
    simp only [Matrix.of_apply]
    exact congrArg₂ (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) p v)) _) (hcol i) (hcol j)
  rw [orthoJac, hG, sqrt_det_transpose_mul, hJ, det_stdMatrix]

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

theorem continuous_orthoJac [CompleteSpace M] (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) :
    Continuous (orthoJac p L) := by
  have : orthoJac p L = fun v ↦ |(L : (𝔼 n) →L[ℝ] (𝔼 n)).det| * √(expGram p v).det :=
    funext (orthoJac_eq p L)
  rw [this]
  exact continuous_const.mul (continuous_sqrt_det_expGram p)

/-! ### Cut times and the polar density -/

/-- The cut time truncated at `R`, as a real number: `min (c(θ), R)` (`0` if `R ≤ 0`). -/
def truncCutTime (p : M) (θ : 𝔼 n) (R : ℝ) : ℝ :=
  (min (cutTime p θ) (ENNReal.ofReal R)).toReal

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
theorem lt_truncCutTime_iff {θ : 𝔼 n} {R t : ℝ} (ht : 0 < t) :
    t < truncCutTime p θ R ↔ ENNReal.ofReal t < cutTime p θ ∧ t < R := by
  rw [truncCutTime, ← ENNReal.ofReal_lt_iff_lt_toReal ht.le
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)), lt_min_iff,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]

/-- The **polar volume density** `t^{n-1} · orthoJac p L (t L θ)`. -/
def polarDensity (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) (θ : 𝔼 n) (t : ℝ) : ℝ :=
  t ^ (n - 1) * orthoJac p L (t • L θ)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- Membership in the radial interior in polar coordinates. -/
theorem smul_mem_preimage_iff [CompleteSpace M] (hL : IsOrthonormalCoord p L) {θ : 𝔼 n}
    (hθ : ‖θ‖ = 1) {t : ℝ} (ht : 0 < t) {A : Set M} (R : ℝ) :
    L (t • θ) ∈ segInt (𝔼 n) p ∩ (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) ⁻¹' A ∩
        tangentBall (𝔼 n) p R ↔
      t ∈ Ioo 0 (truncCutTime p (L θ) R) ∧ expMap (E := 𝔼 n) p (t • L θ) ∈ A := by
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  have hn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (t • L θ : 𝔼 n) = t := tnorm_unit_smul p hu ht.le
  have h1 := smul_mem_segInt_iff (E := 𝔼 n) (p := p) (θ := L θ) ht
  have h2 := lt_truncCutTime_iff (p := p) (θ := L θ) (R := R) ht
  have h3 : (t • L θ : 𝔼 n) ∈ tangentBall (𝔼 n) p R ↔ t < R := by
    exact (mem_tangentBall_iff_norm (E := 𝔼 n)).trans (by rw [hn])
  rw [map_smul]
  constructor
  · rintro ⟨⟨hI, hA⟩, hB⟩
    exact ⟨⟨ht, h2.mpr ⟨h1.mp hI, h3.mp hB⟩⟩, hA⟩
  · rintro ⟨⟨-, hc⟩, hA⟩
    obtain ⟨hc1, hc2⟩ := h2.mp hc
    exact ⟨⟨h1.mpr hc1, hA⟩, h3.mpr hc2⟩

/-! ### The polar volume formula -/

variable [MeasurableSpace M] [BorelSpace M]

/-- **BG4: the Riemannian volume in polar coordinates.** For a complete connected Riemannian
`n`-manifold (`n > 0`), `p : M`, orthonormal coordinates `L` on `T_pM`, a measurable `A ⊆ M` and
`R : ℝ`,
`μ (A ∩ B(p, R)) = ∫⁻_{θ ∈ S^{n-1}} ∫⁻_{t ∈ (0, min(c(Lθ), R))} 1_A(exp_p(t Lθ)) · J(θ, t) dt dσ(θ)`
with `J = polarDensity p L` (`= t^{n-1} |det D exp_p(t Lθ)|` in orthonormal bases), `c = cutTime p`,
`σ = volume.toSphere`. -/
theorem measure_inter_eball_eq_polar [CompleteSpace M] [ConnectedSpace M] (hn : 0 < n)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (hL : IsOrthonormalCoord p L) {A : Set M}
    (hA : MeasurableSet A) (R : ℝ) :
    μ (A ∩ Metric.eball p (ENNReal.ofReal R)) =
      ∫⁻ θ : sphere (0 : 𝔼 n) 1, (∫⁻ t in Ioo 0 (truncCutTime p (L θ) R),
        A.indicator 1 (expMap (E := 𝔼 n) p (t • L θ)) *
          ENNReal.ofReal (polarDensity p L θ t)) ∂(volume : Measure (𝔼 n)).toSphere := by
  set f : (𝔼 n) → M := fun v ↦ expMap (E := 𝔼 n) p v with hf
  have hcont : Continuous f := continuous_expMap_fiber p
  set S := segInt (𝔼 n) p ∩ f ⁻¹' A ∩ tangentBall (𝔼 n) p R with hS
  have hSm : MeasurableSet S :=
    ((measurableSet_segInt p).inter (hcont.measurable hA)).inter
      (isOpen_tangentBall p R).measurableSet
  have hSL : MeasurableSet (L ⁻¹' S) := L.continuous.measurable hSm
  set g : (𝔼 n) → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (orthoJac p L (L a)) with hg
  have hgm : Measurable g :=
    ((continuous_orthoJac p L).comp L.continuous).measurable.ennreal_ofReal
  rw [measure_inter_eball_eq_lintegral hμ p hA R, ← lintegral_indicator hSm,
    lintegral_eq_lintegral_comp_orthoCoord L]
  have h1 : ∀ a, ENNReal.ofReal |(L : (𝔼 n) →L[ℝ] (𝔼 n)).det| *
      S.indicator (fun v ↦ ENNReal.ofReal √(expGram p v).det) (L a) = (L ⁻¹' S).indicator g a := by
    intro a
    by_cases ha : L a ∈ S
    · rw [indicator_of_mem ha, indicator_of_mem (show a ∈ L ⁻¹' S from ha),
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      simp only [hg, orthoJac_eq]
    · rw [indicator_of_notMem ha, indicator_of_notMem (show a ∉ L ⁻¹' S from ha), mul_zero]
  rw [lintegral_congr h1, lintegral_eq_lintegral_sphere hn (hgm.indicator hSL)]
  refine lintegral_congr fun θ ↦ ?_
  have hθ : ‖(θ : 𝔼 n)‖ = 1 := by simp
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht]
    have hiff := smul_mem_preimage_iff hL hθ ht (A := A) R
    by_cases hmem : (t • (θ : 𝔼 n)) ∈ L ⁻¹' S
    · obtain ⟨htI, htA⟩ := hiff.mp hmem
      rw [indicator_of_mem hmem, indicator_of_mem htI, indicator_of_mem htA, Pi.one_apply,
        one_mul, polarDensity, ENNReal.ofReal_mul (pow_nonneg (le_of_lt ht) _)]
      simp only [hg, map_smul]
    · rw [indicator_of_notMem hmem, mul_zero]
      by_cases htI : t ∈ Ioo 0 (truncCutTime p (L θ) R)
      · rw [indicator_of_mem htI]
        have htA : expMap (E := 𝔼 n) p (t • L θ) ∉ A := fun h ↦ hmem (hiff.mpr ⟨htI, h⟩)
        rw [indicator_of_notMem htA, zero_mul]
      · rw [indicator_of_notMem htI]
  · rw [indicator_of_notMem ht]
    have htI : t ∉ Ioo 0 (truncCutTime p (L θ) R) := fun h ↦ ht h.1
    rw [indicator_of_notMem htI]

/-! ### The polar density is the Jacobi density of BG3 -/

theorem euclidean_eq_sum_single {n : ℕ} (x : 𝔼 n) : x = ∑ i, x i • stdVec i := by
  ext j
  simp [stdVec, Pi.single_apply]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Link with BG3**: for a unit `θ` and an orthonormal family `w ⊥ L θ` of `(T_pM, g_p)`
(`n = m + 1`), the polar density is the Jacobi density `√det G(t)` of `JacobiRiccati`:
`polarDensity p L θ t = jacobiDensity p (L θ) w t` for `t > 0`. -/
theorem polarDensity_eq_jacobiDensity [CompleteSpace M] (hL : IsOrthonormalCoord p L) {m : ℕ}
    (hnm : n = m + 1) {θ : 𝔼 n} (hθ : ‖θ‖ = 1) {w : Fin m → 𝔼 n}
    (hw : ∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (w i) (w j) = if i = j then 1 else 0)
    (hwθ : ∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (L θ) (w i) = 0) {t : ℝ} (ht : 0 < t) :
    polarDensity p L θ t = jacobiDensity (E := 𝔼 n) p (L θ) w t := by
  subst hnm
  have hθ' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (L θ) = 1 := by
    rw [hL θ θ, real_inner_self_eq_norm_sq, hθ, one_pow]
  have hdom : t ∈ geodesicDomain p (L θ) := by rw [geodesicDomain_eq_univ]; trivial
  rw [jacobiDensity_eq_jacobian hθ' hwθ hdom ht, polarDensity, Nat.add_sub_cancel]
  congr 1
  set v : 𝔼 (m + 1) := t • L θ with hv
  set F : Fin (m + 1) → 𝔼 (m + 1) := Fin.cons (L θ) w with hF
  set O : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i k ↦ (L.symm (F k)) i with hO
  set u : Fin (m + 1) → TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p v) :=
    fun i ↦ dExp p v (L (stdVec i)) with hu
  have hFexp : ∀ k, F k = ∑ i, O i k • L (stdVec i) := fun k ↦ by
    conv_lhs => rw [← L.apply_symm_apply (F k), euclidean_eq_sum_single (L.symm (F k))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ L.map_smul _ _
  have hdF : ∀ k, dExp p v (F k) = ∑ i, O i k • u i := fun k ↦
    (congrArg (dExp p v) (hFexp k)).trans ((map_sum (dExp p v) _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ (dExp p v).map_smul _ _))
  have hON : ∀ k l, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (F k) (F l) =
      if k = l then 1 else 0 := by
    intro k l
    refine Fin.cases ?_ (fun k' ↦ ?_) k <;> refine Fin.cases ?_ (fun l' ↦ ?_) l
    · simp only [hF, Fin.cons_zero, ↓reduceIte]; exact hθ'
    · simp only [hF, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero l').symm, ↓reduceIte]
      exact hwθ l'
    · simp only [hF, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero k', ↓reduceIte]
      exact (@real_inner_comm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ _ (L θ) (w k')).trans (hwθ k')
    · simp only [hF, Fin.cons_succ, Fin.succ_inj]; exact hw k' l'
  have hOO : Oᵀ * O = 1 := by
    ext k l
    have h1 := hL (L.symm (F k)) (L.symm (F l))
    rw [L.apply_symm_apply, L.apply_symm_apply, hON] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, h1]
    simp only [Matrix.transpose_apply, hO, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hG : gram ℝ (fun k : Fin (m + 1) ↦ (dExp p v (F k) :
      TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p v))) =
      Oᵀ * Matrix.of (fun i j ↦ @inner ℝ
        (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p v)) _ (u i) (u j)) * O := by
    have h2 := gram_sum_smul
      (V := TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p v)) u O
    refine Eq.trans ?_ h2
    ext i j
    rw [gram_apply, Matrix.of_apply]
    exact congrArg₂ (@inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p v)) _)
      (hdF i) (hdF j)
  have hdet : (Oᵀ * Matrix.of (fun i j ↦ @inner ℝ
      (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p v)) _ (u i) (u j)) * O).det =
      (Matrix.of (fun i j ↦ @inner ℝ
        (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p v)) _ (u i) (u j))).det := by
    have h := congrArg Matrix.det hOO
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    linear_combination (Matrix.of (fun i j ↦ @inner ℝ
      (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p v)) _ (u i) (u j))).det * h
  rw [hG, hdet]
  rfl

end IntermediateCurvature
