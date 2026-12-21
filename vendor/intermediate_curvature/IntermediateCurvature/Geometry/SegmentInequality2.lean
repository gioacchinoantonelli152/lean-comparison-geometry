module

public import IntermediateCurvature.Geometry.SegmentInequality
public import IntermediateCurvature.Geometry.PolarVolume

/-!
# Segment inequality, part 2: segments off the cut locus and polar integration (P8)

* `eqOn_expMap_of_mem_segInt`: **uniqueness of minimizers off the cut locus** — if `v ∈ segInt`,
  every unit-speed shortest path from `p` to `exp_p v` is the radial geodesic (broken-geodesic
  argument of `injOn_expMap_segInt`, with an arbitrary shortest path in place of the second ray);
* `segmentIntegral_le_add_of_mem_segInt`: hence `F(p, y) ≤ F_{[0,½]}(p, y) + F_{[½,1]}(p, y)` for
  `y ∈ exp_p(segInt)`;
* `measure_compl_expMap_segInt`: `μ (M \ exp_p(segInt)) = 0`;
* `lintegral_eball_eq_lintegral_segInt`: `∫_{B(p,R)} φ dμ = ∫_{segInt ∩ B_R} √det expGram · φ∘exp_p`
  for measurable `φ` (function form of BG4 (1));
* `lintegral_segInt_eq_polar`: polar coordinates for `∫_{segInt ∩ B_R} √det expGram · h`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal Pointwise RealInnerProductSpace

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] {p : M}

/-- **Uniqueness of shortest paths off the cut locus.** If `v ∈ segInt`, `D = ‖v‖ > 0` and `σ` is
a unit-speed shortest path on `[0, D]` from `p` to `exp_p v`, then `σ τ = exp_p(τ D⁻¹ v)`. -/
theorem eqOn_expMap_of_mem_segInt [CompleteSpace M] {v : E} (hv : v ∈ segInt E p)
    (hD : 0 < @norm (TangentSpace 𝓘(ℝ, E) p) _ v) {σ : ℝ → M} (hσ0 : σ 0 = p)
    (hσ : ∀ s ∈ Icc 0 (@norm (TangentSpace 𝓘(ℝ, E) p) _ v),
      ∀ t ∈ Icc 0 (@norm (TangentSpace 𝓘(ℝ, E) p) _ v),
        edist (σ s) (σ t) = ENNReal.ofReal |s - t|)
    (hσD : σ (@norm (TangentSpace 𝓘(ℝ, E) p) _ v) = expMap (E := E) p v) :
    ∀ τ ∈ Icc 0 (@norm (TangentSpace 𝓘(ℝ, E) p) _ v),
      σ τ = expMap (E := E) p (τ • ((@norm (TangentSpace 𝓘(ℝ, E) p) _ v)⁻¹ • v) : E) := by
  set D := @norm (TangentSpace 𝓘(ℝ, E) p) _ v with hDdef
  set θ₁ : E := D⁻¹ • v with hθ₁
  have hu₁ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ₁ = 1 := by
    rw [hθ₁, tnorm_smul, abs_of_pos (inv_pos.mpr hD), ← hDdef, inv_mul_cancel₀ hD.ne']
  have hv₁θ : v = D • θ₁ := by rw [hθ₁, smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
  obtain ⟨s, hs, hsv⟩ := hv
  set D' := s * D with hD'
  have hDD' : D < D' := by rw [hD']; nlinarith
  have hT₁ : (D' • θ₁ : E) ∈ segDom E p := by
    rw [hD', ← smul_smul, ← hv₁θ]; exact hsv
  have hq : σ D = expMap (E := E) p (D • θ₁ : E) := by rw [← hv₁θ]; exact hσD
  -- the broken curve
  set σ' : ℝ → M := fun τ ↦ if τ ≤ D then σ τ else expMap (E := E) p (τ • θ₁ : E) with hσ'
  have hσ'₂ : ∀ τ, τ ≤ D → σ' τ = σ τ := fun τ hτ ↦ by simp only [hσ', hτ, ↓reduceIte]
  have hσ'₁ : ∀ τ, D ≤ τ → σ' τ = expMap (E := E) p (τ • θ₁ : E) := fun τ hτ ↦ by
    rcases hτ.lt_or_eq with h | h
    · simp only [hσ', not_le.mpr h, ↓reduceIte]
    · rw [← h, hσ'₂ D le_rfl, hq]
  have ray₁ := fun {a b : ℝ} (ha : a ∈ Icc 0 D') (hb : b ∈ Icc 0 D') ↦
    edist_expMap_smul_of_mem_segDom hu₁ hT₁ ha hb
  have hσsp : ∀ a ∈ Icc 0 D', ∀ b ∈ Icc 0 D', edist (σ' a) (σ' b) = ENNReal.ofReal |a - b| := by
    intro a ha b hb
    wlog hab : a ≤ b generalizing a b
    · rw [edist_comm, abs_sub_comm]
      exact this b hb a ha (le_of_not_ge hab)
    by_cases hbD : b ≤ D
    · rw [hσ'₂ a (hab.trans hbD), hσ'₂ b hbD]
      exact hσ a ⟨ha.1, hab.trans hbD⟩ b ⟨ha.1.trans hab, hbD⟩
    by_cases haD : D ≤ a
    · rw [hσ'₁ a haD, hσ'₁ b (haD.trans hab)]
      exact ray₁ ha hb
    push Not at hbD haD
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hqa : edist (σ' a) (σ' D) = ENNReal.ofReal (D - a) := by
      rw [hσ'₂ a haD.le, hσ'₂ D le_rfl, hσ a ⟨ha.1, haD.le⟩ D ⟨hD.le, le_rfl⟩,
        abs_sub_comm, abs_of_nonneg (by linarith)]
    have hqb : edist (σ' D) (σ' b) = ENNReal.ofReal (b - D) := by
      rw [hσ'₁ D le_rfl, hσ'₁ b hbD.le, ray₁ ⟨hD.le, hDD'.le⟩ hb,
        abs_sub_comm, abs_of_nonneg (by linarith)]
    have hpa : edist p (σ' a) = ENNReal.ofReal a := by
      rw [hσ'₂ a haD.le, ← hσ0, hσ 0 ⟨le_rfl, hD.le⟩ a ⟨ha.1, haD.le⟩, zero_sub, abs_neg,
        abs_of_nonneg ha.1]
    have hpb : edist p (σ' b) = ENNReal.ofReal b := by
      rw [hσ'₁ b hbD.le]
      exact edist_expMap_smul_eq_of_mem_segDom hu₁ hT₁ hb
    refine le_antisymm ?_ ?_
    · calc edist (σ' a) (σ' b) ≤ edist (σ' a) (σ' D) + edist (σ' D) (σ' b) :=
            edist_triangle _ _ _
        _ = ENNReal.ofReal (b - a) := by
          rw [hqa, hqb, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          ring_nf
    · refine ofReal_sub_le_of_le_add ha.1 hpa.le ?_
      rw [← hpb]
      exact edist_triangle _ _ _
  have hρsp : ∀ a ∈ Icc 0 D', ∀ b ∈ Icc 0 D',
      edist (expMap (E := E) p ((D' - a) • θ₁ : E)) (expMap (E := E) p ((D' - b) • θ₁ : E)) =
        ENNReal.ofReal |a - b| := by
    intro a ha b hb
    rw [ray₁ ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩]
    congr 1
    rw [show D' - a - (D' - b) = -(a - b) by ring, abs_neg]
  have hσrsp : ∀ a ∈ Icc 0 D', ∀ b ∈ Icc 0 D', edist (σ' (D' - a)) (σ' (D' - b)) =
      ENNReal.ofReal |a - b| := by
    intro a ha b hb
    rw [hσsp _ ⟨by linarith [ha.2], by linarith [ha.1]⟩ _ ⟨by linarith [hb.2], by linarith [hb.1]⟩]
    congr 1
    rw [show D' - a - (D' - b) = -(a - b) by ring, abs_neg]
  have hagree := eqOn_of_isShortestPath E (hD.trans hDD') (sub_pos.mpr hDD') hσrsp hρsp
    (fun τ hτ ↦ hσ'₁ _ (by linarith [hτ.2.trans (min_le_left _ _)]))
  intro τ hτ
  have := hagree (show D' - τ ∈ Icc 0 D' from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  simp only [sub_sub_cancel] at this
  rw [← hσ'₂ τ hτ.2]
  exact this

/-- **Splitting off the cut locus**: for `y = exp_p v` with `v ∈ segInt`,
`F(p, y) ≤ F_{[0,½]}(p, y) + F_{[½,1]}(p, y)`. -/
theorem segmentIntegral_le_add_of_mem_segInt [CompleteSpace M] (f : M → ℝ≥0∞) {v : E}
    (hv : v ∈ segInt E p) :
    segmentIntegral f p (expMap (E := E) p v) ≤
      segPartInf f 0 (1 / 2) p (expMap (E := E) p v) +
        segPartInf f (1 / 2) 1 p (expMap (E := E) p v) := by
  set D := @norm (TangentSpace 𝓘(ℝ, E) p) _ v with hDdef
  have hd : edist p (expMap (E := E) p v) = ENNReal.ofReal D := segInt_subset_segDom hv
  have hDt : (edist p (expMap (E := E) p v)).toReal = D := by
    rw [hd, ENNReal.toReal_ofReal (tnorm_nonneg p v)]
  rcases (tnorm_nonneg p v).lt_or_eq with hD | hD
  swap
  · -- `v = 0`
    have hv0 : v = 0 := (tnorm_eq_zero p).mp hD.symm
    have hy : expMap (E := E) p v = p := by rw [hv0]; exact expMap_zero p
    rw [hy]
    have hpp : (edist p p).toReal = 0 := by simp
    refine segmentIntegral_le_add_of_unique (γ₀ := fun _ ↦ p) ⟨rfl, rfl, ?_⟩ ?_
    · intro s hs t ht
      rw [hpp] at hs ht
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      simp [hs0, ht0]
    · intro γ hγ t ht
      rw [hpp] at ht
      rw [le_antisymm ht.2 ht.1]
      exact hγ.1
  set θ : E := D⁻¹ • v with hθ
  have hu : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1 := by
    rw [hθ, tnorm_smul, abs_of_pos (inv_pos.mpr hD), ← hDdef, inv_mul_cancel₀ hD.ne']
  have hvθ : (D • θ : E) = v := by rw [hθ, smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
  have hT : (D • θ : E) ∈ segDom E p := by rw [hvθ]; exact segInt_subset_segDom hv
  have hγ₀ : IsUnitSegment p (expMap (E := E) p v) (fun t ↦ expMap (E := E) p (t • θ : E)) := by
    refine ⟨expMap_zero_smul p θ, ?_, ?_⟩
    · simp only [hDt]
      rw [hvθ]
    · intro s hs t ht
      rw [hDt] at hs ht
      exact edist_expMap_smul_of_mem_segDom hu hT hs ht
  refine segmentIntegral_le_add_of_unique hγ₀ fun γ hγ t ht ↦ ?_
  obtain ⟨h0, h1, h2⟩ := hγ
  rw [hDt] at h1 h2 ht
  exact eqOn_expMap_of_mem_segInt hv hD h0 h2 h1 t ht

end Generic

section Polar

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- Every point outside `exp_p(segInt)` is the image of the radial boundary `segDom \ segInt`. -/
theorem compl_expMap_segInt_subset [CompleteSpace M] [ConnectedSpace M] (p : M) :
    {y : M | ¬ ∃ v ∈ segInt (𝔼 n) p, expMap (E := 𝔼 n) p v = y} ⊆
      (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) '' (segDom (𝔼 n) p \ segInt (𝔼 n) p) := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 n) p y
  exact ⟨v, ⟨hv, fun hvI ↦ hy ⟨v, hvI, rfl⟩⟩, rfl⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- **Almost every point is reached through the radial interior**: `μ (M \ exp_p(segInt)) = 0`. -/
theorem measure_compl_expMap_segInt [CompleteSpace M] [ConnectedSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) :
    μ {y : M | ¬ ∃ v ∈ segInt (𝔼 n) p, expMap (E := 𝔼 n) p v = y} = 0 :=
  measure_mono_null (compl_expMap_segInt_subset p) (measure_expMap_segDom_diff_segInt hμ p)

/-- **Integration over a ball in exponential coordinates** (function form of BG4 (1)): for
measurable `φ ≥ 0`,
`∫_{B(p,R)} φ dμ = ∫_{segInt ∩ B_R(0)} √det (expGram p v) · φ (exp_p v) dv`. -/
theorem lintegral_eball_eq_lintegral_segInt [CompleteSpace M] [ConnectedSpace M]
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (p : M) {φ : M → ℝ≥0∞}
    (hφ : Measurable φ) (R : ℝ) :
    ∫⁻ y in Metric.eball p (ENNReal.ofReal R), φ y ∂μ =
      ∫⁻ v in segInt (𝔼 n) p ∩ tangentBall (𝔼 n) p R,
        ENNReal.ofReal √(expGram p v).det * φ (expMap (E := 𝔼 n) p v) := by
  set f : (𝔼 n) → M := fun v ↦ expMap (E := 𝔼 n) p v with hf
  have hcont : Continuous f := continuous_expMap_fiber p
  set S := segInt (𝔼 n) p ∩ tangentBall (𝔼 n) p R with hS
  have hSm : MeasurableSet S :=
    (measurableSet_segInt p).inter (isOpen_tangentBall p R).measurableSet
  set ρ : (𝔼 n) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal √(expGram p v).det with hρ
  have hρm : Measurable ρ := (continuous_sqrt_det_expGram p).measurable.ennreal_ofReal
  have hmeas : μ.restrict (Metric.eball p (ENNReal.ofReal R)) =
      Measure.map f ((volume.restrict S).withDensity ρ) := by
    ext A hA
    have hAm : MeasurableSet (f ⁻¹' A) := hcont.measurable hA
    rw [Measure.restrict_apply hA, Measure.map_apply hcont.measurable hA,
      withDensity_apply _ hAm, Measure.restrict_restrict hAm,
      measure_inter_eball_eq_lintegral hμ p hA R]
    have hset : segInt (𝔼 n) p ∩ f ⁻¹' A ∩ tangentBall (𝔼 n) p R = f ⁻¹' A ∩ S := by
      ext v
      simp only [hS, mem_inter_iff, mem_preimage]
      tauto
    rw [hset]
  rw [hmeas, lintegral_map hφ hcont.measurable]
  exact lintegral_withDensity_eq_lintegral_mul _ hρm (hφ.comp hcont.measurable)

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Polar coordinates on the radial interior**: for measurable `h ≥ 0` on `T_pM ≅ 𝔼 n`,
`∫_{segInt ∩ B_R} √det expGram · h = ∫_{S^{n-1}} ∫_0^{min(c(Lθ),R)} h(t Lθ) J(θ,t) dt dσ(θ)`. -/
theorem lintegral_segInt_eq_polar [CompleteSpace M] (hn : 0 < n) {p : M}
    {L : (𝔼 n) ≃L[ℝ] (𝔼 n)} (hL : IsOrthonormalCoord p L) {h : (𝔼 n) → ℝ≥0∞}
    (hh : Measurable h) (R : ℝ) :
    ∫⁻ v in segInt (𝔼 n) p ∩ tangentBall (𝔼 n) p R, ENNReal.ofReal √(expGram p v).det * h v =
      ∫⁻ θ : sphere (0 : 𝔼 n) 1, (∫⁻ t in Ioo 0 (truncCutTime p (L θ) R),
        h (t • L θ) * ENNReal.ofReal (polarDensity p L θ t)) ∂(volume : Measure (𝔼 n)).toSphere := by
  set S := segInt (𝔼 n) p ∩ tangentBall (𝔼 n) p R with hS
  have hSm : MeasurableSet S :=
    (measurableSet_segInt p).inter (isOpen_tangentBall p R).measurableSet
  have hSL : MeasurableSet (L ⁻¹' S) := L.continuous.measurable hSm
  set g : (𝔼 n) → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (orthoJac p L (L a)) * h (L a) with hg
  have hgm : Measurable g :=
    ((continuous_orthoJac p L).comp L.continuous).measurable.ennreal_ofReal.mul
      (hh.comp L.continuous.measurable)
  rw [← lintegral_indicator hSm, lintegral_eq_lintegral_comp_orthoCoord L]
  have h1 : ∀ a, ENNReal.ofReal |(L : (𝔼 n) →L[ℝ] (𝔼 n)).det| *
      S.indicator (fun v ↦ ENNReal.ofReal √(expGram p v).det * h v) (L a) =
        (L ⁻¹' S).indicator g a := by
    intro a
    by_cases ha : L a ∈ S
    · rw [indicator_of_mem ha, indicator_of_mem (show a ∈ L ⁻¹' S from ha), ← mul_assoc,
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
    have hiff : (t • (θ : 𝔼 n)) ∈ L ⁻¹' S ↔ t ∈ Ioo 0 (truncCutTime p (L θ) R) := by
      have := smul_mem_preimage_iff hL hθ ht (A := (univ : Set M)) R
      simp only [preimage_univ, inter_univ, mem_univ, and_true] at this
      exact this
    by_cases hmem : (t • (θ : 𝔼 n)) ∈ L ⁻¹' S
    · rw [indicator_of_mem hmem, indicator_of_mem (hiff.mp hmem), polarDensity,
        ENNReal.ofReal_mul (pow_nonneg (le_of_lt ht) _)]
      simp only [hg, map_smul]
      ring
    · rw [indicator_of_notMem hmem, mul_zero, indicator_of_notMem (mt hiff.mpr hmem)]
  · rw [indicator_of_notMem ht,
      indicator_of_notMem (fun hh : t ∈ Ioo 0 (truncCutTime p (L θ) R) ↦ ht hh.1)]

end Polar

end IntermediateCurvature
