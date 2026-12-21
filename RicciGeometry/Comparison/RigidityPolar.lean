module

public import RicciGeometry.Comparison.RigidityRay
public import RicciGeometry.Comparison.CutTimeContinuous
public import RicciGeometry.Comparison.ModelBall
public import RicciGeometry.Cone.PolarPerimeter
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# A constant polar ratio forces a model ball (Bishop–Gromov rigidity)

Lecture notes, proof of Theorem 8.5, equality clauses (pp. 47–49).

* `isModelBall_of_polarPerimeter_div_const`: if the polar ratio `P_pol(t) / s(t)` is a nonzero
  constant `Q` on `(a, b)`, `0 ≤ a < b`, `b` below the model radius, then `exp_p ∘ L'` realises
  `B_b(p)` as the model ball, for every orthonormal `L'`.

Route: per-ray monotone quotients `f_θ(t) = 1[t < c] J/sn^m ∈ [0, 1]` have
`σ`-integral independent of `t`, so they agree `σ`-a.e. (`polarRatio_ae_eq`); the cut time is
continuous, so `{c ≥ b}` and `{c ≤ a}` are closed, cover the connected sphere up to an open
null set (empty), and `{c ≤ a}` is excluded by `Q ≠ 0`; then the equalities hold for every ray by
continuity of `θ ↦ J(θ, t)`, ray rigidity gives `G = sn² · 1` and the model ball lemma
`isModelBall_of_cutTime_of_jacobiGram` concludes.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Polar

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

/-- The normalised polar weight `1[0 < t < c(Lθ)] · J(θ, t) / sn_κ(t)^m`. -/
def polarRatio (p : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))) (κ t : ℝ)
    (θ : sphere (0 : 𝔼 (m + 1)) 1) : ℝ≥0∞ :=
  {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧ ENNReal.ofReal t < cutTime p (L θ)}.indicator
    (fun θ ↦ ENNReal.ofReal (polarDensity p L θ t / sn κ t ^ m)) θ

theorem norm_sphere_eq_one (θ : sphere (0 : 𝔼 (m + 1)) 1) : ‖(θ : 𝔼 (m + 1))‖ = 1 := by simp

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
theorem polarDensity_nonneg {θ : 𝔼 (m + 1)} {t : ℝ} (ht : 0 < t) : 0 ≤ polarDensity p L θ t :=
  mul_nonneg (pow_nonneg ht.le _) (orthoJac_nonneg p L _)

theorem polarRatio_anti [CompleteSpace M] {κ : ℝ} (hm : 0 < m)
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {t₁ t₂ : ℝ} (h₁ : 0 < t₁)
    (h₁₂ : t₁ ≤ t₂) (θ : sphere (0 : 𝔼 (m + 1)) 1) :
    polarRatio p L κ t₂ θ ≤ polarRatio p L κ t₁ θ := by
  unfold polarRatio
  by_cases h2 : 0 < t₂ ∧ ENNReal.ofReal t₂ < cutTime p (L θ)
  · have h1 : 0 < t₁ ∧ ENNReal.ofReal t₁ < cutTime p (L θ) :=
      ⟨h₁, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h₁₂) h2.2⟩
    rw [indicator_of_mem (show θ ∈ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t₂ ∧
      ENNReal.ofReal t₂ < cutTime p (L θ)} from h2),
      indicator_of_mem (show θ ∈ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t₁ ∧
      ENNReal.ofReal t₁ < cutTime p (L θ)} from h1)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨-, hanti, -⟩ := polarDensity_comparison hm hRic hL (norm_sphere_eq_one θ) (t₂ + 1)
    have m1 : t₁ ∈ Ioo 0 (truncCutTime p (L θ) (t₂ + 1)) :=
      ⟨h₁, (lt_truncCutTime_iff h₁).2 ⟨h1.2, by linarith⟩⟩
    have m2 : t₂ ∈ Ioo 0 (truncCutTime p (L θ) (t₂ + 1)) :=
      ⟨h2.1, (lt_truncCutTime_iff h2.1).2 ⟨h2.2, by linarith⟩⟩
    exact hanti m1 m2 h₁₂
  · rw [indicator_of_notMem (show θ ∉ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t₂ ∧
      ENNReal.ofReal t₂ < cutTime p (L θ)} from h2)]
    exact bot_le

theorem polarRatio_le_one [CompleteSpace M] {κ : ℝ} (hm : 0 < m)
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) (t : ℝ)
    (θ : sphere (0 : 𝔼 (m + 1)) 1) : polarRatio p L κ t θ ≤ 1 := by
  unfold polarRatio
  by_cases h2 : 0 < t ∧ ENNReal.ofReal t < cutTime p (L θ)
  · rw [indicator_of_mem (show θ ∈ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧
      ENNReal.ofReal t < cutTime p (L θ)} from h2)]
    obtain ⟨hsn, -, hle⟩ := polarDensity_comparison hm hRic hL (norm_sphere_eq_one θ) (t + 1)
    have m2 : t ∈ Ioo 0 (truncCutTime p (L θ) (t + 1)) :=
      ⟨h2.1, (lt_truncCutTime_iff h2.1).2 ⟨h2.2, by linarith⟩⟩
    refine ENNReal.ofReal_le_one.2 ?_
    exact (div_le_one (pow_pos (hsn t m2) m)).2 (hle t m2)
  · rw [indicator_of_notMem (show θ ∉ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧
      ENNReal.ofReal t < cutTime p (L θ)} from h2)]
    exact bot_le

/-- Before the cut time the polar density is positive. -/
theorem polarDensity_pos [CompleteSpace M] (hL : IsOrthonormalCoord p L) {θ : 𝔼 (m + 1)}
    (hθ : ‖θ‖ = 1) {t : ℝ} (ht : 0 < t) (hc : ENNReal.ofReal t < cutTime p (L θ)) :
    0 < polarDensity p L θ t := by
  have hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
  have hu' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (L θ) = 1 := by
    rw [hL θ θ, real_inner_self_eq_norm_sq, hθ, one_pow]
  obtain ⟨w, hw, hwθ⟩ := exists_orthonormal_frame p hu
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨s, hs, hsv⟩ := (smul_mem_segInt_iff (E := 𝔼 (m + 1)) (p := p) ht).mpr hc
  rw [smul_smul] at hsv
  have hdet := det_jacobiGram_pos hdim hu hw hwθ hsv ⟨ht, lt_mul_left ht hs⟩
  rw [polarDensity_eq_jacobiDensity hL rfl hθ hw hwθ ht, jacobiDensity]
  exact Real.sqrt_pos.2 hdet

theorem continuous_polarDensity_sphere [CompleteSpace M] (t : ℝ) :
    Continuous fun θ : sphere (0 : 𝔼 (m + 1)) 1 ↦ polarDensity p L θ t := by
  unfold polarDensity
  have h : Continuous fun θ : sphere (0 : 𝔼 (m + 1)) 1 ↦ t • L (θ : 𝔼 (m + 1)) :=
    (L.continuous.comp continuous_subtype_val).const_smul t
  exact continuous_const.mul ((continuous_orthoJac p L).comp h)

theorem continuous_cutTime_sphere [CompleteSpace M] [ConnectedSpace M] :
    Continuous fun θ : sphere (0 : 𝔼 (m + 1)) 1 ↦ cutTime p (L θ) :=
  (continuous_cutTime p).comp (L.continuous.comp continuous_subtype_val)

theorem measurable_polarRatio [CompleteSpace M] [ConnectedSpace M] (κ t : ℝ) :
    Measurable (polarRatio p L κ t) := by
  unfold polarRatio
  refine Measurable.indicator ?_ ?_
  · exact ENNReal.measurable_ofReal.comp
      ((((continuous_polarDensity_sphere (p := p) (L := L) t).div_const _)).measurable)
  · by_cases ht : 0 < t
    · simp only [ht, true_and]
      exact (isOpen_lt continuous_const continuous_cutTime_sphere).measurableSet
    · simp [ht]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- The `σ`-integral of the normalised weight is the polar ratio times the area of the sphere. -/
theorem lintegral_polarRatio_eq {κ t : ℝ} (hsn : 0 < sn κ t) {Q : ℝ≥0∞}
    (h : polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) = Q) :
    ∫⁻ θ, polarRatio p L κ t θ ∂(volume : Measure (𝔼 (m + 1))).toSphere =
      Q * ENNReal.ofReal (sphereArea (m + 1)) := by
  have hA : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.add_one_pos m)
  have hspos : 0 < sn κ t ^ m := pow_pos hsn m
  have hs : ENNReal.ofReal (modelArea (m + 1) κ t) =
      ENNReal.ofReal (sphereArea (m + 1)) * ENNReal.ofReal (sn κ t ^ m) := by
    rw [← ENNReal.ofReal_mul hA.le]; simp [modelArea]
  have hP : polarPerimeter p L t =
      ENNReal.ofReal (sn κ t ^ m) * ∫⁻ θ, polarRatio p L κ t θ
        ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ ↦ ?_
    unfold polarRatio
    by_cases h2 : 0 < t ∧ ENNReal.ofReal t < cutTime p (L θ)
    · rw [indicator_of_mem (show θ ∈ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧
        ENNReal.ofReal t < cutTime p (L θ)} from h2),
        indicator_of_mem (show θ ∈ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧
        ENNReal.ofReal t < cutTime p (L θ)} from h2), ← ENNReal.ofReal_mul hspos.le]
      congr 1
      field_simp
    · rw [indicator_of_notMem (show θ ∉ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧
        ENNReal.ofReal t < cutTime p (L θ)} from h2),
        indicator_of_notMem (show θ ∉ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧
        ENNReal.ofReal t < cutTime p (L θ)} from h2), mul_zero]
  have hne0 : ENNReal.ofReal (sn κ t ^ m) ≠ 0 := (ENNReal.ofReal_pos.2 hspos).ne'
  have hs0 : ENNReal.ofReal (modelArea (m + 1) κ t) ≠ 0 := by
    rw [hs]; exact mul_ne_zero (ENNReal.ofReal_pos.2 hA).ne' hne0
  have h' : polarPerimeter p L t = Q * ENNReal.ofReal (modelArea (m + 1) κ t) := by
    rw [← h, ENNReal.div_mul_cancel hs0 ENNReal.ofReal_ne_top]
  rw [hP, hs] at h'
  have : ENNReal.ofReal (sn κ t ^ m) * ∫⁻ θ, polarRatio p L κ t θ
      ∂(volume : Measure (𝔼 (m + 1))).toSphere =
      ENNReal.ofReal (sn κ t ^ m) * (Q * ENNReal.ofReal (sphereArea (m + 1))) := by
    rw [h']; ring
  have hinv := ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top
  calc ∫⁻ θ, polarRatio p L κ t θ ∂(volume : Measure (𝔼 (m + 1))).toSphere
      = (ENNReal.ofReal (sn κ t ^ m))⁻¹ * ENNReal.ofReal (sn κ t ^ m) *
        ∫⁻ θ, polarRatio p L κ t θ ∂(volume : Measure (𝔼 (m + 1))).toSphere := by
        rw [hinv, one_mul]
    _ = (ENNReal.ofReal (sn κ t ^ m))⁻¹ * (ENNReal.ofReal (sn κ t ^ m) *
        ∫⁻ θ, polarRatio p L κ t θ ∂(volume : Measure (𝔼 (m + 1))).toSphere) := mul_assoc _ _ _
    _ = (ENNReal.ofReal (sn κ t ^ m))⁻¹ * (ENNReal.ofReal (sn κ t ^ m) *
        (Q * ENNReal.ofReal (sphereArea (m + 1)))) := by rw [this]
    _ = Q * ENNReal.ofReal (sphereArea (m + 1)) := by rw [← mul_assoc, hinv, one_mul]

/-- The integral identity makes the monotone weights agree `σ`-a.e. -/
theorem polarRatio_ae_eq [CompleteSpace M] [ConnectedSpace M] {κ : ℝ} (hm : 0 < m)
    (hRic : RicciGE (m + 1) M (m * κ)) (hL : IsOrthonormalCoord p L) {a b : ℝ} {Q' : ℝ≥0∞}
    (ha : 0 ≤ a)
    (hint : ∀ t ∈ Ioo a b, ∫⁻ θ, polarRatio p L κ t θ ∂(volume : Measure (𝔼 (m + 1))).toSphere =
      Q')
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Ioo a b) (h₂ : t₂ ∈ Ioo a b) (h₁₂ : t₁ ≤ t₂) :
    polarRatio p L κ t₂ =ᵐ[(volume : Measure (𝔼 (m + 1))).toSphere] polarRatio p L κ t₁ := by
  refine ae_eq_of_ae_le_of_lintegral_le
    (Eventually.of_forall (polarRatio_anti hm hRic hL (ha.trans_lt h₁.1) h₁₂)) ?_
    (measurable_polarRatio κ t₁).aemeasurable ?_
  · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (polarRatio_le_one hm hRic hL t₂)) ?_)
    rw [lintegral_const, one_mul]
    exact measure_lt_top _ _
  · rw [hint t₁ h₁, hint t₂ h₂]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
theorem polarRatio_eq_of_lt [CompleteSpace M] {κ t : ℝ} (ht : 0 < t)
    {θ : sphere (0 : 𝔼 (m + 1)) 1} (hc : ENNReal.ofReal t < cutTime p (L θ)) :
    polarRatio p L κ t θ = ENNReal.ofReal (polarDensity p L θ t / sn κ t ^ m) := by
  unfold polarRatio
  exact indicator_of_mem (show θ ∈ {θ : sphere (0 : 𝔼 (m + 1)) 1 | 0 < t ∧
    ENNReal.ofReal t < cutTime p (L θ)} from ⟨ht, hc⟩) _

/-- **Core (Bishop–Gromov rigidity).** A positive constant polar ratio on `(a, b)` forces a model
ball of radius `b`. -/
theorem isModelBall_of_polarPerimeter_div_const [CompleteSpace M] [ConnectedSpace M] (hm : 0 < m)
    {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ)) {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}
    (hL : IsOrthonormalCoord p L) {a b : ℝ} {Q : ℝ≥0∞} (ha : 0 ≤ a) (hab : a < b)
    (hb : κ ≤ 0 ∨ b < Real.pi / √κ) (hQ : Q ≠ 0)
    (hconst : ∀ t ∈ Ioo a b, polarPerimeter p L t / ENNReal.ofReal (modelArea (m + 1) κ t) = Q) :
    ∀ L' : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)), IsOrthonormalCoord p L' → IsModelBall κ b p L' := by
  intro L' hL'
  have hdim : Module.finrank ℝ (𝔼 (m + 1)) = m + 1 := finrank_euclideanSpace_fin
  have hb0 : 0 < b := ha.trans_lt hab
  have hsn : ∀ t ∈ Ioo a b, 0 < sn κ t := fun t ht ↦
    sn_pos_of_lt_modelRadius (ha.trans_lt ht.1) (by
      rcases hb with hb | hb
      · exact Or.inl hb
      · exact Or.inr (ht.2.trans hb))
  have hA : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.add_one_pos m)
  have hint : ∀ t ∈ Ioo a b, ∫⁻ θ, polarRatio p L κ t θ ∂(volume : Measure (𝔼 (m + 1))).toSphere =
      Q * ENNReal.ofReal (sphereArea (m + 1)) :=
    fun t ht ↦ lintegral_polarRatio_eq (hsn t ht) (hconst t ht)
  have hQ'0 : Q * ENNReal.ofReal (sphereArea (m + 1)) ≠ 0 :=
    mul_ne_zero hQ (ENNReal.ofReal_pos.2 hA).ne'
  have hae := fun t₁ t₂ (h₁ : t₁ ∈ Ioo a b) (h₂ : t₂ ∈ Ioo a b) (h₁₂ : t₁ ≤ t₂) ↦
    polarRatio_ae_eq hm hRic hL ha hint h₁ h₂ h₁₂
  -- Step 1: the open set `{a < c < b}` is null.
  have hfam : ∀ q : ℚ × ℚ, (volume : Measure (𝔼 (m + 1))).toSphere
      {θ : sphere (0 : 𝔼 (m + 1)) 1 | (a < q.1 ∧ (q.1 : ℝ) < q.2 ∧ (q.2 : ℝ) < b) ∧
        ¬ polarRatio p L κ q.2 θ = polarRatio p L κ q.1 θ} = 0 := by
    intro q
    by_cases hq : a < q.1 ∧ (q.1 : ℝ) < q.2 ∧ (q.2 : ℝ) < b
    · refine measure_mono_null (t := {θ | ¬ polarRatio p L κ q.2 θ = polarRatio p L κ q.1 θ})
        (fun θ hθ ↦ hθ.2) ?_
      have := hae q.1 q.2 ⟨hq.1, hq.2.1.trans hq.2.2⟩ ⟨hq.1.trans hq.2.1, hq.2.2⟩ hq.2.1.le
      rw [Filter.EventuallyEq, ae_iff] at this
      exact this
    · exact measure_mono_null (t := ∅) (fun θ hθ ↦ absurd hθ.1 hq) measure_empty
  have hNopen : IsOpen {θ : sphere (0 : 𝔼 (m + 1)) 1 |
      ENNReal.ofReal a < cutTime p (L θ) ∧ cutTime p (L θ) < ENNReal.ofReal b} :=
    (isOpen_lt continuous_const continuous_cutTime_sphere).inter
      (isOpen_lt continuous_cutTime_sphere continuous_const)
  have hNnull : (volume : Measure (𝔼 (m + 1))).toSphere
      {θ : sphere (0 : 𝔼 (m + 1)) 1 |
        ENNReal.ofReal a < cutTime p (L θ) ∧ cutTime p (L θ) < ENNReal.ofReal b} = 0 := by
    refine measure_mono_null (fun θ hθ ↦ ?_) (measure_iUnion_null hfam)
    obtain ⟨hlo, hhi⟩ := hθ
    have hcf : cutTime p (L θ) ≠ ⊤ := hhi.ne_top
    have har : a < (cutTime p (L θ)).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ha hcf).1 hlo
    have hrb : (cutTime p (L θ)).toReal < b := ENNReal.toReal_lt_of_lt_ofReal hhi
    obtain ⟨q₁, hq₁a, hq₁r⟩ := exists_rat_btwn har
    obtain ⟨q₂, hq₂r, hq₂b⟩ := exists_rat_btwn hrb
    refine Set.mem_iUnion.2 ⟨(q₁, q₂), ⟨hq₁a, hq₁r.trans hq₂r, hq₂b⟩, ?_⟩
    have hq₁pos : 0 < (q₁ : ℝ) := ha.trans_lt hq₁a
    have hq₁c : ENNReal.ofReal q₁ < cutTime p (L θ) := by
      rw [← ENNReal.ofReal_toReal hcf]
      exact (ENNReal.ofReal_lt_ofReal_iff (hq₁pos.trans hq₁r)).2 hq₁r
    have h₂z : polarRatio p L κ q₂ θ = 0 := by
      unfold polarRatio
      refine indicator_of_notMem (fun h' ↦ ?_) _
      have : cutTime p (L θ) ≤ ENNReal.ofReal q₂ := by
        rw [← ENNReal.ofReal_toReal hcf]; exact ENNReal.ofReal_le_ofReal hq₂r.le
      exact absurd h'.2 (not_lt.2 this)
    have h₁pos : 0 < polarRatio p L κ q₁ θ := by
      rw [polarRatio_eq_of_lt hq₁pos hq₁c]
      exact ENNReal.ofReal_pos.2 (div_pos (polarDensity_pos hL (norm_sphere_eq_one θ) hq₁pos hq₁c)
        (pow_pos (hsn q₁ ⟨hq₁a, hq₁r.trans hrb⟩) m))
    intro h
    rw [h₂z] at h
    exact h₁pos.ne h
  have hNempty := (hNopen.measure_eq_zero_iff _).1 hNnull
  have hAB : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1,
      ENNReal.ofReal b ≤ cutTime p (L θ) ∨ cutTime p (L θ) ≤ ENNReal.ofReal a := by
    intro θ
    by_contra hcon
    push Not at hcon
    have : θ ∈ {θ : sphere (0 : 𝔼 (m + 1)) 1 |
        ENNReal.ofReal a < cutTime p (L θ) ∧ cutTime p (L θ) < ENNReal.ofReal b} :=
      ⟨hcon.2, hcon.1⟩
    rw [hNempty] at this
    exact this
  -- Step 2: not all cut times are `≤ a` (`Q ≠ 0`); connectedness of the sphere.
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hnotB : ∃ θ : sphere (0 : 𝔼 (m + 1)) 1, ¬ cutTime p (L θ) ≤ ENNReal.ofReal a := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, polarRatio p L κ ((a + b) / 2) θ = 0 := by
      intro θ
      unfold polarRatio
      refine indicator_of_notMem (fun h' ↦ ?_) _
      have h1 : cutTime p (L θ) ≤ ENNReal.ofReal ((a + b) / 2) :=
        (hcon θ).trans (ENNReal.ofReal_le_ofReal hmid.1.le)
      exact absurd h'.2 (not_lt.2 h1)
    have := hint _ hmid
    simp only [hz, lintegral_zero] at this
    exact hQ'0 this.symm
  have hrank : (1 : Cardinal) < Module.rank ℝ (𝔼 (m + 1)) := by
    rw [← Module.finrank_eq_rank, hdim]
    exact_mod_cast (by omega : 1 < m + 1)
  have hconn : IsPreconnected (sphere (0 : 𝔼 (m + 1)) 1) :=
    (isConnected_sphere hrank 0 zero_le_one).isPreconnected
  have hAc : IsClosed {v : 𝔼 (m + 1) | ENNReal.ofReal b ≤ cutTime p (L v)} :=
    isClosed_le continuous_const ((continuous_cutTime p).comp L.continuous)
  have hBc : IsClosed {v : 𝔼 (m + 1) | cutTime p (L v) ≤ ENNReal.ofReal a} :=
    isClosed_le ((continuous_cutTime p).comp L.continuous) continuous_const
  have hcutS : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, ENNReal.ofReal b ≤ cutTime p (L θ) := by
    obtain ⟨θ₀, hθ₀⟩ := hnotB
    intro θ
    by_contra hθA
    have hθB := (hAB θ).resolve_left hθA
    obtain ⟨v, -, hvA, hvB⟩ := isPreconnected_closed_iff.1 hconn _ _ hAc hBc
      (fun v hv ↦ hAB ⟨v, hv⟩) ⟨θ₀, θ₀.2, (hAB θ₀).resolve_right hθ₀⟩ ⟨θ, θ.2, hθB⟩
    exact absurd (hvA.trans hvB) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hb0).2 hab))
  -- Step 3: every ray has constant `J / sn^m` on `(a, b)`.
  have hconstθ : ∀ θ : sphere (0 : 𝔼 (m + 1)) 1, ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b, t₁ ≤ t₂ →
      polarDensity p L θ t₁ / sn κ t₁ ^ m = polarDensity p L θ t₂ / sn κ t₂ ^ m := by
    intro θ t₁ h₁ t₂ h₂ h₁₂
    have hopen : IsOpen {θ : sphere (0 : 𝔼 (m + 1)) 1 |
        polarDensity p L θ t₁ / sn κ t₁ ^ m ≠ polarDensity p L θ t₂ / sn κ t₂ ^ m} :=
      isOpen_ne_fun ((continuous_polarDensity_sphere t₁).div_const _)
        ((continuous_polarDensity_sphere t₂).div_const _)
    have hnn : ∀ t ∈ Ioo a b, ∀ θ : sphere (0 : 𝔼 (m + 1)) 1,
        0 ≤ polarDensity p L θ t / sn κ t ^ m := fun t ht θ ↦
      div_nonneg (polarDensity_nonneg (ha.trans_lt ht.1)) (pow_nonneg (hsn t ht).le m)
    have hlt : ∀ t ∈ Ioo a b, ∀ θ : sphere (0 : 𝔼 (m + 1)) 1,
        ENNReal.ofReal t < cutTime p (L θ) := fun t ht θ ↦
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hb0).2 ht.2) (hcutS θ)
    have hnull : (volume : Measure (𝔼 (m + 1))).toSphere
        {θ : sphere (0 : 𝔼 (m + 1)) 1 |
          polarDensity p L θ t₁ / sn κ t₁ ^ m ≠ polarDensity p L θ t₂ / sn κ t₂ ^ m} = 0 := by
      have := hae t₁ t₂ h₁ h₂ h₁₂
      rw [Filter.EventuallyEq, ae_iff] at this
      refine measure_mono_null (t := {θ | ¬ polarRatio p L κ t₂ θ = polarRatio p L κ t₁ θ})
        (fun θ hθ heq ↦ hθ ?_) this
      rw [polarRatio_eq_of_lt (ha.trans_lt h₁.1) (hlt t₁ h₁ θ),
        polarRatio_eq_of_lt (ha.trans_lt h₂.1) (hlt t₂ h₂ θ),
        ENNReal.ofReal_eq_ofReal_iff (hnn t₂ h₂ θ) (hnn t₁ h₁ θ)] at heq
      exact heq.symm
    have hempty := (hopen.measure_eq_zero_iff _).1 hnull
    by_contra hne
    have : θ ∈ {θ : sphere (0 : 𝔼 (m + 1)) 1 |
        polarDensity p L θ t₁ / sn κ t₁ ^ m ≠ polarDensity p L θ t₂ / sn κ t₂ ^ m} := hne
    rw [hempty] at this
    exact this
  -- Step 4: ray rigidity.
  have hjacT : ∀ ν : 𝔼 (m + 1), @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν = 1 →
      ∀ w : Fin m → 𝔼 (m + 1),
      (∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) (w j) =
        if i = j then 1 else 0) →
      (∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ ν (w i) = 0) →
      ∀ t ∈ Ioo 0 b, jacobiGram (E := 𝔼 (m + 1)) p ν w t =
        (sn κ t ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    intro ν hν w hw hwν
    obtain ⟨θ₀, rfl⟩ : ∃ θ₀, ν = L θ₀ := ⟨L.symm ν, (L.apply_symm_apply ν).symm⟩
    have hθ₀ : ‖θ₀‖ = 1 := (hL.tnorm θ₀).symm.trans hν
    have hθ' : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ₀) (L θ₀) = 1 := by
      rw [hL θ₀ θ₀, real_inner_self_eq_norm_sq, hθ₀, one_pow]
    set θs : sphere (0 : 𝔼 (m + 1)) 1 := ⟨θ₀, mem_sphere_zero_iff_norm.2 hθ₀⟩ with hθs
    have hdom : ∀ t ∈ Ioo 0 b, t ∈ geodesicDomain p (L θ₀) := fun t _ ↦ by
      rw [geodesicDomain_eq_univ]; trivial
    have hdet : ∀ t ∈ Ioo 0 b, 0 < (jacobiGram (E := 𝔼 (m + 1)) p (L θ₀) w t).det := fun t ht ↦
      det_jacobiGram_pos hdim hν hw hwν
        ((smul_mem_segDom_iff_ofReal_le_cutTime p (L θ₀) hb0.le).2 (hcutS θs)) ht
    have hRic' : ∀ t ∈ Ioo 0 b, (m : ℝ) * κ ≤
        (curvTensor (expMap (E := 𝔼 (m + 1)) p (t • L θ₀ : 𝔼 (m + 1)))).ricci
          (radialVel (E := 𝔼 (m + 1)) p (L θ₀) t) (radialVel (E := 𝔼 (m + 1)) p (L θ₀) t) := by
      intro t ht
      set x := expMap (E := 𝔼 (m + 1)) p (t • L θ₀ : 𝔼 (m + 1)) with hx
      obtain ⟨e⟩ := exists_orthonormalBasis_tangent (m := m) x
      have h1 := hRic x e (radialVel (E := 𝔼 (m + 1)) p (L θ₀) t)
      have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x) _
          (radialVel (E := 𝔼 (m + 1)) p (L θ₀) t) = 1 := (norm_dExp_smul_self (hdom t ht)).trans hν
      rw [h2, one_pow, mul_one, sum_inner_riemannCurvature_eq_ricci] at h1
      exact_mod_cast h1
    refine jacobiGram_eq_of_density_ratio_const hm hdim hθ' hw hwν ha hab hdom hdet hRic' ?_
    intro s hs t ht
    rw [← polarDensity_eq_jacobiDensity hL rfl hθ₀ hw hwν (ha.trans_lt hs.1),
      ← polarDensity_eq_jacobiDensity hL rfl hθ₀ hw hwν (ha.trans_lt ht.1)]
    rcases le_total s t with h | h
    · exact hconstθ θs s hs t ht h
    · exact (hconstθ θs t ht s hs h).symm
  refine isModelBall_of_cutTime_of_jacobiGram hL' (fun θ hθ ↦ ?_)
    (fun θ hθ w hw hwθ t ht ↦ hjacT (L' θ) ((hL'.tnorm θ).trans hθ) w hw hwθ t ht)
  have hn : ‖L.symm (L' θ)‖ = 1 := by
    have h1 := hL.tnorm (L.symm (L' θ))
    rw [L.apply_symm_apply, hL'.tnorm θ, hθ] at h1
    exact h1.symm
  have h := hcutS ⟨L.symm (L' θ), mem_sphere_zero_iff_norm.2 hn⟩
  simpa using h

end Polar

end RicciGeometry
