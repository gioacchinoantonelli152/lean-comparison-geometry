module

public import RicciGeometry.Comparison.ModelBallAux
public import IntermediateCurvature.Geometry.GeodesicReverse
public import IntermediateCurvature.Geometry.ExpLocalInverse

/-!
# The model ball (Bishop–Gromov rigidity)

Lecture notes, Theorem 8.5, equality clauses (pp. 47–49).

* `modelPolarInner κ` — the model metric `dr² + sn_κ(r)² g_{S^{n-1}}` on `𝔼 n` in Cartesian
  coordinates (Euclidean at `0`);
* `IsModelBall κ R p L` — `(B_R(p), g)` is isometric to the model ball through the normal
  coordinates `v ↦ exp_p(L v)`;
* `isModelBall_of_cutTime_of_jacobiGram` — no cut points before `b` and `G = sn² · 1` on every
  ray give `IsModelBall κ b p L`;
* `measure_eball_eq_volModel_of_isModelBall` — the volume of the ball is `v(n, κ, R)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The model metric `dr² + sn_κ(r)² g_{S^{n-1}}` on `𝔼 n` in Cartesian coordinates, `r = ‖v‖`
(Euclidean at `v = 0`). -/
def modelPolarInner {n : ℕ} (κ : ℝ) (v a b : 𝔼 n) : ℝ :=
  if v = 0 then ⟪a, b⟫ else
    ⟪a, v⟫ * ⟪b, v⟫ / ‖v‖ ^ 2 +
      (sn κ ‖v‖ / ‖v‖) ^ 2 * (⟪a, b⟫ - ⟪a, v⟫ * ⟪b, v⟫ / ‖v‖ ^ 2)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `(B_R(p), g)` is isometric to the model ball `(B_R(o), dr² + sn_κ(r)² g_{S^{n-1}})` through
the normal coordinates `v ↦ exp_p(L v)`. -/
structure IsModelBall (κ R : ℝ) (p : M) (L : (𝔼 n) ≃L[ℝ] (𝔼 n)) : Prop where
  cutTime_ge : ∀ θ : 𝔼 n, ‖θ‖ = 1 → ENNReal.ofReal R ≤ cutTime p (L θ)
  smooth : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p (L v))
    (ball (0 : 𝔼 n) R)
  injOn : InjOn (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p (L v)) (ball (0 : 𝔼 n) R)
  image_eq : (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p (L v)) '' ball (0 : 𝔼 n) R =
    eball p (ENNReal.ofReal R)
  smooth_inv : ∃ V : M → 𝔼 n, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ V (eball p (ENNReal.ofReal R)) ∧
    ∀ x ∈ eball p (ENNReal.ofReal R), V x ∈ ball (0 : 𝔼 n) R ∧ expMap (E := 𝔼 n) p (L (V x)) = x
  metric : ∀ v ∈ ball (0 : 𝔼 n) R, ∀ a b : 𝔼 n,
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (expMap (E := 𝔼 n) p (L v))) _
        (dExp p (L v : 𝔼 n) (L a)) (dExp p (L v : 𝔼 n) (L b)) = modelPolarInner κ v a b

section Proof

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  {p : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))}

/-- Normalize a nonzero vector: `v = ‖v‖ • θ` with `‖θ‖ = 1`. -/
theorem exists_unit_smul_eq_of_ne_zero {v : 𝔼 (m + 1)} (hv : v ≠ 0) :
    ∃ θ : 𝔼 (m + 1), ‖θ‖ = 1 ∧ v = ‖v‖ • θ := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
/-- On the Euclidean ball of radius `b`, `L v` lies in the radial interior of the segment domain. -/
theorem map_mem_segInt [CompleteSpace M] {b : ℝ}
    (hcut : ∀ θ : 𝔼 (m + 1), ‖θ‖ = 1 → ENNReal.ofReal b ≤ cutTime p (L θ))
    {v : 𝔼 (m + 1)} (hv : v ∈ ball (0 : 𝔼 (m + 1)) b) : L v ∈ segInt (𝔼 (m + 1)) p := by
  rw [mem_ball_zero_iff] at hv
  by_cases h0 : v = 0
  · subst h0
    refine ⟨2, by norm_num, ?_⟩
    have h2 : (2 : ℝ) • L 0 = 0 := by rw [map_zero, smul_zero]
    rw [h2]
    have h0 : expMap (E := 𝔼 (m + 1)) p (0 : 𝔼 (m + 1)) = p := expMap_zero p
    have hn : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (0 : 𝔼 (m + 1)) = 0 :=
      (tnorm_eq_zero p).mpr rfl
    show edist p (expMap (E := 𝔼 (m + 1)) p (0 : 𝔼 (m + 1))) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (0 : 𝔼 (m + 1)))
    rw [h0, edist_self, hn, ENNReal.ofReal_zero]
  · obtain ⟨θ, hθ, hvθ⟩ := exists_unit_smul_eq_of_ne_zero h0
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr h0
    rw [hvθ, map_smul]
    rw [smul_mem_segInt_iff hpos]
    exact (ENNReal.ofReal_lt_ofReal_iff (hpos.trans hv)).mpr hv |>.trans_le (hcut θ hθ)

theorem isModelBall_smooth [CompleteSpace M] (b : ℝ) :
    ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) ∞
      (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p (L v)) (ball (0 : 𝔼 (m + 1)) b) := by
  have hLs : ContMDiff 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) ∞ (fun v : 𝔼 (m + 1) ↦ L v) :=
    (L : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1))).contDiff.contMDiff
  exact (contMDiffOn_expMap_fiber (E := 𝔼 (m + 1)) p).comp hLs.contMDiffOn
    (fun v _ ↦ mem_expDomain_of_completeSpace p (L v))

theorem isModelBall_injOn [CompleteSpace M] {b : ℝ}
    (hcut : ∀ θ : 𝔼 (m + 1), ‖θ‖ = 1 → ENNReal.ofReal b ≤ cutTime p (L θ)) :
    InjOn (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p (L v)) (ball (0 : 𝔼 (m + 1)) b) := by
  intro v₁ h₁ v₂ h₂ h
  exact L.injective (injOn_expMap_segInt p (map_mem_segInt hcut h₁) (map_mem_segInt hcut h₂) h)

theorem isModelBall_image_eq [CompleteSpace M] [ConnectedSpace M] {b : ℝ}
    (hL : IsOrthonormalCoord p L) :
    (fun v : 𝔼 (m + 1) ↦ expMap (E := 𝔼 (m + 1)) p (L v)) '' ball (0 : 𝔼 (m + 1)) b =
      eball p (ENNReal.ofReal b) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : ‖v‖ < b := mem_ball_zero_iff.mp hv
    rw [mem_eball, edist_comm]
    refine lt_of_le_of_lt (edist_expMap_le p (L v)) ?_
    rw [hL.tnorm]
    exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg v).trans_lt hv')).mpr hv'
  · intro hx
    obtain ⟨w, hw, hwx⟩ := exists_mem_segDom_expMap_eq (E := 𝔼 (m + 1)) p x
    have hd : edist p x = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w) := by
      rw [← hwx]; exact hw
    have h1 : ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w) <
        ENNReal.ofReal b := by
      rw [← hd]; rwa [mem_eball, edist_comm] at hx
    have hwb : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ w < b :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (tnorm_nonneg p w)).mp h1
    refine ⟨L.symm w, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h2 := hL.tnorm (L.symm w)
      rw [L.apply_symm_apply] at h2
      rw [← h2]; exact hwb
    · show expMap (E := 𝔼 (m + 1)) p (L (L.symm w)) = x
      rw [L.apply_symm_apply]; exact hwx

/-- `D exp_p` is injective at `L v`, `‖v‖ < b`, when there are no cut points before `b`. -/
theorem injective_dExp_map [CompleteSpace M] {b : ℝ} (hL : IsOrthonormalCoord p L)
    (hcut : ∀ θ : 𝔼 (m + 1), ‖θ‖ = 1 → ENNReal.ofReal b ≤ cutTime p (L θ))
    {v : 𝔼 (m + 1)} (hv : v ∈ ball (0 : 𝔼 (m + 1)) b) :
    Injective (dExp (E := 𝔼 (m + 1)) p (L v)) := by
  have hv' : ‖v‖ < b := mem_ball_zero_iff.mp hv
  by_cases h0 : v = 0
  · have key : ∀ u : 𝔼 (m + 1), u = 0 → Injective (dExp (E := 𝔼 (m + 1)) p u) := by
      rintro u rfl
      have h1 : dExp (E := 𝔼 (m + 1)) p (0 : 𝔼 (m + 1)) = ContinuousLinearMap.id ℝ _ :=
        mfderiv_expMap_zero p
      rw [h1]
      exact fun a b h ↦ h
    exact key _ (by rw [h0, map_zero])
  · obtain ⟨θ, hθ, hvθ⟩ := exists_unit_smul_eq_of_ne_zero h0
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr h0
    have hθ' : @norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) = 1 := (hL.tnorm θ).trans hθ
    have hT : ((‖v‖ + b) / 2) • L θ ∈ segDom (𝔼 (m + 1)) p := by
      refine segInt_subset_segDom ((smul_mem_segInt_iff (by linarith)).mpr ?_)
      exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le (hcut θ hθ)
    have key : ∀ u : 𝔼 (m + 1), u = ‖v‖ • L θ → Injective (dExp (E := 𝔼 (m + 1)) p u) := by
      rintro u rfl
      exact injective_dExp_of_segDom (m := m) finrank_euclideanSpace_fin hθ' hT
        ⟨hpos, by linarith⟩
    exact key _ ((congrArg L hvθ).trans (map_smul L _ θ))

theorem isModelBall_smooth_inv [CompleteSpace M] [ConnectedSpace M] {b : ℝ}
    (hL : IsOrthonormalCoord p L)
    (hcut : ∀ θ : 𝔼 (m + 1), ‖θ‖ = 1 → ENNReal.ofReal b ≤ cutTime p (L θ)) :
    ∃ V : M → 𝔼 (m + 1),
      ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) ∞ V (eball p (ENNReal.ofReal b)) ∧
      ∀ x ∈ eball p (ENNReal.ofReal b), V x ∈ ball (0 : 𝔼 (m + 1)) b ∧
        expMap (E := 𝔼 (m + 1)) p (L (V x)) = x := by
  classical
  set Φ : (𝔼 (m + 1)) → M := fun v ↦ expMap (E := 𝔼 (m + 1)) p (L v) with hΦ
  set V : M → 𝔼 (m + 1) := Function.invFunOn Φ (ball (0 : 𝔼 (m + 1)) b) with hV
  have himg : Φ '' ball (0 : 𝔼 (m + 1)) b = eball p (ENNReal.ofReal b) :=
    isModelBall_image_eq hL
  have hinj : InjOn Φ (ball (0 : 𝔼 (m + 1)) b) := isModelBall_injOn hcut
  have hVfield : ∀ x ∈ eball p (ENNReal.ofReal b),
      V x ∈ ball (0 : 𝔼 (m + 1)) b ∧ Φ (V x) = x := fun x hx ↦ by
    have hx' : x ∈ Φ '' ball (0 : 𝔼 (m + 1)) b := himg ▸ hx
    exact ⟨Function.invFunOn_mem hx', Function.invFunOn_eq hx'⟩
  refine ⟨V, ?_, hVfield⟩
  intro x₀ hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨hv0, hΦv0⟩ := hVfield x₀ hx₀
  have hinjD := injective_dExp_map hL hcut hv0
  obtain ⟨V', hV'c, hV'0, hV'e, -⟩ := exists_expMap_localInverse hinjD
  have hx₀' : expMap (E := 𝔼 (m + 1)) p (L (V x₀)) = x₀ := hΦv0
  have hV'c' : ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) ∞ V' x₀ := by
    rw [← hx₀']; exact hV'c
  have hV'0' : V' x₀ = L (V x₀) := by
    have h := hV'0
    rwa [hx₀'] at h
  have h1 : ∀ᶠ y in 𝓝 x₀, expMap (E := 𝔼 (m + 1)) p (V' y) = y := by
    rw [← hx₀']; exact hV'e
  have h2 : ∀ᶠ y in 𝓝 x₀, y ∈ eball p (ENNReal.ofReal b) := Metric.isOpen_eball.mem_nhds hx₀
  have h3 : ∀ᶠ y in 𝓝 x₀, L.symm (V' y) ∈ ball (0 : 𝔼 (m + 1)) b := by
    have hopen : IsOpen {w : 𝔼 (m + 1) | L.symm w ∈ ball (0 : 𝔼 (m + 1)) b} :=
      Metric.isOpen_ball.preimage L.symm.continuous
    have hmem : V' x₀ ∈ {w : 𝔼 (m + 1) | L.symm w ∈ ball (0 : 𝔼 (m + 1)) b} := by
      show L.symm (V' x₀) ∈ ball (0 : 𝔼 (m + 1)) b
      rw [hV'0', L.symm_apply_apply]; exact hv0
    exact hV'c'.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
  have hLs : ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) ∞ (fun w : 𝔼 (m + 1) ↦ L.symm w)
      (V' x₀) :=
    ((L.symm : (𝔼 (m + 1)) →L[ℝ] (𝔼 (m + 1))).contDiff.contMDiff).contMDiffAt
  have hW : ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) ∞ (fun y ↦ L.symm (V' y)) x₀ :=
    hLs.comp x₀ hV'c'
  refine hW.congr_of_eventuallyEq ?_
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  obtain ⟨hVy, hΦy⟩ := hVfield y hy2
  exact hinj hVy hy3 (by
    show expMap (E := 𝔼 (m + 1)) p (L (V y)) = expMap (E := 𝔼 (m + 1)) p (L (L.symm (V' y)))
    rw [L.apply_symm_apply, hy1]; exact hΦy)

/-- The Euclidean inner product against a unit vector: `⟪θ, θ⟫ = 1`. -/
theorem inner_unit_self {θ : 𝔼 (m + 1)} (hθ : ‖θ‖ = 1) : ⟪θ, θ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hθ, one_pow]

/-- Key computation: with `G = sn²` on every frame, `D exp_p(tLθ)` pulls `g` back to `modelPolarInner`. -/
theorem inner_dExp_eq_modelPolarInner [CompleteSpace M] {κ b : ℝ} (hL : IsOrthonormalCoord p L)
    (hjac : ∀ θ : 𝔼 (m + 1), ‖θ‖ = 1 → ∀ w : Fin m → 𝔼 (m + 1),
      (∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) (w j) =
        if i = j then 1 else 0) →
      (∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (w i) = 0) →
      ∀ t ∈ Ioo 0 b, jacobiGram (E := 𝔼 (m + 1)) p (L θ) w t =
        (sn κ t ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))
    {θ : 𝔼 (m + 1)} (hθ : ‖θ‖ = 1) {t : ℝ} (ht : t ∈ Ioo 0 b) (a c : 𝔼 (m + 1)) :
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
    have h := hjac θ hθ w hw hwθ t ht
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

/-- **From `G = sn² · 1` on every ray to the model ball** (R4a). If no direction has a cut point
before `b` and the Gram matrix of the Jacobi fields is `sn_κ² · 1` on `(0, b)` for every unit `θ`
and every orthonormal frame of `(Lθ)^⊥`, then `exp_p ∘ L` is an isometry from the Euclidean ball
`B_b(0)` with the metric `modelPolarInner κ` onto `B_b(p)`. -/
theorem isModelBall_of_cutTime_of_jacobiGram [CompleteSpace M] [ConnectedSpace M] {κ b : ℝ}
    (hL : IsOrthonormalCoord p L)
    (hcut : ∀ θ : 𝔼 (m + 1), ‖θ‖ = 1 → ENNReal.ofReal b ≤ cutTime p (L θ))
    (hjac : ∀ θ : 𝔼 (m + 1), ‖θ‖ = 1 → ∀ w : Fin m → 𝔼 (m + 1),
      (∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (w i) (w j) =
        if i = j then 1 else 0) →
      (∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L θ) (w i) = 0) →
      ∀ t ∈ Ioo 0 b, jacobiGram (E := 𝔼 (m + 1)) p (L θ) w t =
        (sn κ t ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    IsModelBall κ b p L where
  cutTime_ge := hcut
  smooth := isModelBall_smooth b
  injOn := isModelBall_injOn hcut
  image_eq := isModelBall_image_eq hL
  smooth_inv := isModelBall_smooth_inv hL hcut
  metric := by
    intro v hv a c
    by_cases h0 : v = 0
    · subst h0
      have key : ∀ u : 𝔼 (m + 1), u = 0 →
          @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p u)) _
            (dExp (E := 𝔼 (m + 1)) p u (L a)) (dExp (E := 𝔼 (m + 1)) p u (L c)) = ⟪a, c⟫ := by
        rintro u rfl
        have h1 : dExp (E := 𝔼 (m + 1)) p (0 : 𝔼 (m + 1)) = ContinuousLinearMap.id ℝ _ :=
          mfderiv_expMap_zero p
        rw [h1]
        exact (inner_tangentSpace_eq_of_eq (expMap_zero p) (L a) (L c)).trans (hL a c)
      have hmp0 : modelPolarInner κ (0 : 𝔼 (m + 1)) a c = ⟪a, c⟫ := by
        simp [modelPolarInner]
      rw [hmp0]
      exact key _ (map_zero L)
    · obtain ⟨θ, hθ, hvθ⟩ := exists_unit_smul_eq_of_ne_zero h0
      have ht : ‖v‖ ∈ Ioo 0 b := ⟨norm_pos_iff.mpr h0, mem_ball_zero_iff.mp hv⟩
      have h := inner_dExp_eq_modelPolarInner hL hjac hθ ht a c
      rw [← hvθ] at h
      have key : ∀ u : 𝔼 (m + 1), u = ‖v‖ • L θ →
          @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) (expMap (E := 𝔼 (m + 1)) p u)) _
            (dExp (E := 𝔼 (m + 1)) p u (L a)) (dExp (E := 𝔼 (m + 1)) p u (L c)) =
              modelPolarInner κ v a c := by
        rintro u rfl
        exact h
      exact key _ ((congrArg L hvθ).trans (map_smul L _ θ))

end Proof

end RicciGeometry
