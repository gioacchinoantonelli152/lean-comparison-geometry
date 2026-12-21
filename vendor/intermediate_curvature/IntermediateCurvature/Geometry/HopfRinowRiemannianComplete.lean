module

public import IntermediateCurvature.Geometry.HopfRinowRiemannian
public import IntermediateCurvature.Metric.LengthSpaceRiemannian

/-!
# Hopf–Rinow, Riemannian part (HR3), II: shortest paths are geodesics; completeness

Let `M` be a Riemannian manifold modelled on `𝓘(ℝ, E)` (`E` finite-dimensional) whose extended
distance is the Riemannian distance (`IsRiemannianManifold 𝓘(ℝ, E) M`).

Main results:
* `IsNormalBall.exists_eq_expMap_smul_of_riemannianEDist_eq`: metric spheres of radius `s < r`
  about `p` are `exp_p` of the Riemannian spheres of radius `s`;
* `isGeodesicOn_of_edist_eq` (**metric shortest paths are geodesics**): a curve `σ` with
  `d(σ s, σ t) = |s - t|` on `[0, D]` is a geodesic on `(0, D)` (no completeness needed);
* `geodesicDomain_eq_univ` (**geodesic completeness**): if `M` is complete, every maximal geodesic
  is defined on all of `ℝ`; equivalently (`mem_expDomain_of_completeSpace`) `exp_p` is defined on
  all of `T_pM`;
* `exists_expMap_eq_edist` (**minimizing geodesics**): if `M` is complete and connected, for all
  `p, q` there is `v ∈ T_pM` with `exp_p v = q`, `d(p, q) = ‖v‖` and
  `d(p, exp_p(t v)) = t ‖v‖` for `t ∈ [0, 1]`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal

namespace IntermediateCurvature

/-- Arithmetic of the broken-geodesic argument. -/
theorem ofReal_two_mul_le_of_chain {d₁ d₂ d₃ : ℝ≥0∞} {s s' a : ℝ} (ha : 0 ≤ a) (has : a ≤ s)
    (has' : a ≤ s') (h : ENNReal.ofReal (s + s') ≤ d₁ + d₂ + d₃)
    (h₁ : d₁ ≤ ENNReal.ofReal (s - a)) (h₃ : d₃ ≤ ENNReal.ofReal (s' - a)) :
    ENNReal.ofReal (2 * a) ≤ d₂ := by
  refine not_lt.mp fun hlt ↦ ?_
  have hd₂ : d₂ ≠ ⊤ := ne_top_of_lt hlt
  have h2 : d₁ + d₂ + d₃ ≤
      ENNReal.ofReal (s - a) + ENNReal.ofReal d₂.toReal + ENNReal.ofReal (s' - a) := by
    rw [ENNReal.ofReal_toReal hd₂]
    gcongr
  rw [← ENNReal.ofReal_add (by linarith) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (add_nonneg (by linarith) ENNReal.toReal_nonneg) (by linarith)] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (add_nonneg (by linarith) ENNReal.toReal_nonneg) (by linarith))).mp (h.trans h2)
  have h4 : d₂.toReal < 2 * a := by
    have := (ENNReal.toReal_lt_toReal hd₂ ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-! ### Metric spheres in normal balls -/

/-- Points at Riemannian distance `s < r` from `p` are `exp_p(s θ)` with `‖θ‖ = 1`. -/
theorem IsNormalBall.exists_eq_expMap_smul_of_riemannianEDist_eq {p : M} {r : ℝ}
    {e : OpenPartialHomeomorph E M} (h : IsNormalBall E p r e) {s : ℝ} (hs : 0 < s)
    (hsr : s < r) {x : M} (hx : riemannianEDist 𝓘(ℝ, E) p x = ENNReal.ofReal s) :
    ∃ θ : E, @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1 ∧ x = expMap (E := E) p (s • θ : E) := by
  have hlt : riemannianEDist 𝓘(ℝ, E) p x < ENNReal.ofReal r := by
    rw [hx]
    exact (ENNReal.ofReal_lt_ofReal_iff (hs.trans hsr)).mpr hsr
  obtain ⟨v, hv, rfl⟩ := (h.riemannianEDist_lt_iff (hs.trans hsr) le_rfl).mp hlt
  have hvn := h.riemannianEDist_expMap hv
  rw [hvn] at hx
  have hnorm : @norm (TangentSpace 𝓘(ℝ, E) p) _ v = s :=
    (ENNReal.ofReal_eq_ofReal_iff (@norm_nonneg (TangentSpace 𝓘(ℝ, E) p) _ v) hs.le).mp hx
  refine ⟨s⁻¹ • v, ?_, ?_⟩
  · have e1 := norm_smul (β := TangentSpace 𝓘(ℝ, E) p) s⁻¹ v
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), hnorm, inv_mul_cancel₀ hs.ne'] at e1
    exact e1
  · have e2 : v = s • (s⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    exact congrArg (expMap (E := E) p) e2

variable [IsRiemannianManifold 𝓘(ℝ, E) M]

/-! ### Normal balls are metric balls -/

/-- **G7, metric form**: `d(p, exp_p u) = ‖u‖` for `u` in a normal ball of radius `r`. -/
theorem IsNormalBall.edist_expMap {p : M} {r : ℝ} {e : OpenPartialHomeomorph E M}
    (h : IsNormalBall E p r e) {u : E} (hu : u ∈ tangentBall E p r) :
    edist p (expMap (E := E) p u) = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ u) := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  exact h.riemannianEDist_expMap hu

/-- **G7, metric form**: for `0 < s ≤ r`, the open metric ball of radius `s` about `p` is the
image under `exp_p` of the Riemannian ball of radius `s` in `T_pM`. -/
theorem IsNormalBall.eball_eq_image {p : M} {r : ℝ} {e : OpenPartialHomeomorph E M}
    (h : IsNormalBall E p r e) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    Metric.eball p (ENNReal.ofReal s) = (fun v : E ↦ expMap (E := E) p v) '' tangentBall E p s := by
  ext x
  rw [Metric.mem_eball', IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  exact h.riemannianEDist_lt_iff hs hsr

/-! ### Metric shortest paths are geodesics -/

/-- **Metric shortest paths are geodesics**: if `d(σ s, σ t) = |s - t|` for `s, t ∈ [0, D]`, then
`σ` satisfies the geodesic equation on `(0, D)`. -/
theorem isGeodesicOn_of_edist_eq {σ : ℝ → M} {D : ℝ}
    (hσ : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, edist (σ s) (σ t) = ENNReal.ofReal |s - t|) :
    IsGeodesicOn E σ (Ioo 0 D) := by
  intro t₀ ht₀ x₀ hx₀
  set q := σ t₀ with hq
  obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := E) q
  set s₀ := min r (min t₀ (D - t₀)) with hs₀
  have hs₀pos : 0 < s₀ := lt_min hr (lt_min ht₀.1 (by linarith [ht₀.2]))
  have hs₀r : s₀ ≤ r := min_le_left _ _
  have hs₀t : s₀ ≤ t₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hs₀D : s₀ ≤ D - t₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hd : ∀ a ∈ Icc 0 D, ∀ b ∈ Icc 0 D,
      riemannianEDist 𝓘(ℝ, E) (σ a) (σ b) = ENNReal.ofReal |a - b| := fun a ha b hb ↦ by
    rw [← IsRiemannianManifold.out]
    exact hσ a ha b hb
  have hfw : ∀ s ∈ Ioo 0 s₀, ∃ θ : E, @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1 ∧
      σ (t₀ + s) = expMap (E := E) q (s • θ : E) := by
    intro s hs
    refine he.exists_eq_expMap_smul_of_riemannianEDist_eq hs.1 (hs.2.trans_le hs₀r) ?_
    rw [hd t₀ ⟨ht₀.1.le, ht₀.2.le⟩ (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      show t₀ - (t₀ + s) = -s by ring, abs_neg, abs_of_pos hs.1]
  have hbw : ∀ s ∈ Ioo 0 s₀, ∃ θ : E, @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1 ∧
      σ (t₀ - s) = expMap (E := E) q (s • θ : E) := by
    intro s hs
    refine he.exists_eq_expMap_smul_of_riemannianEDist_eq hs.1 (hs.2.trans_le hs₀r) ?_
    rw [hd t₀ ⟨ht₀.1.le, ht₀.2.le⟩ (t₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      show t₀ - (t₀ - s) = s by ring, abs_of_pos hs.1]
  choose! α hα₁ hα₂ using hfw
  choose! β hβ₁ hβ₂ using hbw
  have hdom : ∀ θ : E, @norm (TangentSpace 𝓘(ℝ, E) q) _ θ = 1 → ∀ a, 0 ≤ a → a < r →
      a ∈ geodesicDomain q θ := by
    intro θ hθ a ha har
    refine smul_mem_expDomain_iff.mp (he.mem_expDomain _ ?_)
    rw [he.source_eq]
    refine mem_tangentBall_iff_norm.mpr ?_
    have e1 := norm_smul (β := TangentSpace 𝓘(ℝ, E) q) a θ
    rw [Real.norm_eq_abs, abs_of_nonneg ha, hθ, mul_one] at e1
    exact e1.trans_lt har
  -- the two directions are opposite
  have hkey : ∀ s ∈ Ioo 0 s₀, ∀ s' ∈ Ioo 0 s₀, α s' = -β s := by
    intro s hs s' hs'
    refine eq_neg_of_forall_le_riemannianEDist q (hβ₁ s hs) (hα₁ s' hs')
      ⟨min s s', lt_min hs.1 hs'.1, fun a ha ha' ↦ ?_⟩
    have has : a ≤ s := (ha'.trans_le (min_le_left _ _)).le
    have has' : a ≤ s' := (ha'.trans_le (min_le_right _ _)).le
    have hsr : s < r := hs.2.trans_le hs₀r
    have hsr' : s' < r := hs'.2.trans_le hs₀r
    have h1 : riemannianEDist 𝓘(ℝ, E) (σ (t₀ - s)) (σ (t₀ + s')) = ENNReal.ofReal (s + s') := by
      rw [hd (t₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        (t₀ + s') ⟨by linarith [hs'.1], by linarith [hs'.2]⟩,
        show t₀ - s - (t₀ + s') = -(s + s') by ring, abs_neg, abs_of_pos (by linarith [hs.1])]
    have hchain : ENNReal.ofReal (s + s') ≤
        riemannianEDist 𝓘(ℝ, E) (σ (t₀ - s)) (expMap (E := E) q (a • β s : E)) +
        riemannianEDist 𝓘(ℝ, E) (expMap (E := E) q (a • β s : E))
          (expMap (E := E) q (a • α s' : E)) +
        riemannianEDist 𝓘(ℝ, E) (expMap (E := E) q (a • α s' : E)) (σ (t₀ + s')) := by
      rw [← h1]
      calc riemannianEDist 𝓘(ℝ, E) (σ (t₀ - s)) (σ (t₀ + s')) ≤
            riemannianEDist 𝓘(ℝ, E) (σ (t₀ - s)) (expMap (E := E) q (a • α s' : E)) +
            riemannianEDist 𝓘(ℝ, E) (expMap (E := E) q (a • α s' : E)) (σ (t₀ + s')) :=
          riemannianEDist_triangle
        _ ≤ _ := by
          gcongr
          exact riemannianEDist_triangle
    have h₁ : riemannianEDist 𝓘(ℝ, E) (σ (t₀ - s)) (expMap (E := E) q (a • β s : E)) ≤
        ENNReal.ofReal (s - a) := by
      rw [hβ₂ s hs, riemannianEDist_comm]
      have := riemannianEDist_expMap_smul_le has (hdom _ (hβ₁ s hs) a ha.le (by linarith))
        (hdom _ (hβ₁ s hs) s hs.1.le hsr)
      rwa [hβ₁ s hs, one_mul] at this
    have h₃ : riemannianEDist 𝓘(ℝ, E) (expMap (E := E) q (a • α s' : E)) (σ (t₀ + s')) ≤
        ENNReal.ofReal (s' - a) := by
      rw [hα₂ s' hs']
      have := riemannianEDist_expMap_smul_le has' (hdom _ (hα₁ s' hs') a ha.le (by linarith))
        (hdom _ (hα₁ s' hs') s' hs'.1.le hsr')
      rwa [hα₁ s' hs', one_mul] at this
    exact ofReal_two_mul_le_of_chain ha.le has has' hchain h₁ h₃
  -- the direction is constant
  have hs₁ : s₀ / 2 ∈ Ioo 0 s₀ := ⟨by positivity, by linarith⟩
  have hα : ∀ s ∈ Ioo 0 s₀, α s = α (s₀ / 2) := fun s hs ↦
    (hkey (s₀ / 2) hs₁ s hs).trans (hkey (s₀ / 2) hs₁ (s₀ / 2) hs₁).symm
  have hβ : ∀ s ∈ Ioo 0 s₀, β s = -α (s₀ / 2) := fun s hs ↦ by
    rw [hkey s hs (s₀ / 2) hs₁, neg_neg]
  -- `σ` is the radial geodesic in direction `α (s₀ / 2)` near `t₀`
  set θ := α (s₀ / 2) with hθ
  have hloc : σ =ᶠ[𝓝 t₀] fun t ↦ expMap (E := E) q ((-t₀ + 1 * t) • θ : E) := by
    filter_upwards [Ioo_mem_nhds (show t₀ - s₀ < t₀ by linarith)
      (show t₀ < t₀ + s₀ by linarith)] with t ht
    rcases lt_trichotomy t t₀ with hlt | heq | hgt
    · have hs : t₀ - t ∈ Ioo 0 s₀ := ⟨by linarith, by linarith [ht.1]⟩
      have h1 := hβ₂ (t₀ - t) hs
      rw [show t₀ - (t₀ - t) = t by ring, hβ (t₀ - t) hs] at h1
      rw [h1]
      congr 1
      rw [smul_neg, ← neg_smul]
      congr 1
      ring
    · subst heq
      have h0 : ((-t + 1 * t) • θ : E) = 0 := by rw [show -t + 1 * t = 0 by ring, zero_smul]
      rw [h0]
      exact (expMap_zero (σ t)).symm
    · have hs : t - t₀ ∈ Ioo 0 s₀ := ⟨by linarith, by linarith [ht.2]⟩
      have h1 := hα₂ (t - t₀) hs
      rw [show t₀ + (t - t₀) = t by ring, hα (t - t₀) hs] at h1
      rw [h1]
      congr 1
      congr 1
      ring
  have hg := (isGeodesicOn_expMap_smul q θ).comp_affine (-t₀) 1
  have ht₀' : t₀ ∈ (fun t ↦ -t₀ + 1 * t) ⁻¹' geodesicDomain q θ := by
    show -t₀ + 1 * t₀ ∈ geodesicDomain q θ
    rw [show -t₀ + 1 * t₀ = 0 by ring]
    exact zero_mem_geodesicDomain q θ
  have hx₀' : (fun t ↦ expMap (E := E) q ((-t₀ + 1 * t) • θ : E)) t₀ ∈ (chartAt E x₀).source := by
    rw [← hloc.self_of_nhds]
    exact hx₀
  exact (hg t₀ ht₀' x₀ hx₀').congr_of_eventuallyEq hloc.symm

/-! ### Speed of maximal geodesics -/

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- The velocity of the maximal geodesic `γ_{p,v}` has constant Riemannian norm `‖v‖`. -/
theorem norm_curveVel_geodesic {p : M} {v : E} {t : ℝ} (ht : t ∈ geodesicDomain p v) :
    @norm (TangentSpace 𝓘(ℝ, E) (geodesic p v t)) _ (curveVel E (geodesic p v) t) =
      @norm (TangentSpace 𝓘(ℝ, E) p) _ v := by
  have h1 := (isGeodesicOn_geodesic p v).hasMFDerivAt ht
  have heq : (fun t : ℝ ↦ expMap (E := E) p (t • v : E)) =ᶠ[𝓝 t] geodesic p v :=
    Filter.eventually_of_mem ((isOpen_geodesicDomain p v).mem_nhds ht) fun s hs ↦ expMap_smul hs
  have h2 := (hasMFDerivAt_expMap_smul ht).congr_of_eventuallyEq heq.symm
  have h3 := hasMFDerivAt_unique h1 h2
  have h4 : curveVel E (geodesic p v) t = dExp p (t • v) v := by
    have := congrArg (fun L ↦ L (1 : ℝ)) h3
    exact (one_smul ℝ _).symm.trans (this.trans (one_smul ℝ _))
  have hpt : geodesic p v t = expMap (E := E) p (t • v : E) := (expMap_smul ht).symm
  rw [h4]
  exact (norm_tangentSpace_eq_of_eq hpt _).trans (norm_dExp_smul_self ht)

/-! ### Geodesic completeness -/

/-- In a complete Riemannian manifold every maximal geodesic is defined for all `t ≥ 0`. -/
theorem nonneg_mem_geodesicDomain [CompleteSpace M] (p : M) (v : E) {T : ℝ} (hT : 0 ≤ T) :
    T ∈ geodesicDomain p v := by
  by_contra hTn
  set S : Set ℝ := {t | 0 ≤ t ∧ t ∉ geodesicDomain p v} with hS
  have hSne : S.Nonempty := ⟨T, hT, hTn⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
  set b := sInf S with hb
  have hbelow : ∀ t, 0 ≤ t → t < b → t ∈ geodesicDomain p v := fun t ht htb ↦ by
    by_contra hn
    exact absurd (csInf_le hSbdd ⟨ht, hn⟩) (not_le.mpr htb)
  have hcontra : ∀ t', b < t' → t' ∈ geodesicDomain p v → False := by
    intro t' hbt ht'
    obtain ⟨t'', ht''S, ht''⟩ := exists_lt_of_csInf_lt hSne hbt
    exact ht''S.2 ((ordConnected_geodesicDomain p v).out (zero_mem_geodesicDomain p v) ht'
      ⟨ht''S.1, ht''.le⟩)
  have hbpos : 0 < b := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_geodesicDomain p v) 0
      (zero_mem_geodesicDomain p v)
    refine not_le.mp fun hb0 ↦ hcontra (ε / 2) (by linarith) (hball ?_)
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  set c := @norm (TangentSpace 𝓘(ℝ, E) p) _ v with hc
  have hc0 : 0 ≤ c := @norm_nonneg (TangentSpace 𝓘(ℝ, E) p) _ v
  set γ : ℝ → M := fun t ↦ expMap (E := E) p (t • v : E) with hγ
  have hlip : ∀ s t, 0 ≤ s → s ≤ t → t < b →
      edist (γ s) (γ t) ≤ ENNReal.ofReal (c * (t - s)) := by
    intro s t hs hst htb
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    exact riemannianEDist_expMap_smul_le hst (hbelow s hs (hst.trans_lt htb))
      (hbelow t (hs.trans hst) htb)
  set ρ : ℕ → ℝ := fun n ↦ b / 2 * (1 / ((n : ℝ) + 1)) with hρ
  have hρpos : ∀ n, 0 < ρ n := fun n ↦ by positivity
  have hρle : ∀ n, ρ n ≤ b / 2 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc ρ n = b / 2 * (1 / ((n : ℝ) + 1)) := rfl
      _ ≤ b / 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = b / 2 := mul_one _
  have hρanti : ∀ m n, m ≤ n → ρ n ≤ ρ m := fun m n hmn ↦ by
    have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    simp only [hρ]
    gcongr
  have hρt : Tendsto ρ atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b / 2)
    rwa [mul_zero] at this
  set τ : ℕ → ℝ := fun n ↦ b - ρ n with hτ
  have hτ0 : ∀ n, 0 ≤ τ n := fun n ↦ by simp only [hτ]; linarith [hρle n]
  have hτb : ∀ n, τ n < b := fun n ↦ by simp only [hτ]; linarith [hρpos n]
  have hcauchy : CauchySeq fun n ↦ γ (τ n) := by
    refine EMetric.cauchySeq_iff_le_tendsto_0.mpr
      ⟨fun N ↦ ENNReal.ofReal (c * ρ N), fun n m N hn hm ↦ ?_, ?_⟩
    · rcases le_total (τ n) (τ m) with h | h
      · refine (hlip _ _ (hτ0 n) h (hτb m)).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left ?_ hc0
        simp only [hτ]
        linarith [hρanti N n hn, hρpos m]
      · rw [edist_comm]
        refine (hlip _ _ (hτ0 m) h (hτb n)).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left ?_ hc0
        simp only [hτ]
        linarith [hρanti N m hm, hρpos n]
    · have h1 := hρt.const_mul c
      rw [mul_zero] at h1
      have h2 := ENNReal.tendsto_ofReal h1
      rwa [ENNReal.ofReal_zero] at h2
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨U, hU, δ, hδ, hUδ⟩ := exists_forall_mem_expDomain (E := E) x
  set κ := δ / (2 * (c + 1)) with hκ
  have hκpos : 0 < κ := by positivity
  have hκc : κ * c < δ := by
    rw [hκ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n, hnU, hnρ⟩ := ((hx.eventually hU).and (hρt.eventually (gt_mem_nhds hκpos))).exists
  have ht₁ : τ n ∈ geodesicDomain p v := hbelow _ (hτ0 n) (hτb n)
  have hy : geodesic p v (τ n) ∈ U := by
    rw [← expMap_smul ht₁]
    exact hnU
  have hmem := hUδ _ hy (κ • curveVel E (geodesic p v) (τ n)) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκpos, norm_curveVel_geodesic ht₁]
    exact hκc)
  have h1 : κ ∈ geodesicDomain (geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) (τ n)).1
      (geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) (τ n)).2 :=
    smul_mem_expDomain_iff.mp hmem
  have h2 := (mem_geodesicDomain_geodesicFlow_iff
    (q := (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M)) ht₁).mp h1
  refine hcontra (τ n + κ) ?_ h2
  simp only [hτ]
  linarith

/-- **Geodesic completeness**: in a complete Riemannian manifold every maximal geodesic is
defined on all of `ℝ`. -/
theorem geodesicDomain_eq_univ [CompleteSpace M] (p : M) (v : E) : geodesicDomain p v = univ := by
  refine eq_univ_of_forall fun t ↦ ?_
  rcases le_total 0 t with ht | ht
  · exact nonneg_mem_geodesicDomain p v ht
  · have h := nonneg_mem_geodesicDomain p ((-1 : ℝ) • v) (neg_nonneg.mpr ht)
    have h2 := (mem_geodesicDomain_smul_iff (p := p) (v := v) (-1) (-t)).mp h
    rwa [neg_one_mul, neg_neg] at h2

/-- In a complete Riemannian manifold, `exp_p` is defined on all of `T_pM`. -/
theorem mem_expDomain_of_completeSpace [CompleteSpace M] (p : M) (v : E) :
    (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ expDomain E M := by
  show (1 : ℝ) ∈ geodesicDomain p v
  rw [geodesicDomain_eq_univ]
  trivial

/-! ### Minimizing geodesics -/

/-- In a complete Riemannian manifold, a metric shortest path `σ` on `[0, D]`, `D > 0`, is a radial
geodesic `τ ↦ exp_{σ 0}(τ v)`. -/
theorem exists_expMap_smul_eq_of_edist_eq [CompleteSpace M] {σ : ℝ → M} {D : ℝ} (hD : 0 < D)
    (hσ : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, edist (σ s) (σ t) = ENNReal.ofReal |s - t|) :
    ∃ v : E, ∀ τ ∈ Icc 0 D, expMap (E := E) (σ 0) (τ • v : E) = σ τ := by
  have hgeo := isGeodesicOn_of_edist_eq (E := E) hσ
  set t₁ := D / 2 with ht₁def
  have ht₁ : t₁ ∈ Ioo 0 D := ⟨by positivity, by linarith⟩
  set y := σ t₁ with hy
  set w₁ := curveVel E σ t₁ with hw₁
  have hfrom : IsGeodesicFrom y w₁ ((fun τ ↦ t₁ + 1 * τ) ⁻¹' Ioo 0 D)
      (fun τ ↦ σ (t₁ + 1 * τ)) :=
    { isOpen := isOpen_preimage_affine isOpen_Ioo t₁ 1
      isPreconnected := isPreconnected_preimage_affine isPreconnected_Ioo t₁ 1
      zero_mem := by
        show t₁ + 1 * 0 ∈ Ioo 0 D
        rw [mul_zero, add_zero]
        exact ht₁
      isGeodesicOn := hgeo.comp_affine t₁ 1
      apply_zero := by
        show σ (t₁ + 1 * 0) = σ t₁
        rw [mul_zero, add_zero]
      hasMFDerivAt := hasMFDerivAt_comp_affine (hgeo.hasMFDerivAt ht₁) (by ring) (one_smul ℝ _) }
  have hU : ∀ (x : M) (u : E) (τ : ℝ), τ ∈ geodesicDomain x u := fun x u τ ↦ by
    rw [geodesicDomain_eq_univ]
    trivial
  set g := geodesic y w₁ with hg
  have hσc : ContinuousOn σ (Icc 0 D) := by
    have hlip : LipschitzOnWith 1 σ (Icc 0 D) := fun s hs t ht ↦ by
      rw [hσ s hs t ht, ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    exact hlip.continuousOn
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun τ ↦
    ((isGeodesicOn_geodesic y w₁) τ (hU _ _ _) (g τ) (mem_chart_source E _)).continuousAt
  have hσg : ∀ τ ∈ Icc (-t₁) (D - t₁), σ (t₁ + τ) = g τ := by
    have hIoo : EqOn (fun τ ↦ σ (t₁ + τ)) g (Ioo (-t₁) (D - t₁)) := fun τ hτ ↦ by
      have hτ' : τ ∈ (fun τ ↦ t₁ + 1 * τ) ⁻¹' Ioo 0 D := by
        show t₁ + 1 * τ ∈ Ioo 0 D
        constructor <;> linarith [hτ.1, hτ.2]
      have := hfrom.eqOn_geodesic hτ'
      simpa only [one_mul] using this
    have hc1 : ContinuousOn (fun τ ↦ σ (t₁ + τ)) (Icc (-t₁) (D - t₁)) :=
      hσc.comp (continuous_const.add continuous_id).continuousOn fun τ hτ ↦
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact hIoo.of_subset_closure hc1 hgc.continuousOn Ioo_subset_Icc_self
      (by rw [closure_Ioo (by linarith)])
  set Q : TangentBundle 𝓘(ℝ, E) M := ⟨y, w₁⟩ with hQ
  have hshift := isGeodesicFrom_shift (q := Q) (s := -t₁) (hU _ _ _)
  have hp : (geodesicFlow Q (-t₁)).1 = σ 0 := by
    have := hσg (-t₁) ⟨le_rfl, by linarith⟩
    rw [show t₁ + -t₁ = 0 by ring] at this
    exact this.symm
  refine ⟨(geodesicFlow Q (-t₁)).2, fun τ hτ ↦ ?_⟩
  have h1 : expMap (E := E) (geodesicFlow Q (-t₁)).1 (τ • (geodesicFlow Q (-t₁)).2 : E) =
      g (-t₁ + 1 * τ) :=
    (expMap_smul (hU _ _ τ)).trans (hshift.geodesic_eq (hU _ _ _))
  rw [← hp]
  refine h1.trans ?_
  rw [← hσg (-t₁ + 1 * τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
  congr 1
  ring

/-- **Existence of minimizing geodesics** (Hopf–Rinow): in a complete, connected Riemannian
manifold, for all `p, q` there is `v ∈ T_pM` with `exp_p v = q`, `d(p, q) = ‖v‖`, and the
geodesic `t ↦ exp_p(t v)` is minimizing: `d(p, exp_p(t v)) = t ‖v‖` for `t ∈ [0, 1]`. -/
theorem exists_expMap_eq_edist [CompleteSpace M] [ConnectedSpace M] (p q : M) :
    ∃ v : E, expMap (E := E) p v = q ∧
      edist p q = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, E) p) _ v) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, edist p (expMap (E := E) p (t • v : E)) =
        ENNReal.ofReal (t * @norm (TangentSpace 𝓘(ℝ, E) p) _ v) := by
  obtain ⟨σ, hσ0, hσD, hσ⟩ := exists_shortestPath_of_isRiemannianManifold 𝓘(ℝ, E) p q
  set D := (edist p q).toReal with hD
  have hfin : edist p q ≠ ⊤ := edist_ne_top_of_connectedSpace p q
  have hDe : edist p q = ENNReal.ofReal D := (ENNReal.ofReal_toReal hfin).symm
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  rcases hD0.lt_or_eq with hDpos | hD0'
  · obtain ⟨v, hv⟩ := exists_expMap_smul_eq_of_edist_eq (E := E) hDpos hσ
    rw [hσ0] at hv
    have hdist : ∀ τ ∈ Icc 0 D, edist p (σ τ) = ENNReal.ofReal τ := fun τ hτ ↦ by
      have := hσ 0 ⟨le_rfl, hD0⟩ τ hτ
      rw [hσ0, zero_sub, abs_neg, abs_of_nonneg hτ.1] at this
      exact this
    -- the speed is `1`
    obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := E) p
    set c := @norm (TangentSpace 𝓘(ℝ, E) p) _ v with hc
    have hc0 : 0 ≤ c := @norm_nonneg (TangentSpace 𝓘(ℝ, E) p) _ v
    have hnorm : ∀ a : ℝ, 0 ≤ a → @norm (TangentSpace 𝓘(ℝ, E) p) _ (a • v : E) = a * c :=
      fun a ha ↦ by
        have e1 := norm_smul (β := TangentSpace 𝓘(ℝ, E) p) a v
        rw [Real.norm_eq_abs, abs_of_nonneg ha] at e1
        exact e1
    set τ := min D (r / (c + 1)) / 2 with hτ
    have hτpos : 0 < τ := by positivity
    have hτD : τ ≤ D := by have := min_le_left D (r / (c + 1)); linarith
    have hτc : τ * c < r := by
      have h1 : τ ≤ r / (c + 1) / 2 := by have := min_le_right D (r / (c + 1)); linarith
      have h2 : r / (c + 1) / 2 * c < r := by
        rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      calc τ * c ≤ r / (c + 1) / 2 * c := mul_le_mul_of_nonneg_right h1 hc0
        _ < r := h2
    have hmem : (τ • v : E) ∈ tangentBall E p r :=
      mem_tangentBall_iff_norm.mpr ((hnorm τ hτpos.le).trans_lt hτc)
    have h1 := he.riemannianEDist_expMap hmem
    rw [hnorm τ hτpos.le, hv τ ⟨hτpos.le, hτD⟩, ← IsRiemannianManifold.out,
      hdist τ ⟨hτpos.le, hτD⟩] at h1
    have hc1 : c = 1 := by
      have := (ENNReal.ofReal_eq_ofReal_iff hτpos.le (by positivity)).mp h1
      have h3 : τ * (c - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith
      · linarith
    refine ⟨D • v, ?_, ?_, fun t ht ↦ ?_⟩
    · rw [hv D ⟨hD0, le_rfl⟩, hσD]
    · rw [hDe, hnorm D hD0, hc1, mul_one]
    · have htD : t * D ∈ Icc 0 D := ⟨mul_nonneg ht.1 hD0, by nlinarith [ht.2]⟩
      have e1 : (t • (D • v) : E) = (t * D) • v := smul_smul t D v
      rw [e1, hv (t * D) htD, hdist (t * D) htD]
      exact congrArg ENNReal.ofReal (by rw [hnorm D hD0, hc1, mul_one])
  · have hpq : p = q := by
      have : edist p q = 0 := by rw [hDe, ← hD0', ENNReal.ofReal_zero]
      exact edist_eq_zero.mp this
    subst hpq
    refine ⟨0, expMap_zero p, ?_, fun t _ ↦ ?_⟩
    · rw [edist_self]
      exact (ENNReal.ofReal_eq_zero.mpr (le_of_eq (@norm_zero (TangentSpace 𝓘(ℝ, E) p) _))).symm
    · have e1 : (t • (0 : E) : E) = 0 := smul_zero t
      rw [e1, show expMap (E := E) p (0 : E) = p from expMap_zero p, edist_self]
      exact (ENNReal.ofReal_eq_zero.mpr (by
        rw [show @norm (TangentSpace 𝓘(ℝ, E) p) _ (0 : E) = 0 from
          @norm_zero (TangentSpace 𝓘(ℝ, E) p) _, mul_zero])).symm

end IntermediateCurvature
