module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Curves on a round sphere (Obata)

Pure Euclidean geometry, no manifold.

* `norm_sub_eq_two_mul_sin_half_angle` (chord-angle): for `‖x‖ = ‖y‖ = R`,
  `‖x - y‖ = 2 R sin (∠(x, y) / 2)`.
* `mul_angle_le_two_mul_arcsin`: if moreover `‖x - y‖ ≤ h` then `R ∠(x, y) ≤ 2 R arcsin (h / 2R)`.
* `sphere_curve_angle_le` (the sphere-curve lemma): if `c` is continuous on `[a, b]`, `‖c t‖ = R`,
  differentiable on `(a, b)` with `‖c'‖ ≤ 1`, then `R ∠(c a, c b) ≤ b - a`.
  The proof subdivides `[a, b]` into `n` pieces, bounds each piece by the chord-angle estimate and
  lets `n → ∞` (`arcsin u / u → 1`).
-/

@[expose] public section

noncomputable section

open Set Filter InnerProductGeometry
open scoped Topology Real RealInnerProductSpace

namespace RicciGeometry

section Chord

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Chord-angle identity**: for `‖x‖ = ‖y‖ = R`, `‖x - y‖ = 2 R sin (∠(x, y) / 2)`. -/
theorem norm_sub_eq_two_mul_sin_half_angle {x y : V} {R : ℝ} (hx : ‖x‖ = R) (hy : ‖y‖ = R) :
    ‖x - y‖ = 2 * R * Real.sin (angle x y / 2) := by
  have hR : 0 ≤ R := hx ▸ norm_nonneg x
  have h1 : ‖x - y‖ ^ 2 = 2 * R ^ 2 * (1 - Real.cos (angle x y)) := by
    rw [norm_sub_sq_real, hx, hy, ← cos_angle_mul_norm_mul_norm, hx, hy]; ring
  have h2 : Real.cos (angle x y) = 1 - 2 * Real.sin (angle x y / 2) ^ 2 := by
    have := Real.cos_two_mul (angle x y / 2)
    rw [show 2 * (angle x y / 2) = angle x y by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (angle x y / 2)]
  have hs : 0 ≤ Real.sin (angle x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [angle_nonneg x y])
      (by linarith [angle_le_pi x y, Real.pi_pos])
  have h3 : ‖x - y‖ ^ 2 = (2 * R * Real.sin (angle x y / 2)) ^ 2 := by
    rw [h1, h2]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h3

/-- If `‖x‖ = ‖y‖ = R` and `‖x - y‖ ≤ h`, then `R ∠(x, y) ≤ 2 R arcsin (h / 2R)`. -/
theorem mul_angle_le_two_mul_arcsin {x y : V} {R h : ℝ} (hR : 0 < R) (hx : ‖x‖ = R)
    (hy : ‖y‖ = R) (hxy : ‖x - y‖ ≤ h) :
    R * angle x y ≤ 2 * R * Real.arcsin (h / (2 * R)) := by
  have e := norm_sub_eq_two_mul_sin_half_angle hx hy
  have hs : Real.sin (angle x y / 2) ≤ h / (2 * R) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h1 : Real.arcsin (Real.sin (angle x y / 2)) = angle x y / 2 :=
    Real.arcsin_sin (by linarith [angle_nonneg x y, Real.pi_pos])
      (by linarith [angle_le_pi x y])
  have h2 := Real.arcsin_le_arcsin hs
  rw [h1] at h2
  nlinarith

end Chord

section Curve

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The chord of a curve with speed `≤ 1` is at most the parameter length. -/
theorem norm_sub_le_of_hasDerivAt {c c' : ℝ → V} {a b : ℝ} (hc : ContinuousOn c (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt c (c' t) t) (hc' : ∀ t ∈ Ioo a b, ‖c' t‖ ≤ 1)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    ‖c y - c x‖ ≤ y - x := by
  -- first for `x` in the open interval `(a, y)`
  have key : ∀ x ∈ Ioo a y, ‖c y - c x‖ ≤ y - x := by
    intro x hx'
    have hxb : x ∈ Icc a b := ⟨hx'.1.le, hx'.2.le.trans hy.2⟩
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment (f := c) (f' := c') (C := 1)
      (a := x) (b := y) (hc.mono (Icc_subset_Icc hx'.1.le hy.2))
      (fun z hz ↦ (hd z ⟨hx'.1.trans_le hz.1, lt_of_lt_of_le hz.2 hy.2⟩).hasDerivWithinAt)
      (fun z hz ↦ hc' z ⟨hx'.1.trans_le hz.1, lt_of_lt_of_le hz.2 hy.2⟩) y ⟨hx'.2.le, le_rfl⟩
    simpa using h
  rcases hxy.eq_or_lt with hyx | hyx
  · subst hyx; simp
  rcases hx.1.eq_or_lt with rfl | hxa
  · -- `x = a`: let `x' → a+`
    have hcw : ContinuousWithinAt c (Ioo a y) a :=
      (hc a hx).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hy.2))
    have h2 : Tendsto c (𝓝[>] a) (𝓝 (c a)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hyx]; exact hcw.tendsto
    have hlim1 : Tendsto (fun x' ↦ ‖c y - c x'‖) (𝓝[>] a) (𝓝 ‖c y - c a‖) :=
      (tendsto_const_nhds.sub h2).norm
    have hlim2 : Tendsto (fun x' : ℝ ↦ y - x') (𝓝[>] a) (𝓝 (y - a)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
    filter_upwards [Ioo_mem_nhdsGT hyx] with x' hx'
    exact key x' hx'
  · exact key x ⟨hxa, hyx⟩

/-- Subdivision estimate: the angle between `c a` and the `i`-th point of the uniform subdivision of
`[a, b]` into `n` pieces is at most `i` times the chord-angle bound. -/
theorem mul_angle_le_subdivision {c c' : ℝ → V} {R a b : ℝ} (hR : 0 < R)
    (hc : ContinuousOn c (Icc a b)) (hn : ∀ t ∈ Icc a b, ‖c t‖ = R)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt c (c' t) t) (hc' : ∀ t ∈ Ioo a b, ‖c' t‖ ≤ 1)
    (hab : a ≤ b) {n : ℕ} (hn0 : 0 < n) (i : ℕ) (hi : i ≤ n) :
    R * angle (c a) (c (a + i * ((b - a) / n))) ≤
      i * (2 * R * Real.arcsin (((b - a) / n) / (2 * R))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set h : ℝ := (b - a) / n with hh
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hab) hnR.le
  have hmem : ∀ j : ℕ, j ≤ n → a + j * h ∈ Icc a b := by
    intro j hj
    refine ⟨by have : 0 ≤ (j : ℝ) * h := by positivity
               linarith, ?_⟩
    have : (j : ℝ) * h ≤ n * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh0
    have e : (n : ℝ) * h = b - a := by rw [hh]; field_simp
    linarith
  induction i with
  | zero =>
    have ha : c a ≠ 0 := by
      intro h0
      have := hn a ⟨le_rfl, hab⟩
      rw [h0, norm_zero] at this
      exact hR.ne this
    simp [angle_self ha]
  | succ i ih =>
    have ih' := ih (Nat.le_of_succ_le hi)
    have h1 := angle_le_angle_add_angle (c a) (c (a + i * h)) (c (a + (i + 1 : ℕ) * h))
    have hi1 := hmem (i + 1) hi
    have hi0 := hmem i (Nat.le_of_succ_le hi)
    have hle : a + i * h ≤ a + (i + 1 : ℕ) * h := by
      push_cast; nlinarith
    have hch := norm_sub_le_of_hasDerivAt hc hd hc' hi0 hi1 hle
    have hch' : ‖c (a + i * h) - c (a + (i + 1 : ℕ) * h)‖ ≤ h := by
      rw [norm_sub_rev]
      refine hch.trans ?_
      push_cast; linarith
    have h2 := mul_angle_le_two_mul_arcsin hR (hn _ hi0) (hn _ hi1) hch'
    push_cast at h1 h2 ih' ⊢
    nlinarith

/-- **The sphere-curve lemma.** A curve on the sphere of radius `R` in a Euclidean space, continuous
on `[a, b]` and differentiable on `(a, b)` with speed at most `1`, satisfies
`R ∠(c a, c b) ≤ b - a`. -/
theorem sphere_curve_angle_le {N : ℕ} {R a b : ℝ} {c c' : ℝ → EuclideanSpace ℝ (Fin N)}
    (hR : 0 < R) (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (hn : ∀ t ∈ Icc a b, ‖c t‖ = R) (hd : ∀ t ∈ Ioo a b, HasDerivAt c (c' t) t)
    (hc' : ∀ t ∈ Ioo a b, ‖c' t‖ ≤ 1) :
    R * angle (c a) (c b) ≤ b - a := by
  rcases hab.eq_or_lt with hba | hba
  · subst hba
    have ha : c a ≠ 0 := by
      intro h0
      have := hn a ⟨le_rfl, le_rfl⟩
      rw [h0, norm_zero] at this
      exact hR.ne this
    simp [angle_self ha]
  set L : ℝ := b - a with hL
  have hL0 : 0 < L := sub_pos.2 hba
  -- `u n = L / (2 R n) → 0`
  set u : ℕ → ℝ := fun n ↦ (L / (2 * R)) / n with hu
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hupos : ∀ᶠ n : ℕ in atTop, 0 < u n := by
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    exact div_pos (by positivity) this
  have hu' : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hu0, hupos.mono fun n hn ↦ hn.ne'⟩
  -- `arcsin u / u → 1`
  have hder := Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have hslope := hder.tendsto_slope_zero
  have hs1 : Tendsto (fun n ↦ Real.arcsin (u n) / u n) atTop (𝓝 1) := by
    have h := hslope.comp hu'
    simp only [zero_add, Real.arcsin_zero, sub_zero, smul_eq_mul, Function.comp_def] at h
    simp only [Real.sqrt_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at h
    refine h.congr fun n ↦ ?_
    rw [inv_mul_eq_div]
  have hlim : Tendsto (fun n ↦ L * (Real.arcsin (u n) / u n)) atTop (𝓝 (L * 1)) :=
    hs1.const_mul L
  have hev : ∀ᶠ n : ℕ in atTop, R * angle (c a) (c b) ≤ L * (Real.arcsin (u n) / u n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have h := mul_angle_le_subdivision hR hc hn hd hc' hab hn0 n le_rfl
    have e1 : a + (n : ℝ) * ((b - a) / n) = b := by field_simp; ring
    rw [e1] at h
    refine h.trans (le_of_eq ?_)
    have e2 : ((b - a) / n) / (2 * R) = u n := by
      simp only [hu, hL]; field_simp
    rw [e2]
    have hun : 0 < u n := div_pos (by positivity) hnR
    simp only [hu, hL] at hun ⊢
    field_simp
  have := ge_of_tendsto hlim hev
  rwa [mul_one] at this

end Curve

section GreatArc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The great-circle arc `t ↦ cos (√k t) a + (sin (√k t) / √k) w` of the sphere of radius `1/√k`
through `a` with initial direction `w`. -/
def greatArc (k : ℝ) (a w : V) (t : ℝ) : V :=
  Real.cos (√k * t) • a + (Real.sin (√k * t) / √k) • w

/-- The great-circle arc stays on the sphere of radius `1/√k`. -/
theorem norm_greatArc {k : ℝ} (hk : 0 < k) {a w : V} (ha : ‖a‖ = 1 / √k) (hw : ‖w‖ = 1)
    (haw : ⟪a, w⟫ = 0) (t : ℝ) : ‖greatArc k a w t‖ = 1 / √k := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have h : ‖greatArc k a w t‖ ^ 2 = (1 / √k) ^ 2 := by
    unfold greatArc
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, haw,
      ha, hw]
    rw [mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (√k * t)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

/-- The derivative of the great-circle arc. -/
theorem hasDerivAt_greatArc {k : ℝ} (hk : 0 < k) (a w : V) (t : ℝ) :
    HasDerivAt (greatArc k a w) ((-(√k * Real.sin (√k * t))) • a + Real.cos (√k * t) • w) t := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (√k * t)) (-(√k * Real.sin (√k * t))) t := by
    have := ((hasDerivAt_id t).const_mul (√k)).cos
    simp only [id, mul_one] at this
    convert this using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (√k * t) / √k) (Real.cos (√k * t)) t := by
    have := (((hasDerivAt_id t).const_mul (√k)).sin).div_const (√k)
    simp only [id, mul_one] at this
    convert this using 1
    field_simp
  exact (h1.smul_const a).add (h2.smul_const w)

/-- The great-circle arc has unit speed. -/
theorem norm_deriv_greatArc {k : ℝ} (hk : 0 < k) {a w : V} (ha : ‖a‖ = 1 / √k) (hw : ‖w‖ = 1)
    (haw : ⟪a, w⟫ = 0) (t : ℝ) :
    ‖(-(√k * Real.sin (√k * t))) • a + Real.cos (√k * t) • w‖ = 1 := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have h : ‖(-(√k * Real.sin (√k * t))) • a + Real.cos (√k * t) • w‖ ^ 2 = 1 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, haw,
      ha, hw]
    rw [mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (√k * t)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

/-- Along the great-circle arc, `∠(a, c t) = √k t` for `0 ≤ t ≤ π/√k`. -/
theorem angle_greatArc {k : ℝ} (hk : 0 < k) {a w : V} (ha : ‖a‖ = 1 / √k) (hw : ‖w‖ = 1)
    (haw : ⟪a, w⟫ = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ π / √k) :
    angle a (greatArc k a w t) = √k * t := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have hn := norm_greatArc hk ha hw haw t
  have hin : ⟪a, greatArc k a w t⟫ = Real.cos (√k * t) * (1 / √k) ^ 2 := by
    unfold greatArc
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, haw, real_inner_self_eq_norm_sq,
      ha]
    ring
  unfold angle
  rw [hin, ha, hn]
  have : Real.cos (√k * t) * (1 / √k) ^ 2 / (1 / √k * (1 / √k)) = Real.cos (√k * t) := by
    field_simp
  rw [this]
  exact Real.arccos_cos (by positivity) (by rwa [le_div_iff₀ hs, mul_comm] at ht)

/-- In a space of dimension at least two every vector has a unit vector orthogonal to it. -/
theorem exists_unit_inner_eq_zero {N : ℕ} (hN : 2 ≤ N) (a : EuclideanSpace ℝ (Fin N)) :
    ∃ u : EuclideanSpace ℝ (Fin N), ‖u‖ = 1 ∧ ⟪a, u⟫ = 0 := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := ℝ ∙ a with hK
  have h1 := Submodule.finrank_add_finrank_orthogonal K
  have h2 : Module.finrank ℝ K ≤ 1 := by
    by_cases ha : a = 0
    · rw [hK, ha, Submodule.span_zero_singleton, finrank_bot]; norm_num
    · exact (finrank_span_singleton ha).le
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have h4 : 0 < Module.finrank ℝ Kᗮ := by omega
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h4
  have hu0 : (u : EuclideanSpace ℝ (Fin N)) ≠ 0 := fun h ↦ hu (Subtype.ext h)
  refine ⟨‖(u : EuclideanSpace ℝ (Fin N))‖⁻¹ • (u : EuclideanSpace ℝ (Fin N)), ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
  · rw [real_inner_smul_right]
    have := (Submodule.mem_orthogonal K u).1 u.2 a (Submodule.mem_span_singleton_self a)
    rw [this, mul_zero]

/-- **Great-circle arc between two points**: if `‖a‖ = ‖b‖ = 1/√k` and some unit vector is
orthogonal to `a`, there is a unit vector `w ⊥ a` with `greatArc k a w (∠(a, b)/√k) = b`. -/
theorem exists_greatArc_eq {k : ℝ} (hk : 0 < k) {a b : V} (ha : ‖a‖ = 1 / √k)
    (hb : ‖b‖ = 1 / √k) (hu : ∃ u : V, ‖u‖ = 1 ∧ ⟪a, u⟫ = 0) :
    ∃ w : V, ‖w‖ = 1 ∧ ⟪a, w⟫ = 0 ∧ greatArc k a w (angle a b / √k) = b := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha; exact (one_div_pos.2 hs).ne ha
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hb; exact (one_div_pos.2 hs).ne hb
  set θ := angle a b with hθ
  have hcos : Real.cos θ = ⟪a, b⟫ * (√k) ^ 2 := by
    rw [hθ, cos_angle, ha, hb]; field_simp
  have hsc : √k * (θ / √k) = θ := by field_simp
  set b' : V := b - Real.cos θ • a with hb'
  have hab' : ⟪a, b'⟫ = 0 := by
    rw [hb', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha, hcos]
    field_simp; ring
  have hnb' : ‖b'‖ = Real.sin θ / √k := by
    have hdec : b = b' + Real.cos θ • a := by rw [hb']; abel
    have h : ‖b'‖ ^ 2 = (Real.sin θ / √k) ^ 2 := by
      have e := norm_add_sq_real b' (Real.cos θ • a)
      rw [← hdec, hb, norm_smul, real_inner_smul_right, real_inner_comm, hab', ha] at e
      rw [Real.norm_eq_abs, mul_pow, sq_abs] at e
      have e2 : ‖b'‖ ^ 2 = (1 / √k) ^ 2 - Real.cos θ ^ 2 * (1 / √k) ^ 2 := by linarith
      have h5 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [e2, div_pow, div_pow, h5]
      ring
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg a b) (angle_le_pi a b)
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h
  by_cases hsin : Real.sin θ = 0
  · obtain ⟨u, hu1, hu2⟩ := hu
    refine ⟨u, hu1, hu2, ?_⟩
    have hb'0 : b' = 0 := norm_eq_zero.1 (by rw [hnb', hsin]; simp)
    have : b = Real.cos θ • a := by rw [← sub_eq_zero]; exact hb'0
    unfold greatArc
    rw [hsc, hsin, zero_div, zero_smul, add_zero, this]
  · have hpos : 0 < Real.sin θ := lt_of_le_of_ne
      (Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg a b) (angle_le_pi a b)) (Ne.symm hsin)
    refine ⟨(√k / Real.sin θ) • b', ?_, ?_, ?_⟩
    · rw [norm_smul, hnb', Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    · rw [real_inner_smul_right, hab', mul_zero]
    · unfold greatArc
      rw [hsc, smul_smul, show Real.sin θ / √k * (√k / Real.sin θ) = 1 by field_simp, one_smul, hb']
      abel

end GreatArc

end RicciGeometry
