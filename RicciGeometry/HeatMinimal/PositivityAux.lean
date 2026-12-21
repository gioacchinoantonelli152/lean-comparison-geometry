module

public import RicciGeometry.HeatMinimal.DirichletKernelBound
public import RicciGeometry.HeatMinimal.SemigroupAnalytic

/-!
# Strict positivity of the Dirichlet heat kernel: the argument for fixed eigendata

For eigendata `E` of an open set `U` and `p = hmHeatKerE E`:

* `hmHeatKerE_eq_zero_of_Ioo`: identity theorem in time. If `p(x,y,·)` vanishes on a nonempty open
  interval of `(0,∞)` then it vanishes on `(0,∞)` (`p(x,y,t) = ⟪k^a_x, P_{t-2a} k^a_y⟫` is real
  analytic in `t > 2a`, for every `a > 0`);
* `hmHeatKerE_self_pos`: the diagonal `p(x,x,t) = ‖k^{t/2}_x‖²` is positive on `U`. If it vanished
  at one time, `k^s_x = 0` for all large `s`, hence (identity theorem) for all `s > 0`, contradicting
  the initial condition `(P_s φ)~(x) → φ(x) = 1` for a cut-off `φ`;
* `hmHeatKerE_chain`: `p(x,z,t) > 0`, `p(z,y,s) > 0` give `p(x,y,t+s) > 0` (semigroup, continuity,
  nonnegativity, open sets have positive volume); hence `p(x,y,·) > 0` propagates forward in time;
* `hmHeatKerE_exists_pos`: on a preconnected `U`, every `y ∈ U` has `p(x,y,t) > 0` for some `t > 0`
  (the set of such `y` is open and relatively closed in `U`);
* `hmHeatKerE_pos`: hence `p(x,y,t) > 0` for all `t > 0` (else `p(x,y,·)` vanishes on `(0,t)`, so
  everywhere by the identity theorem).

Nonnegativity of `p` enters as the hypothesis `hnn` (it is `hmHeatKer_nonneg`, which needs
`[ConnectedSpace M]`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Manifold Bundle Filter Metric Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {hμ : IsRiemannianVolume n M μ} {U : Set M} {hU : IsOpen U}

section Pos

variable [SigmaCompactSpace M]

/-! ### Identity theorem in time -/

/-- **Identity theorem in time**: if `t ↦ p(x,y,t)` vanishes on a nonempty open interval of
`(0,∞)`, it vanishes on `(0,∞)`. -/
theorem hmHeatKerE_eq_zero_of_Ioo (E : HmEig hμ hU) (x y : M) {s e : ℝ} (hs : 0 ≤ s)
    (hse : s < e) (h : ∀ t ∈ Ioo s e, hmHeatKerE E x y t = 0) {t : ℝ} (ht : 0 < t) :
    hmHeatKerE E x y t = 0 := by
  set a := min t e / 4 with ha_def
  have hm : 0 < min t e := lt_min ht (hs.trans_lt hse)
  have ha : 0 < a := by positivity
  have hat : 2 * a < t := by have := min_le_left t e; linarith
  have hae : 2 * a < e := by have := min_le_right t e; linarith
  have hs1 := le_max_left s (2 * a)
  have hs2 := le_max_right s (2 * a)
  have hs'e : max s (2 * a) < e := max_lt hse hae
  have hvan : ∀ r ∈ Ioo (max s (2 * a) - 2 * a) (e - 2 * a),
      ⟪hmKer E a x, hmSG E.b E.hl r (hmKer E a y)⟫ = 0 := by
    intro r hr
    have h1 : 2 * a < r + 2 * a := by linarith [hr.1]
    have h2 := hmHeatKerE_eq_inner_sg E ha h1 x y
    rw [show r + 2 * a - 2 * a = r by ring] at h2
    rw [← h2]
    exact h _ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have key := hmSG_inner_eq_zero_of_Ioo E.b E.hl (hmKer E a x) (hmKer E a y)
    (s := max s (2 * a) - 2 * a) (e := e - 2 * a) (by linarith) (by linarith) hvan
    (t := t - 2 * a) (by linarith)
  rw [hmHeatKerE_eq_inner_sg E ha hat x y]
  exact key

/-! ### The diagonal -/

theorem hmHeatKerE_self (E : HmEig hμ hU) (x : M) (t : ℝ) :
    hmHeatKerE E x x t = ‖hmKer E (t / 2) x‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

/-- A vanishing kernel vector stays zero at later times. -/
theorem hmKer_eq_zero_of_le (E : HmEig hμ hU) {a b : ℝ} (ha : 0 < a) {x : M}
    (h : hmKer E a x = 0) (hab : a ≤ b) : hmKer E b x = 0 := by
  have e := hmKer_add_time E ha (r := b - a) (by linarith) x
  rw [show a + (b - a) = b by ring] at e
  rw [e, h, map_zero]

/-- A test function on `U` equal to `1` at a given point of `U`. -/
theorem hm_exists_test_eq_one (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ φ : M → ℝ, IsTestFnOn (𝔼 n) U φ ∧ φ x = 1 := by
  obtain ⟨η, hη, hc, hts, -, W, -, hKW, hW⟩ :=
    exists_cutoff_manifold (E := 𝔼 n) (M := M) isCompact_singleton hU (singleton_subset_iff.2 hx)
  exact ⟨η, ⟨hη, hc, hts⟩, hW x (hKW rfl)⟩

/-- The kernel vectors at a point of `U` do not all vanish (initial condition). -/
theorem hmKer_not_forall_eq_zero (E : HmEig hμ hU) {x : M} (hx : x ∈ U) :
    ¬ ∀ s, 0 < s → hmKer E s x = 0 := by
  intro h
  obtain ⟨φ, hφ, h1⟩ := hm_exists_test_eq_one (n := n) hU hx
  set ψ : HmTest hμ U := (⟨φ, hφ⟩ : mTestSubmodule (𝔼 n) U)
  have hlim := (hmSGRep_initial E ψ).tendsto_at hx
  have h0 : Tendsto (fun t ↦ hmSGRep E t (hmToL2 hμ U ψ) x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← hmKer_inner E ht hx, h t ht, inner_zero_left])
  have e := tendsto_nhds_unique hlim h0
  have e1 : (ψ : M → ℝ) x = 1 := h1
  rw [e1] at e
  exact one_ne_zero e

/-- **Positivity on the diagonal**: `p(x,x,t) > 0` for `x ∈ U`, `t > 0`. -/
theorem hmHeatKerE_self_pos (E : HmEig hμ hU) {x : M} (hx : x ∈ U) {t : ℝ} (ht : 0 < t) :
    0 < hmHeatKerE E x x t := by
  rcases (sq_nonneg ‖hmKer E (t / 2) x‖).lt_or_eq with h | h
  · rwa [hmHeatKerE_self]
  exfalso
  have hk : hmKer E (t / 2) x = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h.symm)
  refine hmKer_not_forall_eq_zero E hx fun s hs ↦ ?_
  have hvan : ∀ r ∈ Ioo t (t + 1), hmHeatKerE E x x r = 0 := fun r hr ↦ by
    rw [hmHeatKerE_self,
      hmKer_eq_zero_of_le E (by linarith) hk (by linarith [hr.1] : t / 2 ≤ r / 2), norm_zero]
    ring
  have h2 := hmHeatKerE_eq_zero_of_Ioo E x x ht.le (by linarith) hvan (t := 2 * s) (by linarith)
  rw [hmHeatKerE_self, show 2 * s / 2 = s by ring] at h2
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-! ### Continuity, integrability, positivity of integrals -/

theorem hmHeatKerE_continuousOn_right (E : HmEig hμ hU) {x : M} (hx : x ∈ U) {t : ℝ}
    (ht : 0 < t) : ContinuousOn (fun z ↦ hmHeatKerE E x z t) U :=
  (hmHeatKerE_smooth E).continuousOn.comp (f := fun z : M ↦ ((x, z), t))
    (Continuous.continuousOn (by fun_prop)) (fun _ hz ↦ ⟨⟨hx, hz⟩, ht⟩)

theorem hmHeatKerE_continuousOn_left (E : HmEig hμ hU) {y : M} (hy : y ∈ U) {t : ℝ}
    (ht : 0 < t) : ContinuousOn (fun z ↦ hmHeatKerE E z y t) U :=
  (hmHeatKerE_continuousOn_right E hy ht).congr fun z _ ↦ hmHeatKerE_symm E z y t

/-- The semigroup integrand is integrable on `U`. -/
theorem hmHeatKerE_mul_integrableOn (E : HmEig hμ hU) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x y : M) : IntegrableOn (fun z ↦ hmHeatKerE E x z t * hmHeatKerE E z y s) U μ := by
  refine (L2.integrable_inner (hmKer E t x) (hmKer E s y)).congr ?_
  filter_upwards [hmHeatKerE_ae E ht x, hmHeatKerE_ae E hs y] with z h1 h2
  rw [hmHeatKerE_symm E x z t, h1, h2, real_inner_eq_mul, mul_comm]

/-- A nonnegative integrable function on `U`, continuous on `U` and positive at one point of `U`,
has positive integral over `U`. -/
theorem hm_setIntegral_pos (hμ : IsRiemannianVolume n M μ) (hU : IsOpen U) {f : M → ℝ}
    (hf : ContinuousOn f U) (hnn : ∀ z ∈ U, 0 ≤ f z) (hint : IntegrableOn f U μ) {z : M}
    (hz : z ∈ U) (hpos : 0 < f z) : 0 < ∫ w in U, f w ∂μ := by
  have := isOpenPosMeasure_of_isRiemannianVolume hμ
  have hae : 0 ≤ᵐ[μ.restrict U] f := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with w hw using hnn w hw
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae hint]
  have hVo : IsOpen (U ∩ f ⁻¹' Ioi 0) := hf.isOpen_inter_preimage hU isOpen_Ioi
  have hV : 0 < μ (U ∩ f ⁻¹' Ioi 0) := hVo.measure_pos μ ⟨z, hz, hpos⟩
  refine hV.trans_le (measure_mono fun w hw ↦ ⟨?_, hw.1⟩)
  exact (ne_of_gt (show 0 < f w from hw.2))

/-! ### Propagation of positivity -/

variable (E : HmEig hμ hU) (hnn : ∀ x y t, 0 ≤ hmHeatKerE E x y t)

include hnn

/-- **Chaining**: `p(x,z,t) > 0` and `p(z,y,s) > 0` give `p(x,y,t+s) > 0`. -/
theorem hmHeatKerE_chain {x y z : M} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (h1 : 0 < hmHeatKerE E x z t) (h2 : 0 < hmHeatKerE E z y s) :
    0 < hmHeatKerE E x y (t + s) := by
  rw [hmHeatKerE_semigroup E ht hs]
  exact hm_setIntegral_pos hμ hU
    ((hmHeatKerE_continuousOn_right E hx ht).mul (hmHeatKerE_continuousOn_left E hy hs))
    (fun w _ ↦ mul_nonneg (hnn _ _ _) (hnn _ _ _)) (hmHeatKerE_mul_integrableOn E ht hs x y) hz
    (mul_pos h1 h2)

/-- Positivity propagates forward in time. -/
theorem hmHeatKerE_pos_of_lt {x y : M} (hx : x ∈ U) (hy : y ∈ U) {t t' : ℝ} (ht : 0 < t)
    (htt' : t < t') (h : 0 < hmHeatKerE E x y t) : 0 < hmHeatKerE E x y t' := by
  have := hmHeatKerE_chain E hnn hx hy hy ht (by linarith) h
    (hmHeatKerE_self_pos E hy (by linarith : 0 < t' - t))
  rwa [show t + (t' - t) = t' by ring] at this

/-- **Connectedness**: on a preconnected `U`, `p(x,y,t) > 0` for some `t > 0`. -/
theorem hmHeatKerE_exists_pos (hUconn : IsPreconnected U) {x : M} (hx : x ∈ U) :
    ∀ y ∈ U, ∃ t, 0 < t ∧ 0 < hmHeatKerE E x y t := by
  set S : Set M := {y | y ∈ U ∧ ∃ t, 0 < t ∧ 0 < hmHeatKerE E x y t} with hS
  have hSo : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
    obtain ⟨hyU, t, ht, hpos⟩ := hy
    have hVo := (hmHeatKerE_continuousOn_right E hx ht).isOpen_inter_preimage hU
      (isOpen_Ioi (a := (0 : ℝ)))
    exact Filter.mem_of_superset (hVo.mem_nhds ⟨hyU, hpos⟩)
      fun z hz ↦ ⟨hz.1, t, ht, hz.2⟩
  have hsub : U ⊆ S := by
    refine hUconn.subset_of_closure_inter_subset hSo
      ⟨x, hx, hx, 1, one_pos, hmHeatKerE_self_pos E hx one_pos⟩ ?_
    rintro y ⟨hcl, hy⟩
    have hVo := (hmHeatKerE_continuousOn_left E hy one_pos).isOpen_inter_preimage hU
      (isOpen_Ioi (a := (0 : ℝ)))
    obtain ⟨z, hzV, hzS⟩ := mem_closure_iff.1 hcl _ hVo
      ⟨hy, hmHeatKerE_self_pos E hy one_pos⟩
    obtain ⟨hzU, t, ht, hpos⟩ := hzS
    exact ⟨hy, t + 1, by linarith, hmHeatKerE_chain E hnn hx hy hzU ht one_pos hpos hzV.2⟩
  exact fun y hy ↦ (hsub hy).2

/-- **Strict positivity** of `p = hmHeatKerE E` on a preconnected `U` (given nonnegativity). -/
theorem hmHeatKerE_pos (hUconn : IsPreconnected U) {x y : M} (hx : x ∈ U) (hy : y ∈ U) {t : ℝ}
    (ht : 0 < t) : 0 < hmHeatKerE E x y t := by
  by_contra hneg
  have h0 : ∀ r ∈ Ioo 0 t, hmHeatKerE E x y r = 0 := fun r hr ↦ by
    by_contra hr0
    exact hneg (hmHeatKerE_pos_of_lt E hnn hx hy hr.1 hr.2
      (lt_of_le_of_ne (hnn _ _ _) (Ne.symm hr0)))
  obtain ⟨T, hT, hpT⟩ := hmHeatKerE_exists_pos E hnn hUconn hx y hy
  have := hmHeatKerE_eq_zero_of_Ioo E x y le_rfl ht h0 hT
  linarith

end Pos

end RicciGeometry
