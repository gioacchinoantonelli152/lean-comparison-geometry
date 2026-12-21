module

public import RicciGeometry.Splitting.CGFamily
public import RicciGeometry.Splitting.CheegerGromoll

/-!
# Splitting families: adding a line, maximal families, curvature of parallel gradients

* `riemannCurvature_rgrad_eq_zero`: if `Hess f = 0` then `R(a, b) ∇f = 0`;
* `cg_busemann_proj`, `cg_busemann_flow`, `cg_busemann_orth`: the Busemann function of a line lying in
  `{u = 0}` is invariant under the flow of `∇u`, hence orthogonal to `∇u`;
* `IsSplittingFamily.snoc`: a line in `{u_i = 0 ∀ i}` extends the family by `-busemann`;
* `exists_maximal_splittingFamily`: a splitting family not extendable by a line in its level set.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric VectorField FiberBundle
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `Hess f = 0` (the field `∇ f` is parallel) implies `R(a, b) ∇f = 0`. -/
theorem riemannCurvature_rgrad_eq_zero {f : M → ℝ} (hf : CMDiff ∞ f)
    (h : ∀ x, rhess (𝔼 n) f x = 0)
    (x : M) (a b : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    riemannCurvature x a b (rgrad (E := 𝔼 n) f x) = 0 := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hG : CMDiffAt 2 (T% (rgrad (E := 𝔼 n) f)) x :=
    contMDiffAt_rgrad (k := 2) (by norm_num) ((hf x).of_le (by simp))
  have hA : CMDiffAt 2 (T% (extend (𝔼 n) a)) x := contMDiffAt_extend 𝓘(ℝ, 𝔼 n) (𝔼 n) a
  have hB : CMDiffAt 2 (T% (extend (𝔼 n) b)) x := contMDiffAt_extend 𝓘(ℝ, 𝔼 n) (𝔼 n) b
  have h1 := riemannCurvature_eq_curvField (n := n) x hA hB hG
  rw [extend_apply_self, extend_apply_self] at h1
  rw [h1]
  have h0 : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) y),
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (rgrad (E := 𝔼 n) f) y v = 0 :=
    fun y v ↦ by simpa [rhess_apply] using congrArg (fun L ↦ L v) (h y)
  have hz : (fun y : M ↦ (0 : TangentSpace 𝓘(ℝ, 𝔼 n) y)) = 0 := rfl
  have hz' : (fun y : M ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M
      (rgrad (E := 𝔼 n) f) y ((extend (𝔼 n) b) y)) = 0 := funext fun y ↦ h0 y _
  have hz'' : (fun y : M ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M
      (rgrad (E := 𝔼 n) f) y ((extend (𝔼 n) a) y)) = 0 := funext fun y ↦ h0 y _
  have hc : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (rgrad (E := 𝔼 n) f) x = 0 :=
    ContinuousLinearMap.ext (h0 x)
  unfold curvField
  rw [hz', hz'', hc, CovariantDerivative.zero]
  simp

section Busemann

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- The Busemann function `b₊` of a line `γ` inside the level set `{ui = 0}` does not see the
projection: `b₊ y = b₊ (cgProj ui y)`.  By Pythagoras, `d(y, γ t)² = (ui y)² + d(π y, γ t)²`, and
`√(c² + D²) - D → 0` as `D → ∞`. -/
theorem cg_busemann_proj {ui : M → ℝ} (hRic : RicciGE n M 0) (hui : CMDiff ∞ ui)
    (hΔ : ∀ x, rlap (𝔼 n) ui x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 n) ui x‖ ^ 2 = 1)
    {γ : ℝ → M} (hγ : IsGeodesicLine (n := n) γ) (hγN : ∀ t, ui (γ t) = 0) (y : M) :
    busemann (fun t : ℝ≥0 ↦ γ t) y = busemann (fun t : ℝ≥0 ↦ γ t) (cgProj n ui y) := by
  have hL : IsLine (X := MetricOf M) (fun t ↦ toMetricOf (γ t)) := isGeodesicLine_iff.1 hγ
  have T : ∀ x : M, Tendsto (fun t : ℝ≥0 ↦ busemannApprox (fun s : ℝ≥0 ↦ γ s) t x) atTop
      (𝓝 (busemann (fun s : ℝ≥0 ↦ γ s) x)) := fun x ↦
    tendsto_busemann (X := MetricOf M) hL.isRay (toMetricOf x)
  set z := cgProj n ui y with hz
  set c := ui y with hc
  have hd : ∀ a b c : M, (edist a c).toReal ≤ (edist a b).toReal + (edist b c).toReal := by
    intro a b c
    have := dist_triangle (toMetricOf a) (toMetricOf b) (toMetricOf c)
    rwa [dist_toMetricOf, dist_toMetricOf, dist_toMetricOf] at this
  set K := (edist z (γ 0)).toReal with hK
  have hγt : ∀ t : ℝ≥0, (edist (γ t) (γ 0)).toReal = t := fun t ↦ by
    rw [hγ.2 0 t, ENNReal.toReal_ofReal (abs_nonneg _)]
    simp
  have hpy : ∀ t : ℝ≥0, (edist y (γ t)).toReal ^ 2 = c ^ 2 + (edist z (γ t)).toReal ^ 2 := fun t ↦ by
    have := cgProduct_formula hRic hui hΔ hg y (γ t)
    rw [cgProj_of_level hRic hui hΔ hg (hγN t), hγN t, sub_zero] at this
    exact this
  have hlim : Tendsto (fun t : ℝ≥0 ↦ busemannApprox (fun s : ℝ≥0 ↦ γ s) t y -
      busemannApprox (fun s : ℝ≥0 ↦ γ s) t z) atTop (𝓝 0) := by
    have hup : Tendsto (fun t : ℝ≥0 ↦ c ^ 2 / (2 * ((t : ℝ) + -K))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_right _ (-K) (NNReal.tendsto_coe_atTop.2 tendsto_id)).const_mul_atTop two_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards with t
      simp only [busemannApprox]
      have h2 := hpy t
      have h3 : (edist z (γ t)).toReal ≤ (edist y (γ t)).toReal := by
        apply le_of_sq_le_sq _ ENNReal.toReal_nonneg
        nlinarith [sq_nonneg c]
      linarith
    · filter_upwards [eventually_gt_atTop (⟨|K| + 1, by positivity⟩ : ℝ≥0)] with t ht
      have ht' : |K| + 1 < (t : ℝ) := ht
      simp only [busemannApprox]
      set A := (edist y (γ t)).toReal with hA
      set D := (edist z (γ t)).toReal with hD
      have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
      have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
      have hDt : (t : ℝ) - K ≤ D := by
        have h1 := hd (γ t) z (γ 0)
        rw [edist_comm (γ t) z] at h1
        have := hγt t
        linarith
      have hpos : 0 < (t : ℝ) + -K := by linarith [le_abs_self K]
      have hAD : A ^ 2 = c ^ 2 + D ^ 2 := hpy t
      have hAD' : (A - D) * (A + D) = c ^ 2 := by nlinarith
      have hge : D ≤ A := le_of_sq_le_sq (by nlinarith [sq_nonneg c]) hA0
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hge) hD0]
  have h0 := tendsto_nhds_unique ((T y).sub (T z)) hlim
  linarith

/-- Busemann invariance: `b₊ ∘ Φ_s = b₊` for the flow `Φ` of `∇ ui`, when the line lies in `{ui = 0}`. -/
theorem cg_busemann_flow {ui : M → ℝ} (hRic : RicciGE n M 0) (hui : CMDiff ∞ ui)
    (hΔ : ∀ x, rlap (𝔼 n) ui x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 n) ui x‖ ^ 2 = 1)
    {γ : ℝ → M} (hγ : IsGeodesicLine (n := n) γ) (hγN : ∀ t, ui (γ t) = 0) (s : ℝ) (x : M) :
    busemann (fun t : ℝ≥0 ↦ γ t) (cgFlow n ui s x) = busemann (fun t : ℝ≥0 ↦ γ t) x := by
  have hy : ∀ r : ℝ, cgProj n ui (cgFlow n ui r (cgProj n ui x)) = cgProj n ui x := fun r ↦
    cgProj_flow hRic hui hΔ hg r (cgProj_level hRic hui hΔ hg x)
  have e1 : x = cgFlow n ui (ui x) (cgProj n ui x) := (cgFlow_cgProj hRic hui hΔ hg x).symm
  have e2 : cgFlow n ui s x = cgFlow n ui (s + ui x) (cgProj n ui x) := by
    rw [cgFlow_add hRic hui hΔ hg, ← e1]
  rw [cg_busemann_proj hRic hui hΔ hg hγ hγN (cgFlow n ui s x), e2, hy,
    cg_busemann_proj hRic hui hΔ hg hγ hγN x]

set_option backward.isDefEq.respectTransparency false in
/-- The gradient of the Busemann function of a line in `{ui = 0}` is orthogonal to `∇ ui`. -/
theorem cg_busemann_orth {ui : M → ℝ} (hRic : RicciGE n M 0) (hui : CMDiff ∞ ui)
    (hΔ : ∀ x, rlap (𝔼 n) ui x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 n) ui x‖ ^ 2 = 1)
    {γ : ℝ → M} (hγ : IsGeodesicLine (n := n) γ) (hγN : ∀ t, ui (γ t) = 0)
    (hb : CMDiff ∞ (busemann (fun t : ℝ≥0 ↦ γ t))) (x : M) :
    ⟪rgrad (E := 𝔼 n) (busemann (fun t : ℝ≥0 ↦ γ t)) x, rgrad (E := 𝔼 n) ui x⟫ = 0 := by
  set b := busemann (fun t : ℝ≥0 ↦ γ t) with hbdef
  have hmd : ∀ y, MDiffAt b y := fun y ↦ (hb y).mdifferentiableAt (by simp)
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ b (cgFlow n ui s x))
      ⟪rgrad (E := 𝔼 n) b (cgFlow n ui s x), rgrad (E := 𝔼 n) ui (cgFlow n ui s x)⟫ s := fun s ↦ by
    have h := (hmd _).hasMFDerivAt.comp s (cgFlow_isMIntegralCurve hRic hui hΔ hg x s)
    have h1 := hasMFDerivAt_iff_hasFDerivAt.mp h
    refine h1.hasDerivAt.congr_deriv ?_
    change mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) b (cgFlow n ui s x)
      ((1 : ℝ →L[ℝ] ℝ) 1 • rgrad (E := 𝔼 n) ui (cgFlow n ui s x)) = _
    rw [show (1 : ℝ →L[ℝ] ℝ) 1 = 1 from rfl, one_smul]
    exact (inner_rgrad (E := 𝔼 n) b (cgFlow n ui s x) _).symm
  have hconst : (fun s : ℝ ↦ b (cgFlow n ui s x)) = fun _ ↦ b x :=
    funext fun s ↦ cg_busemann_flow hRic hui hΔ hg hγ hγN s x
  have h0 := hd 0
  rw [hconst] at h0
  have := h0.unique (hasDerivAt_const _ _)
  rw [cgFlow_zero] at this
  exact this

end Busemann

section Snoc

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- A line `γ` in `{u_i = 0 ∀ i}` extends a splitting family by `w = -b₊`. -/
theorem IsSplittingFamily.snoc (hRic : RicciGE n M 0) {d : ℕ} {u : Fin d → M → ℝ}
    (hu : IsSplittingFamily (n := n) u) {γ : ℝ → M} (hγ : IsGeodesicLine (n := n) γ)
    (hγN : ∀ t i, u i (γ t) = 0) :
    ∃ w : M → ℝ, IsSplittingFamily (n := n) (Fin.snoc u w : Fin (d + 1) → M → ℝ) := by
  obtain ⟨-, hb, hΔ, hg⟩ := cheeger_gromoll_busemann hRic hγ
  set b : M → ℝ := busemann (fun t : ℝ≥0 ↦ γ t) with hbdef
  have hgi : ∀ i x, ‖rgrad (E := 𝔼 n) (u i) x‖ ^ 2 = 1 := fun i x ↦ by
    have := hu.2.2 i i x
    rw [real_inner_self_eq_norm_sq] at this
    simpa using this
  have horth : ∀ i x, ⟪rgrad (E := 𝔼 n) (fun z ↦ -b z) x, rgrad (E := 𝔼 n) (u i) x⟫ = 0 :=
    fun i x ↦ by
      rw [rgrad_neg, inner_neg_left,
        cg_busemann_orth hRic (hu.1 i) (hu.2.1 i) (hgi i) hγ (fun t ↦ hγN t i) hb x, neg_zero]
  refine ⟨fun z ↦ -b z, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa using hb.neg
    · simpa using hu.1 i
  · intro i x
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Fin.snoc_last]
      have := rlap_sub_apply (n := n) (f := fun _ : M ↦ (0 : ℝ)) (g := b) (x := x)
        contMDiffAt_const ((hb.of_le (by simp)) x)
      simp only [zero_sub] at this
      rw [this, rlap_const, hΔ x]; simp
    · simpa using hu.2.1 i x
  · intro i j x
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp only [Fin.snoc_last, ite_true]
      rw [real_inner_self_eq_norm_sq, rgrad_neg, norm_neg, hg x]; norm_num
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j).ne', ite_false]
      exact (horth j x)
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last i).ne, ite_false]
      rw [real_inner_comm]; exact horth i x
    · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
      exact hu.2.2 i j x

/-- **Maximal splitting family**: there is a splitting family `u` such that `{u = 0}` contains no line. -/
theorem exists_maximal_splittingFamily (hRic : RicciGE n M 0) :
    ∃ d, ∃ u : Fin d → M → ℝ, IsSplittingFamily (n := n) u ∧
      ¬ ∃ γ : ℝ → M, IsGeodesicLine (n := n) γ ∧ ∀ t i, u i (γ t) = 0 := by
  classical
  set P : ℕ → Prop := fun d ↦ ∃ u : Fin d → M → ℝ, IsSplittingFamily (n := n) u with hP
  have h0 : P 0 := ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hspec : P (Nat.findGreatest P n) := Nat.findGreatest_spec (P := P) (Nat.zero_le n) h0
  obtain ⟨u, hu⟩ := hspec
  refine ⟨_, u, hu, ?_⟩
  rintro ⟨γ, hγ, hγN⟩
  obtain ⟨w, hw⟩ := hu.snoc hRic hγ hγN
  have hle : Nat.findGreatest P n + 1 ≤ n := hw.card_le
  have := Nat.le_findGreatest (P := P) hle ⟨_, hw⟩
  omega

end Snoc

end RicciGeometry
