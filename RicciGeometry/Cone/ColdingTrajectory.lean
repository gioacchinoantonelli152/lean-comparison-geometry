module

public import RicciGeometry.Cone.ColdingFlow
public import RicciGeometry.Cone.Prop188Connected

/-!
# Gradient-flow trajectories of an almost conical function

Deterministic part of the M-level proof of Colding's estimate (37) (lecture notes, p. 131;
lead decision 5.2 of 2026-11-25). Let `w` be smooth with gradient flow `Φ` and let
`|w − d_p²| ≤ θ` on `B_1(p) ∖ B_{ε₁}(p)`. Along the flow line `c(s) = Φ_s x`:

* `w ∘ c` is nondecreasing (`d/ds w(c s) = |∇w|²`);
* (*in the region*) as long as `w(c s) ≤ (1 − η)²`, the line stays in the closed annulus
  `trajRegion p ε₁ η = {2ε₁ ≤ d_p ≤ 1 − η/2}` (`flow_mem_trajRegion`, a clopen argument);
* (*reaching*) if `∫_0^T ||∇w|² − 4w|(c s) ds ≤ κ ≤ 1` while the line is in the region, then
  `w ∘ c` reaches `(1 − η)²` before the time `1/(16 ε₁²)`;
* (*almost minimizing*) the length of `c` up to that time is at most
  `(1 − η) − √(w x) + κ/(4ε₁)`, because `|∇w| ≤ (|∇w|² + ||∇w|² − 4w|)/(2√w)`.

The result is `flow_reaches_level`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

/-- `|√a − √b| ≤ √|a − b|` for `a, b ≥ 0`. -/
theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |√a - √b| ≤ √|a - b| := by
  refine Real.abs_le_sqrt ?_
  have hs := Real.sqrt_nonneg a
  have ht := Real.sqrt_nonneg b
  have e : a - b = (√a - √b) * (√a + √b) := by
    have := Real.sq_sqrt ha; have := Real.sq_sqrt hb; nlinarith
  rw [e, abs_mul, abs_of_nonneg (add_nonneg hs ht)]
  have h1 : |√a - √b| ≤ √a + √b := by
    rw [abs_le]; constructor <;> linarith
  calc (√a - √b) ^ 2 = |√a - √b| * |√a - √b| := by rw [← sq, sq_abs]
    _ ≤ |√a - √b| * (√a + √b) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- A nonnegative continuous function with small lower integral on `[0, T]` has small
interval integral. -/
theorem intervalIntegral_le_of_lintegral_le {f : ℝ → ℝ} {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    (hf : ContinuousOn f (Icc 0 T)) (hf0 : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (h : ∫⁻ s in Icc 0 T, ENNReal.ofReal (f s) ≤ ENNReal.ofReal κ) :
    ∫ s in (0 : ℝ)..T, f s ≤ κ := by
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  have hi : IntegrableOn f (Icc 0 T) := hf.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hf0))] at h
  exact (ENNReal.ofReal_le_ofReal_iff hκ).1 h

section Metric

variable {M : Type*} [EMetricSpace M] [ConnectedSpace M]

theorem toReal_edist_triangle (a b c : M) :
    (edist a c).toReal ≤ (edist a b).toReal + (edist b c).toReal :=
  ENNReal.toReal_le_add (edist_triangle a b c) (edist_ne_top_of_connectedSpace a b)
    (edist_ne_top_of_connectedSpace b c)

end Metric

/-- The closed annulus `{2ε₁ ≤ d_p ≤ 1 − η/2}` in which the relevant flow lines stay. -/
def trajRegion {M : Type*} [EMetricSpace M] (p : M) (ε₁ η : ℝ) : Set M :=
  {y | 2 * ε₁ ≤ distFn p y ∧ distFn p y ≤ 1 - η / 2}

theorem isClosed_trajRegion {M : Type*} [EMetricSpace M] [ConnectedSpace M] (p : M)
    (ε₁ η : ℝ) : IsClosed (trajRegion p ε₁ η) :=
  (isClosed_le continuous_const (lipschitzWith_distFn p).continuous).inter
    (isClosed_le (lipschitzWith_distFn p).continuous continuous_const)

section Traj

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {Φ : ℝ → M → M}

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
/-- The distance travelled along a flow line is at most its length. -/
theorem flow_edist_le_lintegral (hΦ : IsFlow V Φ) (x : M) {T : ℝ} (hT : 0 ≤ T) :
    edist x (Φ T x) ≤ ∫⁻ t in Icc 0 T, ‖V (Φ t x)‖ₑ := by
  have hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, 𝔼 n) 1 (fun s ↦ Φ s x) (Icc 0 T) :=
    ((hΦ.contMDiff_curve x).of_le (by exact_mod_cast le_top)).contMDiffOn
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n))]
  refine (riemannianEDist_le_pathELength hγ (hΦ.zero x) rfl hT).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  refine le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_)
  rw [hΦ.mfderiv_curve]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {w : M → ℝ}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
theorem continuous_norm_rgrad_of_contMDiff (hw : CMDiff ∞ w) :
    Continuous fun y ↦ ‖rgrad (E := 𝔼 n) w y‖ := by
  have h := PDE.continuous_inner_rgrad (E := 𝔼 n) hw hw
  have e : (fun y ↦ ‖rgrad (E := 𝔼 n) w y‖) =
      fun y ↦ √⟪rgrad (E := 𝔼 n) w y, rgrad (E := 𝔼 n) w y⟫ := funext fun y ↦ by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [e]; exact Real.continuous_sqrt.comp h

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
theorem continuous_conicalErr_of_contMDiff (hw : CMDiff ∞ w) :
    Continuous fun y ↦ |‖rgrad (E := 𝔼 n) w y‖ ^ 2 - 4 * w y| :=
  (((continuous_norm_rgrad_of_contMDiff hw).pow 2).sub
    (continuous_const.mul hw.continuous)).abs

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem flow_hasDerivAt_comp_self (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) (x : M)
    (s : ℝ) :
    HasDerivAt (fun s ↦ w (Φ s x)) (‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2) s := by
  have h := hΦ.hasDerivAt_comp (f := w) (t := s) (x := x) ((hw _).mdifferentiableAt (by simp))
  rwa [real_inner_self_eq_norm_sq] at h

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem flow_monotone_comp_self (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) (x : M) :
    Monotone fun s ↦ w (Φ s x) :=
  monotone_of_deriv_nonneg (fun s ↦ (flow_hasDerivAt_comp_self hΦ hw x s).differentiableAt)
    fun s ↦ by rw [(flow_hasDerivAt_comp_self hΦ hw x s).deriv]; positivity

variable [ConnectedSpace M]

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- **The flow line stays in the region** as long as `w ∘ c ≤ (1 − η)²`. -/
theorem flow_mem_trajRegion (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) {p x : M}
    {ε₁ η θ : ℝ} (hε₁ : 0 < ε₁) (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hθ : θ ≤ ε₁ ^ 2)
    (hθη : θ < η / 8) (hd : ∀ y ∈ annulus p ε₁ 1, |w y - distFn p y ^ 2| ≤ θ)
    (hx : 3 * ε₁ ≤ distFn p x) (hx1 : distFn p x < 1) {T : ℝ}
    (hT : w (Φ T x) ≤ (1 - η) ^ 2) :
    ∀ s ∈ Icc 0 T, Φ s x ∈ trajRegion p ε₁ η := by
  rcases lt_or_ge T 0 with hTneg | hT0
  · intro s hs; exact absurd (hs.1.trans hs.2) (not_le.2 hTneg)
  have hc : Continuous fun s ↦ Φ s x := (hΦ.contMDiff_curve x).continuous
  have hdp : Continuous (distFn p) := (lipschitzWith_distFn p).continuous
  have hmono := flow_monotone_comp_self hΦ hw x
  have hxA : x ∈ annulus p ε₁ 1 := mem_annulus_iff_distFn.2 ⟨by linarith, hx1⟩
  have hwx := abs_le.1 (hd x hxA)
  have hgap : (1 - η) ^ 2 + θ < (1 - η / 2) ^ 2 := by nlinarith
  -- the key step: a point of the open annulus with `w x ≤ w y ≤ (1 − η)²` lies in the region
  have key : ∀ y ∈ annulus p ε₁ 1, w x ≤ w y → w y ≤ (1 - η) ^ 2 →
      y ∈ trajRegion p ε₁ η := by
    intro y hy h1 h2
    have hwy := abs_le.1 (hd y hy)
    have hd0 := distFn_nonneg p y
    constructor
    · by_contra hlt
      push Not at hlt
      nlinarith [distFn_nonneg p x]
    · by_contra hlt
      push Not at hlt
      nlinarith
  set s₀ : Set ℝ := {σ | Φ σ x ∈ trajRegion p ε₁ η} ∪ Ioi T with hs₀
  have hsub : Icc 0 T ⊆ s₀ := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have e : s₀ ∩ Icc 0 T = {σ | Φ σ x ∈ trajRegion p ε₁ η} ∩ Icc 0 T := by
        ext σ
        simp only [hs₀, mem_inter_iff, mem_union, mem_ofPred_eq, mem_Ioi, mem_Icc]
        constructor
        · rintro ⟨h | h, h1, h2⟩
          · exact ⟨h, h1, h2⟩
          · exact absurd h2 (not_le.2 h)
        · rintro ⟨h, h1, h2⟩; exact ⟨Or.inl h, h1, h2⟩
      rw [e]
      exact ((isClosed_trajRegion p ε₁ η).preimage hc).inter isClosed_Icc
    · left
      show Φ 0 x ∈ trajRegion p ε₁ η
      rw [hΦ.zero]
      exact key x hxA le_rfl (by
        have := hmono hT0
        simp only [hΦ.zero] at this
        linarith)
    · rintro σ ⟨hσ | hσ, hσ0, hσT⟩
      · have hO : IsOpen {σ' | ε₁ < distFn p (Φ σ' x) ∧ distFn p (Φ σ' x) < 1} :=
          (isOpen_lt continuous_const (hdp.comp hc)).inter
            (isOpen_lt (hdp.comp hc) continuous_const)
        have hσO : σ ∈ {σ' | ε₁ < distFn p (Φ σ' x) ∧ distFn p (Φ σ' x) < 1} := by
          obtain ⟨h1, h2⟩ := hσ
          exact ⟨by linarith, by linarith⟩
        refine mem_nhdsWithin.2 ⟨_, hO, hσO, fun σ' ⟨hO', hσ'⟩ ↦ ?_⟩
        by_cases hσ'T : T < σ'
        · exact Or.inr hσ'T
        · push Not at hσ'T
          left
          have hσ'0 : 0 ≤ σ' := hσ0.trans (le_of_lt hσ')
          refine key _ (mem_annulus_iff_distFn.2 ⟨hO'.1.le, hO'.2⟩) ?_ ?_
          · have := hmono hσ'0; simp only [hΦ.zero] at this; exact this
          · exact (hmono hσ'T).trans hT
      · exact absurd hσT (not_lt.2 hσ.le)
  intro s hs
  rcases hsub hs with h | h
  · exact h
  · exact absurd hs.2 (not_le.2 h)

/-- **Trajectories of an almost conical function reach the level `(1 − η)²` along almost
minimizing curves.** -/
theorem flow_reaches_level (hΦ : IsGradFlow (n := n) w Φ) (hw : CMDiff ∞ w) {p x : M}
    {ε₁ η θ κ : ℝ} (hε₁ : 0 < ε₁) (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hθ : θ ≤ ε₁ ^ 2)
    (hθη : θ < η / 8) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hd : ∀ y ∈ annulus p ε₁ 1, |w y - distFn p y ^ 2| ≤ θ)
    (hx : 3 * ε₁ ≤ distFn p x) (hx1 : distFn p x < 1) (hwx : w x < (1 - η) ^ 2)
    (hI : ∀ T ∈ Icc 0 (1 / (16 * ε₁ ^ 2)), (∀ s ∈ Icc 0 T, Φ s x ∈ trajRegion p ε₁ η) →
      ∫⁻ s in Icc 0 T, ENNReal.ofReal |‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 - 4 * w (Φ s x)| ≤
        ENNReal.ofReal κ) :
    ∃ T, 0 ≤ T ∧ (∀ s ∈ Icc 0 T, Φ s x ∈ trajRegion p ε₁ η) ∧ w (Φ T x) = (1 - η) ^ 2 ∧
      (edist x (Φ T x)).toReal ≤ (1 - η) - √(w x) + κ / (4 * ε₁) := by
  set T₀ : ℝ := 1 / (16 * ε₁ ^ 2) with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  have hc : Continuous fun s ↦ Φ s x := (hΦ.contMDiff_curve x).continuous
  have hmono := flow_monotone_comp_self hΦ hw x
  have hder := flow_hasDerivAt_comp_self hΦ hw x
  have hxA : x ∈ annulus p ε₁ 1 := mem_annulus_iff_distFn.2 ⟨by linarith, hx1⟩
  have hwx8 : 8 * ε₁ ^ 2 ≤ w x := by
    have := abs_le.1 (hd x hxA); nlinarith
  have hws : ∀ s, 0 ≤ s → 8 * ε₁ ^ 2 ≤ w (Φ s x) := fun s hs ↦ by
    have := hmono hs; simp only [hΦ.zero] at this; linarith
  set g : ℝ → ℝ := fun s ↦ |‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 - 4 * w (Φ s x)| with hg
  have hgc : Continuous g := (continuous_conicalErr_of_contMDiff hw).comp hc
  have hNc : Continuous fun s ↦ ‖rgrad (E := 𝔼 n) w (Φ s x)‖ :=
    (continuous_norm_rgrad_of_contMDiff hw).comp hc
  have hwc : Continuous fun s ↦ w (Φ s x) := hw.continuous.comp hc
  -- reaching the level
  have hreach : (1 - η) ^ 2 < w (Φ T₀ x) := by
    by_contra hle
    push Not at hle
    have hreg := flow_mem_trajRegion hΦ hw hε₁ hη hη1 hθ hθη hd hx hx1 hle
    have hint := intervalIntegral_le_of_lintegral_le hT₀0.le hκ0 hgc.continuousOn
      (fun s _ ↦ abs_nonneg _) (hI T₀ ⟨hT₀0.le, le_rfl⟩ hreg)
    have hftc : w (Φ T₀ x) - w (Φ 0 x) =
        ∫ s in (0 : ℝ)..T₀, ‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s)
        ((hNc.pow 2).intervalIntegrable _ _)).symm
    have hlow : ∫ s in (0 : ℝ)..T₀, (32 * ε₁ ^ 2 - g s) ≤
        ∫ s in (0 : ℝ)..T₀, ‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on hT₀0.le
        ((continuous_const.sub hgc).intervalIntegrable _ _)
        ((hNc.pow 2).intervalIntegrable _ _) fun s hs ↦ ?_
      have h1 := hws s hs.1
      have h2 := neg_abs_le (‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 - 4 * w (Φ s x))
      simp only [hg]
      linarith
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hgc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlow
    have hT₀e : T₀ * (32 * ε₁ ^ 2) = 2 := by
      rw [hT₀]; field_simp; norm_num
    rw [hΦ.zero] at hftc
    have hw0 : 0 ≤ w x := by nlinarith
    nlinarith
  -- the level is reached at some time `T ≤ T₀`
  obtain ⟨T, hTI, hTw⟩ : ∃ T ∈ Icc 0 T₀, w (Φ T x) = (1 - η) ^ 2 := by
    have := intermediate_value_Icc hT₀0.le hwc.continuousOn
    simp only [hΦ.zero] at this
    exact this ⟨hwx.le, hreach.le⟩
  have hreg := flow_mem_trajRegion hΦ hw hε₁ hη hη1 hθ hθη hd hx hx1 hTw.le
  have hgT := intervalIntegral_le_of_lintegral_le hTI.1 hκ0 hgc.continuousOn
    (fun s _ ↦ abs_nonneg _) (hI T hTI hreg)
  refine ⟨T, hTI.1, hreg, hTw, ?_⟩
  -- the length bound
  set u : ℝ → ℝ := fun s ↦ √(w (Φ s x)) with hu
  have hu2 : ∀ s, 0 ≤ s → 2 * ε₁ ≤ u s := fun s hs ↦ by
    rw [hu]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hws s hs]
  have hderu : ∀ s ∈ uIcc 0 T, HasDerivAt u
      (‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 / (2 * u s)) s := by
    intro s hs
    rw [uIcc_of_le hTI.1] at hs
    have hpos : w (Φ s x) ≠ 0 := by
      have := hws s hs.1; have : 0 < 8 * ε₁ ^ 2 := by positivity
      exact ne_of_gt (by linarith)
    exact (hder s).sqrt hpos
  have huc : ContinuousOn (fun s ↦ ‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 / (2 * u s)) (uIcc 0 T) := by
    refine (hNc.pow 2).continuousOn.div (continuous_const.mul
      (Real.continuous_sqrt.comp hwc)).continuousOn fun s hs ↦ ?_
    rw [uIcc_of_le hTI.1] at hs
    have := hu2 s hs.1
    simp only [hu] at this
    exact ne_of_gt (by linarith)
  have hftcu : u T - u 0 =
      ∫ s in (0 : ℝ)..T, ‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 / (2 * u s) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderu huc.intervalIntegrable).symm
  have hpt : ∀ s ∈ Icc 0 T, ‖rgrad (E := 𝔼 n) w (Φ s x)‖ ≤
      ‖rgrad (E := 𝔼 n) w (Φ s x)‖ ^ 2 / (2 * u s) + g s / (4 * ε₁) := by
    intro s hs
    have hU := hu2 s hs.1
    have hU0 : 0 < u s := by linarith
    have huw : u s ^ 2 = w (Φ s x) := by
      rw [hu]; exact Real.sq_sqrt (by
        have := hws s hs.1; have : 0 < 8 * ε₁ ^ 2 := by positivity
        linarith)
    set a := ‖rgrad (E := 𝔼 n) w (Φ s x)‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have hg0 : 0 ≤ g s := abs_nonneg _
    have hga : g s = |a ^ 2 - 4 * u s ^ 2| := by rw [hg, huw]
    have k1 : a ≤ a ^ 2 / (2 * u s) + g s / (2 * u s) := by
      rw [← add_div, le_div_iff₀ (by linarith), hga]
      rcases le_total (2 * u s) a with h | h
      · nlinarith [abs_nonneg (a ^ 2 - 4 * u s ^ 2)]
      · rw [abs_of_nonpos (by nlinarith)]
        nlinarith
    have k2 : g s / (2 * u s) ≤ g s / (4 * ε₁) :=
      div_le_div_of_nonneg_left hg0 (by positivity) (by linarith)
    linarith
  have hlen : ∫ s in (0 : ℝ)..T, ‖rgrad (E := 𝔼 n) w (Φ s x)‖ ≤ u T - u 0 + κ / (4 * ε₁) := by
    have h1 := intervalIntegral.integral_mono_on hTI.1 (hNc.intervalIntegrable _ _)
      ((huc.intervalIntegrable (μ := volume)).add ((hgc.div_const _).intervalIntegrable _ _)) hpt
    rw [intervalIntegral.integral_add (huc.intervalIntegrable (μ := volume))
      ((hgc.div_const _).intervalIntegrable _ _), intervalIntegral.integral_div, ← hftcu] at h1
    have h2 : (∫ s in (0 : ℝ)..T, g s) / (4 * ε₁) ≤ κ / (4 * ε₁) :=
      div_le_div_of_nonneg_right hgT (by positivity)
    linarith
  have hed := flow_edist_le_lintegral hΦ x hTI.1
  have hlint : ∫⁻ t in Icc 0 T, ‖rgrad (E := 𝔼 n) w (Φ t x)‖ₑ =
      ENNReal.ofReal (∫ s in (0 : ℝ)..T, ‖rgrad (E := 𝔼 n) w (Φ s x)‖) := by
    rw [intervalIntegral.integral_of_le hTI.1, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hNc.continuousOn.integrableOn_Icc
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ (ofReal_norm _).symm
  rw [hlint] at hed
  have huT : u T = 1 - η := by
    show √(w (Φ T x)) = 1 - η
    rw [hTw, Real.sqrt_sq (by linarith)]
  have hu0 : u 0 = √(w x) := by
    show √(w (Φ 0 x)) = √(w x)
    rw [hΦ.zero]
  have hint0 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖rgrad (E := 𝔼 n) w (Φ s x)‖ :=
    intervalIntegral.integral_nonneg hTI.1 fun _ _ ↦ norm_nonneg _
  have := ENNReal.toReal_le_of_le_ofReal hint0 hed
  rw [← huT, ← hu0]
  linarith

end Traj

end RicciGeometry
