module

public import IntermediateCurvature.Analysis.GoodCutoff2
public import IntermediateCurvature.Analysis.WeakMaxPrinciple3
public import IntermediateCurvature.Analysis.LipSmoothing3

/-!
# The Dirichlet problem on the annulus (proof of Proposition 18.8, first step and (α))

Lecture notes, proof of Proposition 18.8, p. 123: "Solve `Δh = 2n` on `B_2(p) ∖ B̄_{ε/2}(p)`,
`h = d_p²` on the boundary … By the maximum principle `sup |h| ≤ C(n, δ, ε)` (α)."

The boundary regularity ("`h ∈ Lip(B̄_2 ∖ B_{ε/2})` by standard regularity theory") is
avoided as follows: the boundary data `d_p²` is replaced by a smooth `g` with
`|g − d_p²| ≤ η` on `B̄_b(p)` and `∫ |∇g − ∇d_p²|² ≤ η` on the annulus (`η` arbitrary, chosen
later), and the boundary condition is read in the `H¹₀` sense (`h − g ∈ H¹₀`). No Lipschitz
regularity up to the boundary is used anywhere.

The "quantitative maximum principle with `φ_k`": the lower bound uses the radial
barrier `A max(d_p, a)^{-n} + C` of `intermediate_curvature` (`ΔF ≥ 2n` weakly on the annulus).

Setting: `M` complete, connected, modelled on `𝔼 n`, `n ≥ 1`, `μ` the Riemannian volume,
`Ric ≥ −κ`, `κ ≥ 0`, `Ω = openAnnulus p a b = {a < d_p < b}`, `0 < a < b`.

* `exists_annulus_poisson_dirichlet` — `g`, `h` as above with `Δh = 2n` on `Ω`;
* `annulus_poisson_bounds` — (α): `−(2 b^{n+2} / aⁿ + η) ≤ h ≤ b² + η` on `Ω`
  (when `(n − 1) κ b² ≤ 1`).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Annulus

variable {M : Type u} [EMetricSpace M]

/-- The open annulus `{y | a < d_p(y) < b}` (`d_p = distFn p`). -/
def openAnnulus (p : M) (a b : ℝ) : Set M := {y | a < distFn p y ∧ distFn p y < b}

variable [ConnectedSpace M]

theorem isOpen_openAnnulus (p : M) (a b : ℝ) : IsOpen (openAnnulus p a b) :=
  (isOpen_lt continuous_const (continuous_distFn p)).inter
    (isOpen_lt (continuous_distFn p) continuous_const)

theorem closure_openAnnulus_subset (p : M) (a b : ℝ) :
    closure (openAnnulus p a b) ⊆ {y | a ≤ distFn p y ∧ distFn p y ≤ b} :=
  closure_minimal (fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩)
    ((isClosed_le continuous_const (continuous_distFn p)).inter
      (isClosed_le (continuous_distFn p) continuous_const))

theorem closure_openAnnulus_ne_univ (p : M) {a b : ℝ} (ha : 0 < a) :
    closure (openAnnulus p a b) ≠ univ := fun h ↦ by
  have := (closure_openAnnulus_subset p a b (h ▸ mem_univ p)).1
  rw [distFn_self] at this; linarith

/-- The clamped square `min(c, d_p)²` is Lipschitz. -/
theorem lipschitzWith_clampSq (p : M) {c : ℝ} (hc : 0 ≤ c) :
    ∃ K : ℝ≥0, LipschitzWith K (fun y ↦ min c (distFn p y) * min c (distFn p y)) := by
  have hL : LipschitzWith 1 (fun y ↦ min c (distFn p y)) := (lipschitzWith_distFn p).const_min c
  have hB : ∀ y, |min c (distFn p y)| ≤ (⟨c, hc⟩ : ℝ≥0) := fun y ↦ by
    rw [abs_of_nonneg (le_min hc (distFn_nonneg p y))]; exact min_le_left _ _
  exact ⟨_, lipschitzWith_mul_of_abs_le hL hL hB hB⟩

end Annulus

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] in
variable (n) in
include n in
theorem isCompact_closure_openAnnulus (p : M) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    IsCompact (closure (openAnnulus p a b)) :=
  (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p (r := ENNReal.ofReal b)
    ENNReal.ofReal_ne_top).of_isClosed_subset isClosed_closure fun _ hy ↦
      (mem_closedEBall_ofReal_iff hb).2 (closure_openAnnulus_subset p a b hy).2

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Near a point with `d_p < c`, the clamped square is `d_p²`; the gradients agree. -/
theorem rgrad_clampSq_eq (p : M) {c : ℝ} {y : M} (hy : distFn p y < c) :
    rgrad (E := 𝔼 n) (fun z ↦ min c (distFn p z) * min c (distFn p z)) y =
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y := by
  refine rgrad_congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_distFn p) continuous_const).mem_nhds hy] with z hz
  rw [min_eq_right (le_of_lt hz), sq]

/-- **The Dirichlet problem on the annulus with smoothed data**: for
`0 < a < b` and `η > 0` there are `g` smooth with compact support, `|g − d_p²| ≤ η` on
`B̄_b(p)` and `∫_Ω |∇g − ∇d_p²|² ≤ η`, and `h` smooth on `Ω = {a < d_p < b}` with `Δh = 2n` on `Ω`
and `h − g ∈ H¹₀(Ω)`. -/
theorem exists_annulus_poisson_dirichlet (hμ : IsRiemannianVolume n M μ) (p : M) {a b η : ℝ}
    (ha : 0 < a) (hab : a < b) (hη : 0 < η) :
    ∃ g h : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
      (∀ y, distFn p y ≤ b → |g y - distFn p y ^ 2| ≤ η) ∧
      IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) g y -
        rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2) (openAnnulus p a b) μ ∧
      ∫ y in openAnnulus p a b, ‖rgrad (E := 𝔼 n) g y -
        rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ ≤ η ∧
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h (openAnnulus p a b) ∧
      (∀ y ∈ openAnnulus p a b, rlap (𝔼 n) h y = 2 * n) ∧
      PDE.IsH10Limit (n := n) μ (openAnnulus p a b) (h - g) := by
  have hb : 0 ≤ b := ha.le.trans hab.le
  set Ω := openAnnulus p a b with hΩ
  set S := closedEBall p (ENNReal.ofReal b) with hS
  have hSc : IsCompact S :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top
  have hΩS : Ω ⊆ S := fun y hy ↦ (mem_closedEBall_ofReal_iff hb).2 hy.2.le
  obtain ⟨K, hK⟩ := lipschitzWith_clampSq p (c := b + 1) (by linarith)
  obtain ⟨g, hg, hgc, hgS, hgi, hgI⟩ := exists_smooth_approx_lipschitz hμ hK hSc hη
  have hgeq : ∀ y ∈ Ω, rgrad (E := 𝔼 n) (fun z ↦ min (b + 1) (distFn p z) *
      min (b + 1) (distFn p z)) y = rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y :=
    fun y hy ↦ rgrad_clampSq_eq p (hy.2.trans (lt_add_one b))
  have hΩm : MeasurableSet Ω := (isOpen_openAnnulus p a b).measurableSet
  have hi : IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 n) g y -
      rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2) Ω μ :=
    (hgi.mono_set hΩS).congr_fun (fun y hy ↦ by simp only [hgeq y hy]) hΩm
  obtain ⟨h, hh, hΔ, hH⟩ := PDE.exists_poisson_dirichlet hμ (isOpen_openAnnulus p a b)
    (isCompact_closure_openAnnulus n p a hb) (closure_openAnnulus_ne_univ p ha) hg
    (2 * (n : ℝ))
  refine ⟨g, h, hg, hgc, fun y hy ↦ ?_, hi, ?_, hh, hΔ, hH⟩
  · have h1 := hgS y ((mem_closedEBall_ofReal_iff hb).2 hy)
    rwa [min_eq_right (by linarith : distFn p y ≤ b + 1), ← sq] at h1
  · calc ∫ y in Ω, ‖rgrad (E := 𝔼 n) g y - rgrad (E := 𝔼 n) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ
        = ∫ y in Ω, ‖rgrad (E := 𝔼 n) g y - rgrad (E := 𝔼 n) (fun z ↦ min (b + 1)
            (distFn p z) * min (b + 1) (distFn p z)) y‖ ^ 2 ∂μ :=
          setIntegral_congr_fun hΩm fun y hy ↦ by simp only [hgeq y hy]
      _ ≤ ∫ y in S, ‖rgrad (E := 𝔼 n) g y - rgrad (E := 𝔼 n) (fun z ↦ min (b + 1)
            (distFn p z) * min (b + 1) (distFn p z)) y‖ ^ 2 ∂μ :=
          setIntegral_mono_set hgi (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall hΩS)
      _ ≤ η := hgI

/-- **(α)** (p. 123): bounds for the solution of the annulus problem. Upper bound: `h` is
subharmonic; lower bound: comparison with the radial barrier `2 b^{n+2} max(d_p, a)^{-n}`
(`ΔF ≥ 2n` weakly when `(n − 1) κ b² ≤ 1`). -/
theorem annulus_poisson_bounds (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) (p : M) {a b η : ℝ} (ha : 0 < a) (hab : a < b)
    (hκb : ((n : ℝ) - 1) * κ * b ^ 2 ≤ 1) {g h : M → ℝ}
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) (hgc : HasCompactSupport g)
    (hgd : ∀ y, distFn p y ≤ b → |g y - distFn p y ^ 2| ≤ η)
    (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h (openAnnulus p a b))
    (hΔ : ∀ y ∈ openAnnulus p a b, rlap (𝔼 n) h y = 2 * n)
    (hH : PDE.IsH10Limit (n := n) μ (openAnnulus p a b) (h - g)) :
    ∀ y ∈ openAnnulus p a b, h y ≤ b ^ 2 + η ∧ -(2 * b ^ (n + 2) / a ^ n + η) ≤ h y := by
  have hb : 0 ≤ b := ha.le.trans hab.le
  set Ω := openAnnulus p a b with hΩ
  have hΩo : IsOpen Ω := isOpen_openAnnulus p a b
  have hΩc : IsCompact (closure Ω) := isCompact_closure_openAnnulus n p a hb
  have hΩM : closure Ω ≠ univ := closure_openAnnulus_ne_univ p ha
  have hcl : ∀ y ∈ closure Ω, a ≤ distFn p y ∧ distFn p y ≤ b := fun y hy ↦
    closure_openAnnulus_subset p a b hy
  have hfr : ∀ y ∈ frontier Ω, a ≤ distFn p y ∧ distFn p y ≤ b := fun y hy ↦
    hcl y (frontier_subset_closure hy)
  have hgb : ∀ y, a ≤ distFn p y → distFn p y ≤ b →
      distFn p y ^ 2 - η ≤ g y ∧ g y ≤ b ^ 2 + η := fun y h1 h2 ↦ by
    have h3 := abs_le.1 (hgd y h2)
    have h4 : distFn p y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (distFn_nonneg p y) h2 2
    constructor <;> linarith [h3.1, h3.2]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- upper bound
  have hup := le_of_rlap_nonneg_of_isH10Limit hμ hΩo hΩc hΩM hh
    (fun y hy ↦ by rw [hΔ y hy]; positivity) hg hH (c := b ^ 2 + η)
    fun y hy ↦ (hgb y (hfr y hy).1 (hfr y hy).2).2
  -- lower bound via the radial barrier
  set A : ℝ := 2 * b ^ (n + 2) with hA
  set c : ℝ := A / a ^ n + η with hc
  set F : M → ℝ := fun y ↦ radialBarrier n A (-c) (max a (distFn p y)) with hF
  have hA0 : 0 ≤ A := by positivity
  have hFsub : IsDistSubsolOn (n := n) μ Ω F (2 * n) :=
    isDistSubsolOn_radialBarrier hn hμ hκ hRic ha hab.le hκb (by rw [hA]; nlinarith)
      (by positivity) hΩo fun y hy ↦ ⟨hy.1.le, hy.2.le⟩
  obtain ⟨LF, hFL⟩ := lipschitzWith_radialBarrier hn ha A (-c) p
  have hneg : IsDistSubsolOn (n := n) μ Ω (fun y ↦ -h y) (-(2 * n)) :=
    isDistSubsolOn_neg_of_rlap_le hμ hΩo hh fun y hy ↦ (hΔ y hy).le
  have hsum := hneg.add_of_contMDiffOn_of_lipschitzWith hμ hΩo hh.neg hFsub hFL
  rw [neg_add_cancel] at hsum
  have hsub' : IsDistSubsolOn (n := n) μ Ω (fun y ↦ (g y - h y) + (F y - g y)) 0 := by
    have e : (fun y ↦ (g y - h y) + (F y - g y)) = fun y ↦ -h y + F y :=
      funext fun y ↦ by ring
    rw [e]; exact hsum
  have hΦ0 : PDE.IsH10Limit (n := n) μ Ω (fun y ↦ g y - h y) := by
    have e : (fun y ↦ -(h - g) y) = fun y ↦ g y - h y := funext fun y ↦ by
      simp only [Pi.sub_apply]; ring
    rw [← e]; exact hH.neg
  obtain ⟨Lg, hgL⟩ := exists_lipschitzWith_of_contMDiff hg hgc
  have hFa : ∀ y, F y ≤ A / a ^ n - c ∧ -c ≤ F y := fun y ↦ by
    simp only [hF, radialBarrier]
    have hm : a ≤ max a (distFn p y) := le_max_left _ _
    have h1 : A / max a (distFn p y) ^ n ≤ A / a ^ n :=
      div_le_div_of_nonneg_left hA0 (pow_pos ha n) (pow_le_pow_left₀ ha.le hm n)
    have h2 : 0 ≤ A / max a (distFn p y) ^ n :=
      div_nonneg hA0 (pow_nonneg (ha.le.trans hm) n)
    constructor <;> linarith
  have key := le_zero_of_isDistSubsolOn hμ hΩo hΩc hΩM (Φ := fun y ↦ g y - h y)
    (K := fun y ↦ F y - g y) (hg.contMDiffOn.sub hh) hΦ0 (hFL.sub hgL)
    (fun y hy ↦ by
      have h1 := (hFa y).1
      have h2 := (hgb y (hfr y hy).1 (hfr y hy).2).1
      have h3 : 0 ≤ distFn p y ^ 2 := sq_nonneg _
      simp only [hc] at h1
      linarith) hsub'
  intro y hy
  refine ⟨hup y hy, ?_⟩
  have h1 := key y hy
  have h2 := (hFa y).2
  simp only [hc] at h2
  linarith

end RicciGeometry
