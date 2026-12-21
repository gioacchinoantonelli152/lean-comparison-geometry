module

public import IntermediateCurvature.Analysis.WeakMaxPrinciple3
public import IntermediateCurvature.PDE.Poisson4

/-!
# Good cutoffs I: the annulus Poisson problem and its comparison bounds

Under `Ric ≥ -κ`, `κR² ≤ gcKappa n`, on the annulus `A = {R < d_x < 4R}` let `U` solve
`ΔU = μ₀ := (2n+1)/9` with boundary data `R² χ₀` (`χ₀` the smooth cutoff: `1` on `B̄_R(x)`,
`0` off `B_{2R}(x)`). This file sets up the data (`IsGcPoisson`), the two comparison principles
with Lipschitz barriers (`le_of_isDistSubsolOn_of_poisson`, `le_of_isDistSubsolOn_neg_of_poisson`,
both from the weak maximum principle `le_zero_of_isDistSubsolOn`), and the bounds
* (B1) `U ≤ R²` and (B2) `U ≥ -gcLow n · R²` (radial barrier centred at `x`).
The inner and outer barriers (B3), (B4) are in `Analysis/GoodCutoff1.lean`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### Constants (universe-free, depending on `n` only) -/

/-- The Laplacian of the annulus Poisson solution (with `D = R²`): `μ₀ = (2n+1)/9`. -/
def gcMu (n : ℕ) : ℝ := (2 * n + 1) / 9

/-- The admissible curvature scale: `κ R² ≤ gcKappa n`. -/
def gcKappa (n : ℕ) : ℝ := 1 / (1000 * ((n : ℝ) + 1))

/-- The slope constant of the inner barrier. -/
def gcM (n : ℕ) : ℝ := max (gcMu n * 5 ^ (n + 2) * 2 ^ n / n) 2

/-- The relative width of the collar on which the cutoff is `1` outside `B_R`. -/
def gcEta (n : ℕ) : ℝ := 1 / (2 * n * gcM n)

/-- The two-sided bound `|U| ≤ gcLow n · R²`. -/
def gcLow (n : ℕ) : ℝ := max 1 (gcMu n * 4 ^ (n + 2) / n)

lemma gcMu_pos (n : ℕ) : 0 < gcMu n := by unfold gcMu; positivity

lemma gcKappa_pos (n : ℕ) : 0 < gcKappa n := by unfold gcKappa; positivity

lemma two_le_gcM (n : ℕ) : 2 ≤ gcM n := le_max_right _ _

lemma gcEta_pos {n : ℕ} (hn : 1 ≤ n) : 0 < gcEta n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := two_le_gcM n
  unfold gcEta
  exact div_pos one_pos (mul_pos (mul_pos two_pos (by linarith)) (by linarith))

lemma gcEta_le {n : ℕ} (hn : 1 ≤ n) : gcEta n ≤ 1 / 4 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := two_le_gcM n
  unfold gcEta
  rw [div_le_div_iff₀ (mul_pos (mul_pos two_pos (by linarith)) (by linarith)) (by norm_num)]
  nlinarith

lemma one_le_gcLow (n : ℕ) : 1 ≤ gcLow n := le_max_left _ _

lemma gcMu_le_gcLow {n : ℕ} (hn : 1 ≤ n) : gcMu n ≤ gcLow n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (n : ℝ) ≤ 4 ^ (n + 2) := by
    have b := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) n
    have c : (4 : ℝ) ^ n ≤ 4 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at b
    linarith
  refine le_trans ?_ (le_max_right _ _)
  rw [le_div_iff₀ (by linarith)]
  have := gcMu_pos n
  nlinarith

/-- Curvature smallness at a multiple `c R` of the scale, `c² ≤ 250`. -/
lemma gc_kappa_bound {n : ℕ} {κ R c : ℝ} (hκ : 0 ≤ κ) (hκR : κ * R ^ 2 ≤ gcKappa n)
    (hc : c ^ 2 ≤ 250) : 4 * ((n : ℝ) - 1) * κ * (c * R) ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_sub]; nlinarith [sq_nonneg (c * R)]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : κ * R ^ 2 * (1000 * ((n : ℝ) + 1)) ≤ 1 := by
    unfold gcKappa at hκR; rwa [le_div_iff₀ (by positivity)] at hκR
  have hκR0 : 0 ≤ κ * R ^ 2 := by positivity
  have e : 4 * ((n : ℝ) - 1) * κ * (c * R) ^ 2 = 4 * ((n : ℝ) - 1) * c ^ 2 * (κ * R ^ 2) := by ring
  rw [e]
  have h2 : 4 * ((n : ℝ) - 1) * c ^ 2 ≤ 1000 * ((n : ℝ) + 1) := by nlinarith [sq_nonneg c]
  nlinarith

lemma gc_kappa_bound' {n : ℕ} (hn : 1 ≤ n) {κ R c : ℝ} (hκ : 0 ≤ κ)
    (hκR : κ * R ^ 2 ≤ gcKappa n) (hc : c ^ 2 ≤ 250) : ((n : ℝ) - 1) * κ * (c * R) ^ 2 ≤ 1 := by
  have h := gc_kappa_bound (n := n) hκ hκR hc
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : 0 ≤ ((n : ℝ) - 1) * κ * (c * R) ^ 2 := by positivity
  linarith

/-! ### Distance bookkeeping -/

section Dist

variable {M : Type*} [EMetricSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
lemma distFn_symm (x y : M) : distFn x y = distFn y x := by simp only [distFn, edist_comm]

lemma distFn_triangle (x y z : M) : distFn x z ≤ distFn x y + distFn y z := by
  simp only [distFn]
  rw [← ENNReal.toReal_add (edist_ne_top_of_connectedSpace x y)
    (edist_ne_top_of_connectedSpace y z)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨edist_ne_top_of_connectedSpace x y,
    edist_ne_top_of_connectedSpace y z⟩) (edist_triangle x y z)

lemma mem_eball_ofReal_iff {x y : M} {r : ℝ} :
    y ∈ eball x (ENNReal.ofReal r) ↔ distFn x y < r := by
  rw [mem_eball', ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top_of_connectedSpace x y)]; rfl

lemma mem_closedEBall_ofReal_iff {x y : M} {r : ℝ} (hr : 0 ≤ r) :
    y ∈ closedEBall x (ENNReal.ofReal r) ↔ distFn x y ≤ r := by
  rw [mem_closedEBall', ENNReal.le_ofReal_iff_toReal_le (edist_ne_top_of_connectedSpace x y) hr]
  rfl

/-- The annulus `{R < d_x < 4R}`. -/
def gcAnnulus (x : M) (R : ℝ) : Set M := {y | R < distFn x y ∧ distFn x y < 4 * R}

lemma isOpen_gcAnnulus (x : M) (R : ℝ) : IsOpen (gcAnnulus x R) :=
  (isOpen_lt continuous_const (continuous_distFn x)).inter
    (isOpen_lt (continuous_distFn x) continuous_const)

lemma closure_gcAnnulus_subset (x : M) (R : ℝ) :
    closure (gcAnnulus x R) ⊆ {y | R ≤ distFn x y ∧ distFn x y ≤ 4 * R} :=
  closure_minimal (fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩)
    ((isClosed_le continuous_const (continuous_distFn x)).inter
      (isClosed_le (continuous_distFn x) continuous_const))

lemma frontier_gcAnnulus {x y : M} {R : ℝ} (hy : y ∈ frontier (gcAnnulus x R)) :
    distFn x y ≤ R ∨ 4 * R ≤ distFn x y := by
  rw [(isOpen_gcAnnulus x R).frontier_eq] at hy
  rcases le_or_gt (distFn x y) R with h | h
  · exact Or.inl h
  · right
    by_contra h'
    exact hy.2 ⟨h, not_le.mp h'⟩

lemma closure_gcAnnulus_ne_univ (x : M) {R : ℝ} (hR : 0 < R) : closure (gcAnnulus x R) ≠ univ :=
  fun h ↦ by
    have := (closure_gcAnnulus_subset x R (h ▸ mem_univ x)).1
    rw [distFn_self] at this; linarith

end Dist

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] in
variable (n) in
include n in
lemma isCompact_closure_gcAnnulus (x : M) {R : ℝ} (hR : 0 < R) :
    IsCompact (closure (gcAnnulus x R)) :=
  (isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x (r := ENNReal.ofReal (4 * R))
    ENNReal.ofReal_ne_top).of_isClosed_subset isClosed_closure fun y hy ↦
      (mem_closedEBall_ofReal_iff (by positivity)).2 (closure_gcAnnulus_subset x R hy).2

/-! ### Comparison with Lipschitz barriers -/

/-- **Lower comparison.** `ΔU = c` on `Ω` with `U - h ∈ H¹₀(Ω)`, `W` Lipschitz with `ΔW ≥ c`
weakly, `W ≤ h` on `∂Ω`: then `W ≤ U` on `Ω`. -/
theorem le_of_isDistSubsolOn_of_poisson (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (hΩM : closure Ω ≠ univ) {U h W : M → ℝ}
    {c : ℝ} (hU : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ U Ω) (hΔ : ∀ y ∈ Ω, rlap (𝔼 n) U y = c)
    (hUh : PDE.IsH10Limit (n := n) μ Ω (U - h)) (hhs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h)
    {Lh LW : ℝ≥0} (hh : LipschitzWith Lh h) (hW : LipschitzWith LW W)
    (hsub : IsDistSubsolOn (n := n) μ Ω W c) (hb : ∀ y ∈ frontier Ω, W y ≤ h y) :
    ∀ y ∈ Ω, W y ≤ U y := by
  have hΦ0 : PDE.IsH10Limit (n := n) μ Ω (fun y ↦ h y - U y) := by
    have := hUh.neg
    have e : (fun y ↦ -(U - h) y) = fun y ↦ h y - U y :=
      funext fun y ↦ by simp only [Pi.sub_apply]; ring
    rwa [e] at this
  have h1 := isDistSubsolOn_neg_of_rlap_le hμ hΩ hU (c := c) fun y hy ↦ (hΔ y hy).le
  have h2 := h1.add_of_contMDiffOn_of_lipschitzWith hμ hΩ hU.neg hsub hW
  rw [neg_add_cancel] at h2
  have e : (fun y ↦ (h y - U y) + (W y - h y)) = fun y ↦ -U y + W y :=
    funext fun y ↦ by ring
  have key := le_zero_of_isDistSubsolOn hμ hΩ hΩc hΩM (Φ := fun y ↦ h y - U y)
    (K := fun y ↦ W y - h y) (hhs.contMDiffOn.sub hU) hΦ0 (hW.sub hh)
    (fun y hy ↦ by have := hb y hy; show W y - h y ≤ 0; linarith)
    (by show IsDistSubsolOn (n := n) μ Ω (fun y ↦ (h y - U y) + (W y - h y)) 0
        rw [e]; exact h2)
  intro y hy
  linarith [key y hy]

/-- **Upper comparison.** `ΔU = c` on `Ω` with `U - h ∈ H¹₀(Ω)`, `V` Lipschitz with `ΔV ≤ c`
weakly (i.e. `Δ(-V) ≥ -c`), `h ≤ V` on `∂Ω`: then `U ≤ V` on `Ω`. -/
theorem le_of_isDistSubsolOn_neg_of_poisson (hμ : IsRiemannianVolume n M μ) {Ω : Set M}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (hΩM : closure Ω ≠ univ) {U h V : M → ℝ}
    {c : ℝ} (hU : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ U Ω) (hΔ : ∀ y ∈ Ω, rlap (𝔼 n) U y = c)
    (hUh : PDE.IsH10Limit (n := n) μ Ω (U - h)) (hhs : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h)
    {Lh LV : ℝ≥0} (hh : LipschitzWith Lh h) (hV : LipschitzWith LV V)
    (hsub : IsDistSubsolOn (n := n) μ Ω (fun y ↦ -V y) (-c)) (hb : ∀ y ∈ frontier Ω, h y ≤ V y) :
    ∀ y ∈ Ω, U y ≤ V y := by
  have h1 := isDistSubsolOn_of_rlap_ge hμ hΩ hU (c := c) fun y hy ↦ (hΔ y hy).ge
  have h2 := h1.add_of_contMDiffOn_of_lipschitzWith hμ hΩ hU hsub hV.neg
  rw [add_neg_cancel] at h2
  have e : (fun y ↦ (U - h) y + (h y - V y)) = fun y ↦ U y + -V y :=
    funext fun y ↦ by simp only [Pi.sub_apply]; ring
  have key := le_zero_of_isDistSubsolOn hμ hΩ hΩc hΩM (Φ := U - h)
    (K := fun y ↦ h y - V y) (hU.sub hhs.contMDiffOn) hUh (hh.sub hV)
    (fun y hy ↦ by have := hb y hy; show h y - V y ≤ 0; linarith)
    (by show IsDistSubsolOn (n := n) μ Ω (fun y ↦ (U - h) y + (h y - V y)) 0
        rw [e]; exact h2)
  intro y hy
  have := key y hy
  simp only [Pi.sub_apply] at this
  linarith

/-! ### The annulus data -/

/-- The data of the good-cutoff construction: `U` solves `ΔU = gcMu n` on the annulus with
boundary values `R² χ` in the `H¹₀` sense, `χ` smooth, compactly supported, `[0,1]`-valued, `1` on
`d_x ≤ R` and `0` on `d_x ≥ 2R`. -/
structure IsGcPoisson (μ : Measure M) (x : M) (R : ℝ) (χ U : M → ℝ) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ U (gcAnnulus x R)
  lap : ∀ y ∈ gcAnnulus x R, rlap (𝔼 n) U y = gcMu n
  h10 : PDE.IsH10Limit (n := n) μ (gcAnnulus x R) (U - fun y ↦ R ^ 2 * χ y)
  χsmooth : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ χ
  χsupp : HasCompactSupport χ
  χmem : ∀ y, χ y ∈ Icc (0 : ℝ) 1
  χone : ∀ y, distFn x y ≤ R → χ y = 1
  χzero : ∀ y, 2 * R ≤ distFn x y → χ y = 0

namespace IsGcPoisson

variable {x : M} {R : ℝ} {χ U : M → ℝ}

omit [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M] [BorelSpace M] in
lemma bdry_smooth (hP : IsGcPoisson (n := n) μ x R χ U) :
    ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun y ↦ R ^ 2 * χ y) :=
  contMDiff_const.mul hP.χsmooth

omit [CompleteSpace M] [BorelSpace M] in
lemma bdry_lipschitz (hP : IsGcPoisson (n := n) μ x R χ U) :
    ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ R ^ 2 * χ y) :=
  exists_lipschitzWith_of_contMDiff hP.bdry_smooth hP.χsupp.mul_left

/-- (B1) `U ≤ R²` on the annulus. -/
theorem le_sq (hμ : IsRiemannianVolume n M μ) (hR : 0 < R)
    (hP : IsGcPoisson (n := n) μ x R χ U) : ∀ y ∈ gcAnnulus x R, U y ≤ R ^ 2 :=
  le_of_rlap_nonneg_of_isH10Limit hμ (isOpen_gcAnnulus x R) (isCompact_closure_gcAnnulus n x hR)
    (closure_gcAnnulus_ne_univ x hR) hP.smooth (fun y hy ↦ by rw [hP.lap y hy]; exact
      (gcMu_pos n).le) hP.bdry_smooth hP.h10 fun y _ ↦ by
      show R ^ 2 * χ y ≤ R ^ 2
      have := (hP.χmem y).2
      have : R ^ 2 * χ y ≤ R ^ 2 * 1 := mul_le_mul_of_nonneg_left this (sq_nonneg R)
      linarith

/-- (B2) `U ≥ -gcLow n · R²` on the annulus (radial barrier `A₀ max(d_x, R)^{-n} + C₀`). -/
theorem neg_le (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκR : κ * R ^ 2 ≤ gcKappa n) (hRic : RicciGE n M (-κ)) (hR : 0 < R)
    (hP : IsGcPoisson (n := n) μ x R χ U) : ∀ y ∈ gcAnnulus x R, -(gcLow n * R ^ 2) ≤ U y := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set A₀ := gcMu n * (4 * R) ^ (n + 2) / n with hA₀
  have hA₀0 : 0 ≤ A₀ := by have := gcMu_pos n; positivity
  set C₀ := -(A₀ / R ^ n) with hC₀
  set W : M → ℝ := fun y ↦ radialBarrier n A₀ C₀ (max R (distFn x y)) with hW
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsub : IsDistSubsolOn (n := n) μ (gcAnnulus x R) W (gcMu n) :=
    isDistSubsolOn_radialBarrier (p := x) (A := A₀) (C := C₀) (b := 4 * R) hn hμ hκ hRic hR
      (by linarith) (gc_kappa_bound' hn hκ hκR (by norm_num))
      (le_of_eq (by rw [hA₀]; field_simp)) (gcMu_pos n).le (isOpen_gcAnnulus x R)
      fun y hy ↦ ⟨hy.1.le, hy.2.le⟩
  obtain ⟨LW, hLW⟩ := lipschitzWith_radialBarrier hn hR A₀ C₀ x
  obtain ⟨Lh, hLh⟩ := hP.bdry_lipschitz
  have hWle : ∀ y, W y ≤ 0 := fun y ↦ by
    have h1 : R ^ n ≤ (max R (distFn x y)) ^ n := pow_le_pow_left₀ hR.le (le_max_left _ _) n
    have h2 : A₀ / (max R (distFn x y)) ^ n ≤ A₀ / R ^ n :=
      div_le_div_of_nonneg_left hA₀0 (by positivity) h1
    simp only [hW, radialBarrier, hC₀]
    linarith
  have hcmp := le_of_isDistSubsolOn_of_poisson hμ (isOpen_gcAnnulus x R)
    (isCompact_closure_gcAnnulus n x hR) (closure_gcAnnulus_ne_univ x hR) hP.smooth hP.lap
    hP.h10 hP.bdry_smooth hLh hLW hsub fun y _ ↦
      (hWle y).trans (mul_nonneg (sq_nonneg R) (hP.χmem y).1)
  intro y hy
  refine le_trans ?_ (hcmp y hy)
  have hWge : C₀ ≤ W y := by
    simp only [hW, radialBarrier]
    have : 0 ≤ A₀ / (max R (distFn x y)) ^ n := div_nonneg hA₀0 (by positivity)
    linarith
  refine le_trans ?_ hWge
  have e : A₀ / R ^ n = gcMu n * 4 ^ (n + 2) / n * R ^ 2 := by
    rw [hA₀, mul_pow]; field_simp; ring
  rw [hC₀, e, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R)

end IsGcPoisson

end IntermediateCurvature
