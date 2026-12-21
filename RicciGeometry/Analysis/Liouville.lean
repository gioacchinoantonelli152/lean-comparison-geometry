module

public import RicciGeometry.Analysis.Harnack

/-!
# Liouville theorems (lecture notes, Theorems 11.4 and 11.5, p. 61)

With the correction ruled by the author: `M` connected.
Setting: `M` modelled on `𝔼 n` (any `n`; `n = 0` is the trivial case of a point), complete, connected, `Ric ≥ 0` written `RicciGE n M 0`,
`rlap = div grad`, `u` of class `C^∞` on `M`.

* `exists_eq_const_of_dim_zero`: a connected `0`-manifold is a point;
* `eq_const_of_rgrad_eq_zero`: on a complete connected manifold a differentiable function with
  vanishing gradient is constant;
* **`liouville_eigen`** (Theorem 11.4): `u > 0`, `Δu = −λu`, `λ ≥ 0` ⇒ `u` constant;
* **`liouville_sublinear`** (Theorem 11.5): `u` harmonic with
  `sup_{B̄_R(p)} u⁻ = o(R)` as `R → ∞` (for some `p`) ⇒ `u` constant. The
  supremum is `sSup` of the image of the compact ball `B̄_R(p)` under `u⁻ = max (−u) 0`
  (a bounded set, so `sSup` is the true supremum), and `o(R)` is `sup/R → 0`.

Both are consequences of the Cheng–Yau estimate `RicciGeometry.chengYau_on` (Ricci bound on the
ball, `Δv = c v`, `c ≤ 0`), applied on balls of radius `R → ∞`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- On a complete connected Riemannian manifold, a differentiable function with vanishing
gradient is constant. -/
theorem eq_const_of_rgrad_eq_zero [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] {u : M → ℝ} (hu : ∀ z, MDiffAt u z)
    (h0 : ∀ z, rgrad (E := 𝔼 n) u z = 0) : ∃ c, ∀ x, u x = c := by
  obtain ⟨p⟩ : Nonempty M := inferInstance
  refine ⟨u p, fun x ↦ ?_⟩
  have h := abs_sub_le_of_norm_rgrad_le (n := n) (f := u) (x := p) (y := x) (B := 0)
    (fun z _ ↦ ⟨hu z, by rw [h0 z, norm_zero]⟩)
  rw [zero_mul] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- A connected manifold modelled on `𝔼 0` is a single point (the case `n = 0`). -/
theorem exists_eq_const_of_dim_zero [ConnectedSpace M] (hn : n = 0) (u : M → ℝ) :
    ∃ c, ∀ x, u x = c := by
  subst hn
  have hdisc : DiscreteTopology M := by
    refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
    have hs : (chartAt (𝔼 0) x).source = {x} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_chart_source (𝔼 0) x, fun y hy ↦ ?_⟩
      exact (chartAt (𝔼 0) x).injOn hy (mem_chart_source (𝔼 0) x) (Subsingleton.elim _ _)
    rw [← hs]
    exact (chartAt (𝔼 0) x).open_source
  obtain ⟨p⟩ : Nonempty M := inferInstance
  exact ⟨u p, fun x ↦ by
    rw [isPreconnected_univ.subsingleton (mem_univ x) (mem_univ p)]⟩

/-- `g ≥ 0` with `g² ≤ K / R²` for every `R > 0` vanishes. -/
theorem eq_zero_of_sq_le_div_sq {g K : ℝ} (hg : 0 ≤ g) (hK : 0 ≤ K)
    (h : ∀ R : ℝ, 0 < R → g ^ 2 ≤ K / R ^ 2) : g = 0 := by
  by_contra hne
  have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hne)
  set R := √K / g + 1 with hRdef
  have hR : 0 < R := by positivity
  have h1 := h R hR
  rw [le_div_iff₀ (by positivity)] at h1
  have hRg : R * g = √K + g := by
    rw [hRdef, add_mul, div_mul_cancel₀ _ hgpos.ne', one_mul]
  have hs := Real.sq_sqrt hK
  have hs0 := Real.sqrt_nonneg K
  have : (R * g) ^ 2 ≤ K := by nlinarith
  rw [hRg] at this
  nlinarith

/-- **Theorem 11.4 (Liouville)**, with the correction `M` connected. Let `M`
be complete and connected with `Ric ≥ 0`, `u ∈ C^∞(M)`, `u > 0`, `Δu = −λu` with `λ ≥ 0`. Then
`u` is constant. -/
theorem liouville_eigen [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M]
    (hRic : RicciGE n M 0) {lam : ℝ} (hlam : 0 ≤ lam) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hΔ : ∀ x, rlap (𝔼 n) u x = -lam * u x) : ∃ c, ∀ x, u x = c := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · exact exists_eq_const_of_dim_zero h0 u
  have hRic0 : RicciGE n M (-0) := by rwa [neg_zero]
  refine eq_const_of_rgrad_eq_zero (fun z ↦ (hu z).mdifferentiableAt (by simp)) fun z ↦ ?_
  refine norm_eq_zero.mp (eq_zero_of_sq_le_div_sq (norm_nonneg _)
    (mul_nonneg (cyConst_nonneg n le_rfl) (sq_nonneg (u z))) fun R hR ↦ ?_)
  have key := chengYau_on hn le_rfl hR (ricciGEOn_of_ricciGE hRic0 _) (c := -lam)
    (by linarith) hu.contMDiffOn (fun y _ ↦ hpos y) (fun y _ ↦ hΔ y) (y := z)
    mem_closedEBall_self
  rw [zero_mul] at key
  calc ‖rgrad (E := 𝔼 n) u z‖ ^ 2 ≤ cyConst n 0 / R ^ 2 * u z ^ 2 := key
    _ = cyConst n 0 * u z ^ 2 / R ^ 2 := by ring

/-- **Theorem 11.5 (Liouville, one-sided sublinear growth)**, with the correction `M` connected.
Let `M` be complete and connected with `Ric ≥ 0`, `u ∈ C^∞(M)` harmonic, and
`p ∈ M` with `sup_{B̄_R(p)} u⁻ = o(R)` as `R → ∞`. Then `u` is constant. -/
theorem liouville_sublinear [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M]
    [CompleteSpace M] (hRic : RicciGE n M 0) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u) (hharm : ∀ x, rlap (𝔼 n) u x = 0) {p : M}
    (hgrowth : Tendsto (fun R : ℝ ↦
      sSup ((fun x ↦ max (-u x) 0) '' closedEBall p (ENNReal.ofReal R)) / R) atTop (𝓝 0)) :
    ∃ c, ∀ x, u x = c := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · exact exists_eq_const_of_dim_zero h0 u
  have hRic0 : RicciGE n M (-0) := by rwa [neg_zero]
  have hmd : ∀ z, MDiffAt u z := fun z ↦ (hu z).mdifferentiableAt (by simp)
  refine eq_const_of_rgrad_eq_zero hmd fun x ↦ norm_eq_zero.mp ?_
  set g := ‖rgrad (E := 𝔼 n) u x‖ with hgdef
  by_contra hne
  have hg : 0 < g := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  set s := √(cyConst n 0) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = cyConst n 0 := Real.sq_sqrt (cyConst_nonneg n le_rfl)
  set ε := g / (4 * (s + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hsε : s * ε ≤ g / 4 := by
    rw [hεdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hgrowth).2 ε hε)
  set R := max (max R₀ 1) (max (edist p x).toReal (s * |u x| / g + 1)) with hRdef
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR : 0 < R := by linarith
  have hRR₀ : R₀ ≤ 4 * R := by
    have : R₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hRd : (edist p x).toReal ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRg : s * |u x| / g + 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  -- the growth bound on `B̄_{4R}(p)`
  have hS := hR₀ (4 * R) hRR₀
  set K := closedEBall p (ENNReal.ofReal (4 * R)) with hKdef
  have hK : IsCompact K :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) p ENNReal.ofReal_ne_top
  have hcont : Continuous fun x ↦ max (-u x) 0 := hu.continuous.neg.max continuous_const
  have hbdd : BddAbove ((fun x ↦ max (-u x) 0) '' K) :=
    (hK.image hcont).isBounded.bddAbove
  have hSup : sSup ((fun x ↦ max (-u x) 0) '' K) < ε * (4 * R) := by
    rwa [div_lt_iff₀ (by positivity)] at hS
  have hlow : ∀ z ∈ eball p (ENNReal.ofReal (4 * R)), -u z < ε * (4 * R) := by
    intro z hz
    have h1 : max (-u z) 0 ≤ sSup ((fun x ↦ max (-u x) 0) '' K) :=
      le_csSup hbdd (mem_image_of_mem _ (eball_subset_closedEBall hz))
    linarith [le_max_left (-u z) 0]
  -- Cheng–Yau for `v = u + 5εR` on `B_{4R}(p)`
  set a := 5 * ε * R with hadef
  set v : M → ℝ := fun z ↦ u z + a with hvdef
  have hvpos : ∀ z ∈ eball p (ENNReal.ofReal (4 * R)), 0 < v z := fun z hz ↦ by
    have := hlow z hz
    have := mul_pos hε hR
    simp only [hvdef, hadef]
    nlinarith
  have hvΔ : ∀ z ∈ eball p (ENNReal.ofReal (4 * R)), rlap (𝔼 n) v z = 0 * v z := fun z _ ↦ by
    rw [zero_mul, hvdef, rlap_add_const_of_contMDiffAt a ((hu z).of_le (by simp)), hharm z]
  have hx : x ∈ closedEBall p (ENNReal.ofReal (4 * R / 2)) := by
    rw [mem_closedEBall', ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace p x)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have key := chengYau_on hn le_rfl (by positivity : (0 : ℝ) < 4 * R)
    (ricciGEOn_of_ricciGE hRic0 _) le_rfl (v := v) (hu.add contMDiff_const).contMDiffOn hvpos
    hvΔ hx
  have hgv : rgrad (E := 𝔼 n) v x = rgrad (E := 𝔼 n) u x := rgrad_add_const a (hmd x)
  rw [zero_mul, hgv] at key
  have hvx : 0 < v x := hvpos x (lt_of_le_of_lt hx
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  have hgle : g ≤ s * v x / (4 * R) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    calc g ^ 2 ≤ cyConst n 0 / (4 * R) ^ 2 * v x ^ 2 := key
      _ = (s * v x / (4 * R)) ^ 2 := by rw [← hss]; ring
  rw [le_div_iff₀ (by positivity)] at hgle
  have h1 : s * |u x| + g ≤ R * g := by
    have := mul_le_mul_of_nonneg_right hRg hg.le
    rwa [add_mul, div_mul_cancel₀ _ hg.ne', one_mul] at this
  have h2 : s * u x ≤ s * |u x| := mul_le_mul_of_nonneg_left (le_abs_self _) hs0
  have h3 : s * a ≤ 5 * R * (g / 4) := by
    have : s * a = 5 * R * (s * ε) := by rw [hadef]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hsε (by positivity)
  have e : s * v x = s * u x + s * a := by rw [hvdef]; ring
  have hRg0 := mul_pos hR hg
  nlinarith

end RicciGeometry
