module

public import RicciGeometry.Splitting.CGProductAux

/-!
# Lemma 5.2 (Cheeger-Gromoll): the metric product `M = R x_{l^2} N`

Let `u` be smooth with
`Delta u = 0`, `|grad u|^2 = 1`, `Ric >= 0` on a complete connected Riemannian manifold, and let
`Phi` be the flow of `grad u` (`cgFlow`), `N = u^{-1}(0)`, `pi p = Phi_{-u p} p`.  Then:

* `cgProj_local`: for `d(p, q) < 1/4`, `d(pi p, pi q)^2 + (u p - u q)^2 = d(p, q)^2`;
* `cgFlow_edist_sq`: `d(x, Phi_r y)^2 = d(x, y)^2 + r^2` for `x, y` in `N` (`>=` by projecting an
  almost shortest chain and Minkowski, `<=` by a chain `Phi_{c_i}(pi p_i)` with time steps
  proportional to the projected steps);
* `cgProduct_formula`: `d(p, q)^2 = (u p - u q)^2 + d(pi p, pi q)^2`;
* `cg_exists_isometryEquiv`: `e p = (u p, pi p)` is an isometry `M ≃ᵢ R ×_{l^2} N` whose inverse is
  the flow map `psi (t, x) = Phi_t x`.

The metric corollary is stated for the concrete flow (hypotheses of `lemma_5_2`), since the
abstract `IsGradientSplitting` records only the differential-geometric content (D), (E), not the
distance formula.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

variable (n) in
/-- The projection `pi p = Phi_{-u p} p` onto the level set `u = 0`. -/
def cgProj (u : M → ℝ) (p : M) : M := cgFlow n u (-u p) p

variable {u : M → ℝ} (hRic : RicciGE n M 0) (hu : CMDiff ∞ u)
  (hΔ : ∀ x, rlap (𝔼 n) u x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1)

section Basic

omit [ConnectedSpace M] in
include hRic hu hΔ hg in
theorem cgProj_level (p : M) : u (cgProj n u p) = 0 :=
  cgFlow_neg_mem hRic hu hΔ hg p

omit [ConnectedSpace M] in
include hRic hu hΔ hg in
theorem cgProj_flow (t : ℝ) {x : M} (hx : u x = 0) : cgProj n u (cgFlow n u t x) = x := by
  unfold cgProj
  rw [u_cgFlow hRic hu hΔ hg, hx, ← cgFlow_add hRic hu hΔ hg]
  simp

omit [ConnectedSpace M] in
include hRic hu hΔ hg in
theorem cgProj_of_level {x : M} (hx : u x = 0) : cgProj n u x = x := by
  have := cgProj_flow hRic hu hΔ hg 0 hx
  simpa using this

omit [ConnectedSpace M] in
include hRic hu hΔ hg in
theorem cgFlow_cgProj (p : M) : cgFlow n u (u p) (cgProj n u p) = p :=
  cgFlow_cgFlow_neg hRic hu hΔ hg p

include hRic hu hΔ hg in
/-- `d(Phi_a x, Phi_b y) = d(x, Phi_{b-a} y)`. -/
theorem cgFlow_edist_comm (a b : ℝ) (x y : M) :
    edist (cgFlow n u a x) (cgFlow n u b y) = edist x (cgFlow n u (b - a) y) := by
  have := cgFlow_edist hRic hu hΔ hg (-a) (cgFlow n u a x) (cgFlow n u b y)
  rw [← cgFlow_add hRic hu hΔ hg, ← cgFlow_add hRic hu hΔ hg, neg_add_cancel, cgFlow_zero,
    neg_add_eq_sub] at this
  exact this.symm

include hRic hu hΔ hg in
/-- Local Pythagoras for points of one level. -/
theorem cgFlow_level_sq {x y : M} (hxy : u x = u y) (h1 : (edist x y).toReal < 1) {s : ℝ}
    (hs : |s| < 1) :
    (edist x (cgFlow n u s y)).toReal ^ 2 = (edist x y).toReal ^ 2 + s ^ 2 := by
  have hz := cgFlow_edist_self hRic hu hΔ hg s y
  have := cgPythagoras_local hRic hu hΔ hg (x := x) (z := y) (w := cgFlow n u s y) hxy h1
    (by rw [hz]; exact hs) (by rw [hz, u_cgFlow hRic hu hΔ hg]; simp)
  rw [hz] at this
  rw [← this, sq_abs]

include hRic hu hΔ hg in
/-- The projection `pi` is a local `l^2`-submersion: `d(pi p, pi q)^2 + (u p - u q)^2 = d(p, q)^2`
for `d(p, q) < 1/4`. -/
theorem cgProj_local {p q : M} (h : (edist p q).toReal < 1 / 4) :
    (edist (cgProj n u p) (cgProj n u q)).toReal ^ 2 + (u p - u q) ^ 2 =
      (edist p q).toReal ^ 2 := by
  set a := u p with ha
  set b := u q with hb
  set x := cgProj n u p with hx
  set y := cgProj n u q with hy
  have hpx : cgFlow n u a x = p := cgFlow_cgProj hRic hu hΔ hg p
  have hqy : cgFlow n u b y = q := cgFlow_cgProj hRic hu hΔ hg q
  have hlx : u x = 0 := cgProj_level hRic hu hΔ hg p
  have hly : u y = 0 := cgProj_level hRic hu hΔ hg q
  have hab : |a - b| ≤ (edist p q).toReal := cgAbs_sub_le hu hg p q
  have hdist : edist p q = edist x (cgFlow n u (b - a) y) := by
    rw [← cgFlow_edist_comm hRic hu hΔ hg, hpx, hqy]
  -- `d(x, y) = d(p, Phi_{a-b} q) < 1`
  have hxy : (edist x y).toReal < 1 / 2 := by
    have h1 : edist x y = edist p (cgFlow n u (a - b) q) := by
      have e1 := cgFlow_edist hRic hu hΔ hg a x y
      rw [hpx] at e1
      have e2 : cgFlow n u a y = cgFlow n u (a - b) q := by
        rw [← hqy, ← cgFlow_add hRic hu hΔ hg, sub_add_cancel]
      rw [e2] at e1
      exact e1.symm
    have h2 := toReal_edist_triangle p q (cgFlow n u (a - b) q)
    have h3 := cgFlow_edist_self hRic hu hΔ hg (a - b) q
    rw [h1]
    linarith
  have hsq := cgFlow_level_sq hRic hu hΔ hg (x := x) (y := y) (by rw [hlx, hly])
    (by linarith) (s := b - a) (by rw [abs_sub_comm]; linarith)
  rw [hdist, hsq]
  ring

end Basic

section Formula

include hRic hu hΔ hg in
/-- Lower bound: `d(x, y)^2 + r^2 <= d(x, Phi_r y)^2` for `x, y` in `N`. -/
theorem cgFlow_edist_sq_ge {x y : M} (hx : u x = 0) (hy : u y = 0) (r : ℝ) :
    (edist x y).toReal ^ 2 + r ^ 2 ≤ (edist x (cgFlow n u r y)).toReal ^ 2 := by
  have hlen := isLengthSpace_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) M
  set w := cgFlow n u r y with hw
  have huw : u w = r := by rw [hw, u_cgFlow hRic hu hΔ hg, hy]; ring
  have hπw : cgProj n u w = y := cgProj_flow hRic hu hΔ hg r hy
  have hπx : cgProj n u x = x := cgProj_of_level hRic hu hΔ hg hx
  have hD := ENNReal.toReal_nonneg (a := edist x w)
  have key : ∀ ε : ℝ, 0 < ε →
      Real.sqrt ((edist x y).toReal ^ 2 + r ^ 2) ≤ (edist x w).toReal + ε := by
    intro ε hε
    obtain ⟨N, p, h0, hN, hs, hsum⟩ :=
      exists_cgChain hlen x w (by norm_num : (0 : ℝ) < 1 / 4) hε
    have hterm : ∀ i ∈ Finset.range N,
        Real.sqrt ((u (p i) - u (p (i + 1))) ^ 2 +
          (edist (cgProj n u (p i)) (cgProj n u (p (i + 1)))).toReal ^ 2) =
        (edist (p i) (p (i + 1))).toReal := by
      intro i hi
      have := cgProj_local hRic hu hΔ hg (hs i (Finset.mem_range.1 hi))
      rw [show (u (p i) - u (p (i + 1))) ^ 2 +
          (edist (cgProj n u (p i)) (cgProj n u (p (i + 1)))).toReal ^ 2 =
          (edist (p i) (p (i + 1))).toReal ^ 2 by linarith]
      exact Real.sqrt_sq ENNReal.toReal_nonneg
    have hA : ∑ i ∈ Finset.range N, (u (p i) - u (p (i + 1))) = -r := by
      rw [Finset.sum_range_sub' (fun i ↦ u (p i)), h0, hN, hx, huw]; ring
    have hE : (edist x y).toReal ≤
        ∑ i ∈ Finset.range N, (edist (cgProj n u (p i)) (cgProj n u (p (i + 1)))).toReal := by
      have := cgChain_triangle (fun i ↦ cgProj n u (p i)) N
      simp only [h0, hN, hπx, hπw] at this
      exact this
    have hmink := cgMinkowski (fun i ↦ u (p i) - u (p (i + 1)))
      (fun i ↦ (edist (cgProj n u (p i)) (cgProj n u (p (i + 1)))).toReal) N
    rw [hA, Finset.sum_congr rfl hterm] at hmink
    refine le_trans ?_ (hmink.trans hsum)
    refine Real.sqrt_le_sqrt ?_
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hE 2
    nlinarith
  have h := le_of_forall_pos_le_add key
  have := (Real.sqrt_le_iff.1 h).2
  linarith

include hRic hu hΔ hg in
/-- Upper bound: `d(x, Phi_r y)^2 <= d(x, y)^2 + r^2` for `x, y` in `N`. -/
theorem cgFlow_edist_sq_le {x y : M} (hx : u x = 0) (hy : u y = 0) (r : ℝ) :
    (edist x (cgFlow n u r y)).toReal ^ 2 ≤ (edist x y).toReal ^ 2 + r ^ 2 := by
  have hlen := isLengthSpace_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) M
  have hπy : cgProj n u y = y := cgProj_of_level hRic hu hΔ hg hy
  have hπx : cgProj n u x = x := cgProj_of_level hRic hu hΔ hg hx
  have hD := ENNReal.toReal_nonneg (a := edist x (cgFlow n u r y))
  have hℓ := ENNReal.toReal_nonneg (a := edist x y)
  rcases hℓ.eq_or_lt with h0 | hpos
  · have hxy : x = y := by
      have := (ENNReal.toReal_eq_zero_iff _).1 h0.symm
      rcases this with h | h
      · exact edist_eq_zero.1 h
      · exact absurd h (edist_ne_top_of_connectedSpace x y)
    subst hxy
    rw [cgFlow_edist_self hRic hu hΔ hg, ← h0]
    simp
  set ℓ := (edist x y).toReal with hℓdef
  have key : ∀ ε : ℝ, 0 < ε → (edist x (cgFlow n u r y)).toReal ^ 2 ≤ (ℓ + ε) ^ 2 + r ^ 2 := by
    intro ε hε
    obtain ⟨N, p, h0, hN, hs, hsum⟩ := exists_cgChain hlen x y
      (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (div_pos hpos (by positivity : 0 < |r| + 1))) hε
    have hs1 : ∀ i < N, (edist (p i) (p (i + 1))).toReal < 1 / 4 := fun i hi ↦
      (hs i hi).trans_le (min_le_left _ _)
    have hs2 : ∀ i < N, (edist (p i) (p (i + 1))).toReal < ℓ / (|r| + 1) := fun i hi ↦
      (hs i hi).trans_le (min_le_right _ _)
    set e : ℕ → ℝ := fun i ↦ (edist (cgProj n u (p i)) (cgProj n u (p (i + 1)))).toReal with he
    have he0 : ∀ i, 0 ≤ e i := fun i ↦ ENNReal.toReal_nonneg
    have hed : ∀ i < N, e i ≤ (edist (p i) (p (i + 1))).toReal := by
      intro i hi
      have := cgProj_local hRic hu hΔ hg (hs1 i hi)
      refine (sq_le_sq₀ (he0 i) ENNReal.toReal_nonneg).1 ?_
      have h2 : e i ^ 2 + (u (p i) - u (p (i + 1))) ^ 2 =
        (edist (p i) (p (i + 1))).toReal ^ 2 := this
      nlinarith [sq_nonneg (u (p i) - u (p (i + 1)))]
    set S := ∑ i ∈ Finset.range N, e i with hS
    have hSℓ : ℓ ≤ S := by
      have := cgChain_triangle (fun i ↦ cgProj n u (p i)) N
      simp only [h0, hN, hπx, hπy] at this
      exact this
    have hSpos : 0 < S := lt_of_lt_of_le hpos hSℓ
    have hSd : S ≤ ℓ + ε :=
      (Finset.sum_le_sum fun i hi ↦ hed i (Finset.mem_range.1 hi)).trans hsum
    set c : ℕ → ℝ := fun i ↦ r * (∑ j ∈ Finset.range i, e j) / S with hc
    have hc0 : c 0 = 0 := by simp [hc]
    have hcN : c N = r := by simp only [hc, ← hS]; field_simp
    have hcstep : ∀ i, c (i + 1) - c i = r * e i / S := by
      intro i; simp only [hc, Finset.sum_range_succ]; ring
    set K := Real.sqrt (1 + (r / S) ^ 2) with hK
    have hK0 : 0 ≤ K := Real.sqrt_nonneg _
    have hK2 : K ^ 2 = 1 + (r / S) ^ 2 := Real.sq_sqrt (by positivity)
    have hq : ∀ i < N, (edist (cgFlow n u (c i) (cgProj n u (p i)))
        (cgFlow n u (c (i + 1)) (cgProj n u (p (i + 1))))).toReal = e i * K := by
      intro i hi
      have hlv : u (cgProj n u (p i)) = u (cgProj n u (p (i + 1))) := by
        rw [cgProj_level hRic hu hΔ hg, cgProj_level hRic hu hΔ hg]
      have he1 : e i < 1 := (hed i hi).trans_lt ((hs1 i hi).trans (by norm_num))
      have hlt : e i * (|r| + 1) < ℓ := by
        have := (hed i hi).trans_lt (hs2 i hi)
        rwa [lt_div_iff₀ (by positivity)] at this
      have hrs : |r * e i / S| < 1 := by
        rw [abs_div, abs_mul, abs_of_nonneg (he0 i), abs_of_pos hSpos,
          div_lt_one hSpos]
        nlinarith [he0 i]
      have hsq := cgFlow_level_sq hRic hu hΔ hg hlv he1 hrs
      rw [cgFlow_edist_comm hRic hu hΔ hg, hcstep]
      refine (sq_eq_sq₀ ENNReal.toReal_nonneg (mul_nonneg (he0 i) hK0)).1 ?_
      rw [hsq, mul_pow, hK2]
      show e i ^ 2 + (r * e i / S) ^ 2 = e i ^ 2 * (1 + (r / S) ^ 2)
      field_simp
    have hD := (cgChain_triangle (fun i ↦ cgFlow n u (c i) (cgProj n u (p i))) N)
    simp only [hc0, hcN, h0, hN, hπx, hπy, cgFlow_zero] at hD
    rw [Finset.sum_congr rfl fun i hi ↦ hq i (Finset.mem_range.1 hi), ← Finset.sum_mul, ← hS] at hD
    have hSK : (S * K) ^ 2 = S ^ 2 + r ^ 2 := by
      rw [mul_pow, hK2]; field_simp
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hD 2
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := key (min 1 (ε / (2 * ℓ + 1))) (lt_min one_pos (div_pos hε (by positivity)))
  have h1 : min 1 (ε / (2 * ℓ + 1)) ≤ 1 := min_le_left _ _
  have h2 : min 1 (ε / (2 * ℓ + 1)) * (2 * ℓ + 1) ≤ ε := by
    have := min_le_right 1 (ε / (2 * ℓ + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  have h3 : 0 < min 1 (ε / (2 * ℓ + 1)) := lt_min one_pos (div_pos hε (by positivity))
  nlinarith

include hRic hu hΔ hg in
/-- **Product formula on the level set**: `d(x, Phi_r y)^2 = d(x, y)^2 + r^2` for `u x = u y = 0`. -/
theorem cgFlow_edist_sq {x y : M} (hx : u x = 0) (hy : u y = 0) (r : ℝ) :
    (edist x (cgFlow n u r y)).toReal ^ 2 = (edist x y).toReal ^ 2 + r ^ 2 :=
  le_antisymm (cgFlow_edist_sq_le hRic hu hΔ hg hx hy r)
    (by linarith [cgFlow_edist_sq_ge hRic hu hΔ hg hx hy r])

include hRic hu hΔ hg in
/-- **Pythagoras for the splitting**: `d(p, q)^2 = (u p - u q)^2 + d(pi p, pi q)^2`. -/
theorem cgProduct_formula (p q : M) :
    (edist p q).toReal ^ 2 =
      (u p - u q) ^ 2 + (edist (cgProj n u p) (cgProj n u q)).toReal ^ 2 := by
  have h := cgFlow_edist_comm hRic hu hΔ hg (u p) (u q) (cgProj n u p) (cgProj n u q)
  rw [cgFlow_cgProj hRic hu hΔ hg, cgFlow_cgProj hRic hu hΔ hg] at h
  have := cgFlow_edist_sq hRic hu hΔ hg (cgProj_level hRic hu hΔ hg p)
    (cgProj_level hRic hu hΔ hg q) (u q - u p)
  rw [h, this]; ring

end Formula

section Isometry

include hRic hu hΔ hg in
/-- **Metric product** (Lemma 5.2, metric form): `p ↦ (u p, pi p)` is an isometry of `M` onto the
`l^2` product `R x u^{-1}(0)` (the level set carries the restricted distance). -/
theorem cg_exists_isometryEquiv :
    ∃ e : M ≃ᵢ WithLp 2 (ℝ × (u ⁻¹' {0})), (∀ x, (e x).fst = u x) ∧
      ∀ (t : ℝ) (x : u ⁻¹' {0}), e.symm (WithLp.toLp 2 (t, x)) = cgFlow n u t x := by
  let f : M → WithLp 2 (ℝ × (u ⁻¹' {0})) := fun p ↦
    WithLp.toLp 2 (u p, ⟨cgProj n u p, cgProj_level hRic hu hΔ hg p⟩)
  have hiso : Isometry f := by
    intro p q
    have hpq := cgProduct_formula hRic hu hΔ hg p q
    have hE : edist (f p) (f q) =
        (edist (u p) (u q) ^ 2 + edist (cgProj n u p) (cgProj n u q) ^ 2) ^
          (1 / 2 : ℝ) :=
      (WithLp.prod_edist_eq_add (p := 2) (by norm_num) (f p) (f q)).trans (by norm_num; rfl)
    rw [hE]
    have h1 : edist (u p) (u q) = ENNReal.ofReal |u p - u q| := by
      rw [edist_dist, Real.dist_eq]
    have h2 : edist (cgProj n u p) (cgProj n u q) =
        ENNReal.ofReal (edist (cgProj n u p) (cgProj n u q)).toReal :=
      (ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace _ _)).symm
    have h3 : (|u p - u q| ^ 2 + (edist (cgProj n u p) (cgProj n u q)).toReal ^ 2) ^
        (1 / 2 : ℝ) = (edist p q).toReal := by
      rw [sq_abs]
      rw [← hpq, ← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [h1, h2, ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num), h3,
      ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace _ _)]
  refine ⟨⟨⟨f, fun z ↦ cgFlow n u z.fst z.snd.1, ?_, ?_⟩, hiso⟩, fun x ↦ rfl, fun t x ↦ rfl⟩
  · intro p
    exact cgFlow_cgProj hRic hu hΔ hg p
  · rintro ⟨⟨t, x, hx⟩⟩
    have hx' : u x = 0 := hx
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ (Subtype.ext ?_))
    · show u (cgFlow n u t x) = t
      rw [u_cgFlow hRic hu hΔ hg, hx']; ring
    · exact cgProj_flow hRic hu hΔ hg t hx'

end Isometry

end RicciGeometry
