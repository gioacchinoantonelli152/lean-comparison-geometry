module

public import RicciGeometry.GromovHausdorff.Line
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Lines in an `l^2`-product with a line-free factor

If `N` contains no line, every
line of `N ×_{l^2} E` (`E` an inner product space) is `t ↦ (y, a + t v)` with `‖v‖ = 1`.

Proof: for a line `c = (g, f)`, `d(g s, g t)^2 + ‖f s - f t‖^2 = (s - t)^2`; the triangle inequality in
each factor and Cauchy-Schwarz force the ratios `d(g s, g t) / |s - t|` to be independent of the pair
(`cg_ratio_triple`); a positive ratio would give a line in `N`, so `g` is constant, `f` is an
isometric embedding of `ℝ` and hence affine (`Isometry.affineIsometryOfStrictConvexSpace`).
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

/-- The four-real core of the line classification: if `(A,B)`, `(A',B')`, `(A'',B'')` are nonnegative
with `A²+B² = x²`, `A'²+B'² = y²`, `A''²+B''² = (x+y)²` and `A'' ≤ A + A'`, `B'' ≤ B + B'`, then
`(A', B') = (y/x)(A, B)` and `A'' = A + A'`. -/
theorem lineTriple_core {A B A' B' A'' B'' x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B') (hA'' : 0 ≤ A'') (hB'' : 0 ≤ B'')
    (h1 : A ^ 2 + B ^ 2 = x ^ 2) (h2 : A' ^ 2 + B' ^ 2 = y ^ 2)
    (h3 : A'' ^ 2 + B'' ^ 2 = (x + y) ^ 2) (hA3 : A'' ≤ A + A') (hB3 : B'' ≤ B + B') :
    A * y = A' * x ∧ B * y = B' * x ∧ A'' = A + A' := by
  have sA : A'' ^ 2 ≤ (A + A') ^ 2 := by nlinarith
  have sB : B'' ^ 2 ≤ (B + B') ^ 2 := by nlinarith
  have hcs : x * y ≤ A * A' + B * B' := by nlinarith
  have hsum : (A * y - A' * x) ^ 2 + (B * y - B' * x) ^ 2 ≤ 0 := by
    have : (A * y - A' * x) ^ 2 + (B * y - B' * x) ^ 2
        = (A ^ 2 + B ^ 2) * y ^ 2 + (A' ^ 2 + B' ^ 2) * x ^ 2
          - 2 * x * y * (A * A' + B * B') := by ring
    rw [this, h1, h2]
    nlinarith [mul_pos hx hy]
  have e1 : A * y - A' * x = 0 := by nlinarith [sq_nonneg (A * y - A' * x), sq_nonneg (B * y - B' * x)]
  have e2 : B * y - B' * x = 0 := by nlinarith [sq_nonneg (A * y - A' * x), sq_nonneg (B * y - B' * x)]
  have eqA : A * y = A' * x := by linarith
  have eqB : B * y = B' * x := by linarith
  refine ⟨eqA, eqB, ?_⟩
  have hxy : A * A' + B * B' = x * y := by
    have : x * (A * A' + B * B') = x * (x * y) := by
      calc x * (A * A' + B * B') = A * (A' * x) + B * (B' * x) := by ring
        _ = A * (A * y) + B * (B * y) := by rw [← eqA, ← eqB]
        _ = (A ^ 2 + B ^ 2) * y := by ring
        _ = x * (x * y) := by rw [h1]; ring
    exact mul_left_cancel₀ hx.ne' this
  by_contra hne
  have hlt : A'' < A + A' := lt_of_le_of_ne hA3 hne
  have : A'' ^ 2 < (A + A') ^ 2 := by nlinarith
  nlinarith

/-- Ratio version: for reals `r < s < t` the quotients `d(g r, g s)/(s-r)`, `d(g s, g t)/(t-s)`,
`d(g r, g t)/(t-r)` of a line `(g, f)` agree. -/
theorem lineTriple_ratio {A A' A'' x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (e : A * y = A' * x) (h : A'' = A + A') : A / x = A' / y ∧ A'' / (x + y) = A / x := by
  have hxy : 0 < x + y := add_pos hx hy
  refine ⟨?_, ?_⟩
  · rw [div_eq_div_iff hx.ne' hy.ne']; linarith
  · rw [div_eq_div_iff hxy.ne' hx.ne', h]; nlinarith

/-- A symmetric function on pairs of reals satisfying the triple property is constant on pairs of
distinct reals. -/
theorem const_of_ratio_triple (ρ : ℝ → ℝ → ℝ) (hsymm : ∀ s t, ρ s t = ρ t s)
    (tri : ∀ r s t, r < s → s < t → ρ r s = ρ r t ∧ ρ s t = ρ r t) :
    ∀ s t, s ≠ t → ρ s t = ρ 0 1 := by
  have h3 : ∀ u v w : ℝ, u ≠ v → u ≠ w → v ≠ w → ρ u v = ρ u w := by
    intro u v w huv huw hvw
    rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne huw with h2 | h2 <;>
      rcases lt_or_gt_of_ne hvw with h3 | h3
    · exact (tri u v w h1 h3).1
    · exact ((tri u w v h2 h3).1).symm
    · exact absurd (h1.trans (h3.trans h2)) (lt_irrefl _)
    · have := tri w u v h2 h1
      rw [hsymm u w]; exact this.2.trans this.1.symm
    · have := tri v u w h1 h2
      rw [hsymm u v]; exact this.1.trans this.2.symm
    · exact absurd (h1.trans (h2.trans h3)) (lt_irrefl _)
    · have := tri v w u h3 h2
      rw [hsymm u v, hsymm u w]; exact this.2.symm
    · have := tri w v u h3 h1
      rw [hsymm u v, hsymm u w]; exact this.2
  have h1 : ∀ t : ℝ, t ≠ 0 → ρ 0 t = ρ 0 1 := by
    intro t ht
    by_cases h : t = 1
    · rw [h]
    · exact h3 0 t 1 ht.symm zero_ne_one h
  intro s t hst
  by_cases hs : s = 0
  · subst hs; exact h1 t hst.symm
  by_cases ht : t = 0
  · subst ht; rw [hsymm]; exact h1 s hs
  rw [h3 s t 0 hst hs ht, hsymm s 0]
  exact h1 s hs

/-- The `l²` distance formula in a product of pseudo-metric spaces (squared form). -/
theorem prod_dist_sq_of_L2 {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : WithLp 2 (α × β)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

section
variable {N : Type*} [MetricSpace N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- The `l²` distance formula along a line of `N ×_{l²} E`. -/
theorem IsLine.prod_sq {c : ℝ → WithLp 2 (N × E)} (hc : IsLine c) (s t : ℝ) :
    dist (c s).fst (c t).fst ^ 2 + dist (c s).snd (c t).snd ^ 2 = (s - t) ^ 2 := by
  have := prod_dist_sq_of_L2 (c s) (c t)
  rw [hc s t, sq_abs] at this
  exact this.symm

omit [InnerProductSpace ℝ E] in
/-- Triple property of the `N`-component of a line of `N ×_{l²} E`. -/
theorem IsLine.prod_fst_ratio {c : ℝ → WithLp 2 (N × E)} (hc : IsLine c) {r s t : ℝ}
    (hrs : r < s) (hst : s < t) :
    dist (c r).fst (c s).fst / (s - r) = dist (c r).fst (c t).fst / (t - r) ∧
    dist (c s).fst (c t).fst / (t - s) = dist (c r).fst (c t).fst / (t - r) := by
  have hx : 0 < s - r := sub_pos.2 hrs
  have hy : 0 < t - s := sub_pos.2 hst
  have key := lineTriple_core hx hy (dist_nonneg) (dist_nonneg) (dist_nonneg) (dist_nonneg)
    (A'' := dist (c r).fst (c t).fst) (B'' := dist (c r).snd (c t).snd) (dist_nonneg) (dist_nonneg)
    (by rw [show (s - r) ^ 2 = (r - s) ^ 2 by ring]; exact hc.prod_sq r s)
    (by rw [show (t - s) ^ 2 = (s - t) ^ 2 by ring]; exact hc.prod_sq s t)
    (by
      have := hc.prod_sq r t
      have e : (s - r + (t - s)) = t - r := by ring
      rw [e]; nlinarith [this])
    (dist_triangle _ (c s).fst _) (dist_triangle _ (c s).snd _)
  obtain ⟨e1, -, e3⟩ := key
  have hr := lineTriple_ratio hx hy e1 e3
  have e : (s - r + (t - s)) = t - r := by ring
  rw [e] at hr
  refine ⟨?_, ?_⟩
  · exact hr.2.symm
  · rw [← hr.1]; exact hr.2.symm

omit [InnerProductSpace ℝ E] in
/-- The `N`-component of a line of `N ×_{l²} E` has a constant ratio `d(g s, g t)/|s - t|`. -/
theorem IsLine.prod_fst_dist_eq {c : ℝ → WithLp 2 (N × E)} (hc : IsLine c) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∀ s t, dist (c s).fst (c t).fst = μ * |s - t| := by
  have habs : ∀ a b : ℝ, a < b → |a - b| = b - a := fun a b h => by
    rw [abs_of_neg (sub_neg.2 h), neg_sub]
  set ρ : ℝ → ℝ → ℝ := fun s t => dist (c s).fst (c t).fst / |s - t| with hρ
  have hsymm : ∀ s t, ρ s t = ρ t s := fun s t => by
    simp only [hρ]; rw [dist_comm, abs_sub_comm]
  have tri : ∀ r s t, r < s → s < t → ρ r s = ρ r t ∧ ρ s t = ρ r t := by
    intro r s t hrs hst
    have := hc.prod_fst_ratio hrs hst
    simp only [hρ, habs r s hrs, habs s t hst, habs r t (hrs.trans hst)]
    exact this
  have hconst := const_of_ratio_triple ρ hsymm tri
  refine ⟨ρ 0 1, div_nonneg dist_nonneg (abs_nonneg _), fun s t => ?_⟩
  by_cases h : s = t
  · subst h; simp
  · have := hconst s t h
    exact (div_eq_iff (abs_pos.2 (sub_ne_zero.2 h)).ne').1 this

/-- **Lines of `N ×_{l²} E` with `N` line-free**: every line is
`t ↦ (y, a + t v)` with `‖v‖ = 1`. -/
theorem isLine_prod_eq_aux (hN : ∀ γ : ℝ → N, ¬ IsLine γ) {c : ℝ → WithLp 2 (N × E)}
    (hc : IsLine c) :
    ∃ (y : N) (a v : E), ‖v‖ = 1 ∧ ∀ t, c t = WithLp.toLp 2 (y, a + t • v) := by
  obtain ⟨μ, hμ0, hμ⟩ := hc.prod_fst_dist_eq
  have hμz : μ = 0 := by
    by_contra hne
    have hpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hne)
    refine hN (fun t => (c (t / μ)).fst) fun s t => ?_
    rw [hμ, ← sub_div, abs_div, abs_of_pos hpos]
    field_simp
  have hg : ∀ t, (c t).fst = (c 0).fst := fun t =>
    eq_of_dist_eq_zero (by rw [hμ, hμz, zero_mul])
  have hf : IsLine (fun t => (c t).snd) := fun s t => by
    have h := hc.prod_sq s t
    have h0 : dist (c s).fst (c t).fst = 0 := by rw [hμ, hμz, zero_mul]
    rw [h0] at h
    refine (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [sq_abs]; linarith
  set φ := hf.isometry.affineIsometryOfStrictConvexSpace with hφ
  have hv : ‖(c 1).snd - (c 0).snd‖ = 1 := by
    rw [← dist_eq_norm, hf 1 0]; norm_num
  refine ⟨(c 0).fst, (c 0).snd, (c 1).snd - (c 0).snd, hv, fun t => ?_⟩
  have hft : (c t).snd = (c 0).snd + t • ((c 1).snd - (c 0).snd) := by
    have key := φ.toAffineMap.apply_lineMap (0 : ℝ) 1 t
    have e : AffineMap.lineMap (0 : ℝ) (1 : ℝ) t = t := by simp [AffineMap.lineMap_apply]
    rw [e] at key
    have key' : (c t).snd = AffineMap.lineMap (c 0).snd (c 1).snd t := key
    rw [key', AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  exact WithLp.ofLp_injective 2 (Prod.ext (hg t) hft)

end

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Lines in a product with a line-free factor** (the notes' second
exercise): if `N` contains no line, every line of `N ×_{l²} 𝔼 d` is `t ↦ (y, a + t v)` with
`‖v‖ = 1`. -/
theorem isLine_prod_eq {N : Type*} [MetricSpace N] (hN : ∀ γ : ℝ → N, ¬ IsLine γ) {d : ℕ}
    {c : ℝ → WithLp 2 (N × 𝔼 d)} (hc : IsLine c) :
    ∃ (y : N) (a v : 𝔼 d), ‖v‖ = 1 ∧ ∀ t, c t = WithLp.toLp 2 (y, a + t • v) :=
  isLine_prod_eq_aux hN hc

end RicciGeometry
