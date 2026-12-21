module

public import RicciGeometry.Splitting.CGPythagorasAux

/-!
# Lemma 5.2 (Cheeger-Gromoll): local Pythagoras and `Phi_t` is a metric isometry

Let `u` be smooth with
`Delta u = 0`, `|grad u|^2 = 1`, `Ric >= 0` on a complete connected Riemannian manifold.  Then:

* `cgFlow_edist_self`: `d(x, Phi_t x) = |t|`;
* `cgPythagoras_signed`: `d(x,z)^2 + d(z,w)^2 = d(x,w)^2` whenever `u x = u z` and
  `d(z, w) = |u w - u z|` (all points in one ball `B_2(p)`);
* `cgPythagoras`: the same for `w = Phi_s z`, `s >= 0`;
* `cgFlow_edist`: `edist (Phi_t x) (Phi_t y) = edist x y`, via the local statement
  `cgFlow_toReal_edist_of_lt` (`d(x, y) < 1/8`) and a chain along an almost shortest path.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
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
  {u : M → ℝ} (hRic : RicciGE n M 0) (hu : CMDiff ∞ u)
  (hΔ : ∀ x, rlap (𝔼 n) u x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1)

section Basic

include hg in
theorem cgNorm_rgrad (y : M) : ‖rgrad (E := 𝔼 n) u y‖ = 1 := by
  have := hg y
  nlinarith [norm_nonneg (rgrad (E := 𝔼 n) u y)]

include hu hg in
/-- `u` is `1`-Lipschitz. -/
theorem cgLipschitz : LipschitzWith 1 u :=
  lipschitzWith_of_norm_rgrad_le (hu.of_le (by simp)) fun y ↦ by
    rw [cgNorm_rgrad hg y]; simp

include hu hg in
theorem cgAbs_sub_le (a b : M) : |u a - u b| ≤ (edist a b).toReal := by
  have h := cgLipschitz hu hg a b
  rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (edist_ne_top_of_connectedSpace a b)).1 h

include hRic hu hΔ hg in
/-- `d(x, Phi_t x) = |t|`: `<=` by the unit speed geodesic, `>=` since `u` is `1`-Lipschitz. -/
theorem cgFlow_edist_self (t : ℝ) (x : M) : (edist x (cgFlow n u t x)).toReal = |t| := by
  refine le_antisymm ?_ ?_
  · have hv := cgNorm_rgrad hg x
    have e : cgFlow n u t x = expMap (E := 𝔼 n) x (t • rgrad (E := 𝔼 n) u x : 𝔼 n) :=
      (expMap_smul (mem_geodesicDomain_univ (E := 𝔼 n) x _ t)).symm
    have e0 : expMap (E := 𝔼 n) x ((0 : ℝ) • rgrad (E := 𝔼 n) u x : 𝔼 n) = x :=
      expMap_zero_smul x _
    rcases le_total 0 t with ht | ht
    · have h := edist_expMap_smul_le_of_dom (E := 𝔼 n) x (rgrad (E := 𝔼 n) u x) ht
        (zero_mem_geodesicDomain x _) (mem_geodesicDomain_univ (E := 𝔼 n) x _ t)
      erw [e0] at h
      rw [e]
      refine ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (h.trans (le_of_eq ?_))
      rw [abs_of_nonneg ht]
      congr 1
      rw [show @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) u x) = 1 from hv]; ring
    · have h := edist_expMap_smul_le_of_dom (E := 𝔼 n) x (rgrad (E := 𝔼 n) u x) ht
        (mem_geodesicDomain_univ (E := 𝔼 n) x _ t) (zero_mem_geodesicDomain x _)
      erw [e0] at h
      rw [edist_comm] at h
      rw [e]
      refine ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (h.trans (le_of_eq ?_))
      rw [abs_of_nonpos ht]
      congr 1
      rw [show @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) u x) = 1 from hv]; ring
  · have := cgAbs_sub_le hu hg (cgFlow n u t x) x
    rwa [u_cgFlow hRic hu hΔ hg, add_sub_cancel_left, edist_comm] at this

end Basic

section Pythagoras

include hRic hu hΔ hg in
/-- **Exact local Pythagoras, upward form**, for all `n`. -/
theorem cgPythagorasUp {p x z w : M} (hx : x ∈ eball p (ENNReal.ofReal 2))
    (hz : z ∈ eball p (ENNReal.ofReal 2)) (hw : w ∈ eball p (ENNReal.ofReal 2))
    (hxz : u x = u z) {s : ℝ} (hs : 0 ≤ s) (hws : u w - u z = s)
    (hzw : (edist z w).toReal = s) :
    (edist x z).toReal ^ 2 + s ^ 2 = (edist x w).toReal ^ 2 := by
  cases n with
  | zero =>
    exfalso
    haveI : Subsingleton (TangentSpace 𝓘(ℝ, 𝔼 0) x) :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    have h0 : rgrad (E := 𝔼 0) u x = 0 := Subsingleton.elim _ _
    have := hg x
    rw [h0, norm_zero] at this
    norm_num at this
  | succ m => exact cgPythagorasUp_succ hRic hu hΔ hg hx hz hw hxz hs hws hzw

include hRic hu hΔ hg in
/-- **Exact local Pythagoras, signed form**: for `x, z, w` in one ball `B_2(p)` with `u x = u z`
and `d(z, w) = |u w - u z|`: `d(x,z)^2 + d(z,w)^2 = d(x,w)^2`. -/
theorem cgPythagoras_signed {p x z w : M} (hx : x ∈ eball p (ENNReal.ofReal 2))
    (hz : z ∈ eball p (ENNReal.ofReal 2)) (hw : w ∈ eball p (ENNReal.ofReal 2))
    (hxz : u x = u z) (hzw : (edist z w).toReal = |u w - u z|) :
    (edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 = (edist x w).toReal ^ 2 := by
  rcases le_total 0 (u w - u z) with h | h
  · rw [hzw, abs_of_nonneg h]
    exact cgPythagorasUp hRic hu hΔ hg hx hz hw hxz h rfl (hzw.trans (abs_of_nonneg h))
  · have h' : (edist z w).toReal = u z - u w := by rw [hzw, abs_of_nonpos h]; ring
    rw [h']
    exact cgPythagorasUp (u := fun y ↦ -u y) hRic (cgNeg_smooth hu) (cgNeg_rlap hu hΔ)
      (cgNeg_norm_rgrad hg) hx hz hw (by simp [hxz]) (by linarith) (by ring) h'

include hRic hu hΔ hg in
/-- **Target (3)**: exact local Pythagoras along the flow, `s >= 0`:
`d(x,z)^2 + s^2 = d(x, Phi_s z)^2` for `x, z, Phi_s z` in `B_2(p)` and `u x = u z`. -/
theorem cgPythagoras {p x z : M} {s : ℝ} (hs : 0 ≤ s) (hx : x ∈ eball p (ENNReal.ofReal 2))
    (hz : z ∈ eball p (ENNReal.ofReal 2)) (hw : cgFlow n u s z ∈ eball p (ENNReal.ofReal 2))
    (hxz : u x = u z) :
    (edist x z).toReal ^ 2 + s ^ 2 = (edist x (cgFlow n u s z)).toReal ^ 2 := by
  have h := cgPythagorasUp hRic hu hΔ hg hx hz hw hxz hs
    (by rw [u_cgFlow hRic hu hΔ hg]; ring) (by rw [cgFlow_edist_self hRic hu hΔ hg, abs_of_nonneg hs])
  exact h

include hRic hu hΔ hg in
/-- The signed Pythagoras in a ball centred at `z`. -/
theorem cgPythagoras_local {x z w : M} (hxz : u x = u z) (h1 : (edist x z).toReal < 1)
    (h2 : (edist z w).toReal < 1) (hzw : (edist z w).toReal = |u w - u z|) :
    (edist x z).toReal ^ 2 + (edist z w).toReal ^ 2 = (edist x w).toReal ^ 2 := by
  have hm : ∀ {a : M} {r : ℝ}, (edist a z).toReal < r → a ∈ eball z (ENNReal.ofReal r) := fun {a r} h ↦ by
    rw [mem_eball, ← ENNReal.ofReal_toReal (edist_ne_top_of_connectedSpace a z)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := edist a z)])).2 h
  refine cgPythagoras_signed hRic hu hΔ hg (p := z) (hm ?_) (hm (by simp)) (hm ?_) hxz hzw
  · linarith
  · rw [edist_comm]; linarith

end Pythagoras

section Isometry

include hRic hu hΔ hg in
/-- Same level: `d(Phi_t x, Phi_t y) = d(x, y)` for `u x = u y`, `d(x,y) < 1/4`, `|t| < 1/4`. -/
theorem cgFlow_level_edist {x y : M} (hxy : u x = u y) (hd : (edist x y).toReal < 1 / 4)
    {t : ℝ} (ht : |t| < 1 / 4) :
    (edist (cgFlow n u t x) (cgFlow n u t y)).toReal = (edist x y).toReal := by
  have hFx := cgFlow_edist_self hRic hu hΔ hg t x
  have hFy := cgFlow_edist_self hRic hu hΔ hg t y
  have hux := u_cgFlow hRic hu hΔ hg t x
  have huy := u_cgFlow hRic hu hΔ hg t y
  -- (a) right angle at `x`
  have ha := cgPythagoras_local hRic hu hΔ hg (x := y) (z := x) (w := cgFlow n u t x) hxy.symm
    (by rw [edist_comm]; linarith) (by rw [hFx]; linarith) (by rw [hFx, hux]; simp)
  -- (b) right angle at `Phi_t y`
  have hbd : (edist (cgFlow n u t x) (cgFlow n u t y)).toReal < 1 := by
    have t1 := toReal_edist_triangle (cgFlow n u t x) x (cgFlow n u t y)
    have t2 := toReal_edist_triangle x y (cgFlow n u t y)
    rw [edist_comm (cgFlow n u t x) x] at t1
    linarith
  have hb := cgPythagoras_local hRic hu hΔ hg (x := cgFlow n u t x) (z := cgFlow n u t y) (w := y)
    (by rw [hux, huy, hxy]) hbd (by rw [edist_comm, hFy]; linarith)
    (by rw [edist_comm, hFy, huy]; simp)
  rw [edist_comm (cgFlow n u t y) y, hFy, edist_comm (cgFlow n u t x) y] at hb
  rw [edist_comm y x, hFx] at ha
  have h1 := ENNReal.toReal_nonneg (a := edist (cgFlow n u t x) (cgFlow n u t y))
  have h2 := ENNReal.toReal_nonneg (a := edist x y)
  exact (sq_eq_sq₀ h1 h2).1 (by linarith)

include hRic hu hΔ hg in
/-- Local isometry: `d(Phi_t x, Phi_t y) = d(x, y)` for `d(x, y) < 1/8` and `|t| < 1/4`. -/
theorem cgFlow_toReal_edist_local {x y : M} (hd : (edist x y).toReal < 1 / 8) {t : ℝ}
    (ht : |t| < 1 / 4) :
    (edist (cgFlow n u t x) (cgFlow n u t y)).toReal = (edist x y).toReal := by
  set h := u y - u x with hh
  set y' := cgFlow n u (-h) y with hy'
  have hy'y : (edist y y').toReal = |h| := by
    rw [hy', cgFlow_edist_self hRic hu hΔ hg]; simp
  have hh_le : |h| ≤ (edist x y).toReal := by
    have := cgAbs_sub_le hu hg y x
    rwa [← hh, edist_comm] at this
  have huy' : u y' = u x := by rw [hy', u_cgFlow hRic hu hΔ hg]; rw [hh]; ring
  have hxy' : (edist x y').toReal < 1 / 4 := by
    have := toReal_edist_triangle x y y'
    linarith
  have hL := cgFlow_level_edist hRic hu hΔ hg huy'.symm hxy' ht
  have hyy' : (edist y' y).toReal = |h| := by rw [edist_comm]; exact hy'y
  have hP1 := cgPythagoras_local hRic hu hΔ hg (x := x) (z := y') (w := y) huy'.symm
    (by linarith) (by rw [hyy']; linarith) (by rw [hyy', huy'])
  have hΦ : cgFlow n u t y = cgFlow n u h (cgFlow n u t y') := by
    rw [hy', ← cgFlow_add hRic hu hΔ hg, ← cgFlow_add hRic hu hΔ hg]
    congr 1; ring
  have hd2 : (edist (cgFlow n u t y') (cgFlow n u t y)).toReal = |h| := by
    rw [hΦ, cgFlow_edist_self hRic hu hΔ hg]
  have hu2 : u (cgFlow n u t y) - u (cgFlow n u t y') = h := by
    rw [u_cgFlow hRic hu hΔ hg, u_cgFlow hRic hu hΔ hg, huy', hh]; ring
  have hP2 := cgPythagoras_local hRic hu hΔ hg (x := cgFlow n u t x) (z := cgFlow n u t y')
    (w := cgFlow n u t y)
    (by rw [u_cgFlow hRic hu hΔ hg, u_cgFlow hRic hu hΔ hg, huy'])
    (by rw [hL]; linarith) (by rw [hd2]; linarith) (by rw [hd2, hu2])
  rw [hyy'] at hP1
  rw [hd2, hL] at hP2
  have h1 := ENNReal.toReal_nonneg (a := edist (cgFlow n u t x) (cgFlow n u t y))
  have h2 := ENNReal.toReal_nonneg (a := edist x y)
  exact (sq_eq_sq₀ h1 h2).1 (by linarith)

include hRic hu hΔ hg in
/-- Local isometry for all times: `d(Phi_t x, Phi_t y) = d(x, y)` when `d(x, y) < 1/8`. -/
theorem cgFlow_toReal_edist_of_lt {x y : M} (hd : (edist x y).toReal < 1 / 8) (t : ℝ) :
    (edist (cgFlow n u t x) (cgFlow n u t y)).toReal = (edist x y).toReal := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * |t|)
  have hN0 : (0 : ℝ) < N := by have := abs_nonneg t; linarith
  set τ := t / N with hτdef
  have hτ : |τ| < 1 / 4 := by
    rw [hτdef, abs_div, abs_of_pos hN0, div_lt_iff₀ hN0]; linarith
  have key : ∀ k : ℕ, (edist (cgFlow n u (k * τ) x) (cgFlow n u (k * τ) y)).toReal =
      (edist x y).toReal := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * τ = τ + k * τ := by push_cast; ring
      rw [e, cgFlow_add hRic hu hΔ hg, cgFlow_add hRic hu hΔ hg]
      rw [cgFlow_toReal_edist_local hRic hu hΔ hg (by rw [ih]; exact hd) hτ, ih]
  have := key N
  rwa [show (N : ℝ) * τ = t by rw [hτdef]; field_simp] at this

include hRic hu hΔ hg in
/-- `Phi_t` is `1`-Lipschitz for the extended distance (chain along an almost shortest path). -/
theorem cgFlow_edist_le (t : ℝ) (x y : M) :
    edist (cgFlow n u t x) (cgFlow n u t y) ≤ edist x y := by
  have hloc : ∀ a b : M, edist a b < ENNReal.ofReal (1 / 8) →
      edist (cgFlow n u t a) (cgFlow n u t b) ≤ edist a b := by
    intro a b hab
    have h1 : (edist a b).toReal < 1 / 8 := ENNReal.toReal_lt_of_lt_ofReal hab
    have := cgFlow_toReal_edist_of_lt hRic hu hΔ hg h1 t
    exact ((ENNReal.toReal_eq_toReal_iff' (edist_ne_top_of_connectedSpace _ _)
      (edist_ne_top_of_connectedSpace _ _)).1 this).le
  have hlen := isLengthSpace_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) M
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨γ, hc, h0, h1, hv⟩ := hlen.exists_lt hr
  have huc : UniformContinuousOn γ (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, hδγ⟩ := EMetric.uniformContinuousOn_iff.1 huc (ENNReal.ofReal (1 / 8))
    (by simp)
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set w : ℕ → ℝ := fun i ↦ ((min i N : ℕ) : ℝ) / N with hw
  have hwmono : Monotone w := fun i j hij ↦
    div_le_div_of_nonneg_right (Nat.cast_le.2 (min_le_min_right N hij)) hNr.le
  have hwmem : ∀ i, w i ∈ Icc (0 : ℝ) 1 := fun i ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hNr.le,
      (div_le_one hNr).2 (Nat.cast_le.2 (min_le_right _ _))⟩
  have hsum := eVariationOn.sum_le (f := γ) (n := N) hwmono hwmem
  have hw0 : w 0 = 0 := by simp [hw]
  have hwN : w N = 1 := by simp [hw, hNr.ne']
  have hchain := edist_le_range_sum_edist (fun i ↦ cgFlow n u t (γ (w i))) N
  simp only [hw0, hwN, h0, h1] at hchain
  have hterm : ∀ i ∈ Finset.range N, edist (cgFlow n u t (γ (w i))) (cgFlow n u t (γ (w (i + 1)))) ≤
      edist (γ (w (i + 1))) (γ (w i)) := by
    intro i hi
    have hi' : i + 1 ≤ N := Finset.mem_range.1 hi
    have hwi : w i = (i : ℝ) / N := by simp [hw, (Finset.mem_range.1 hi).le]
    have hwi1 : w (i + 1) = ((i + 1 : ℕ) : ℝ) / N := by simp only [hw]; rw [min_eq_left hi']
    have habs : |w i - w (i + 1)| = 1 / N := by
      have e : (i : ℝ) - ((i + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
      rw [hwi, hwi1, ← sub_div, e, abs_div, abs_neg, abs_one, abs_of_pos hNr]
    have hdlt : edist (w i) (w (i + 1)) < δ := by
      rw [edist_dist, Real.dist_eq, habs, one_div, ENNReal.ofReal_inv_of_pos hNr,
        ENNReal.ofReal_natCast]
      exact hN
    have hlt := hδγ (hwmem i) (hwmem (i + 1)) hdlt
    rw [edist_comm (γ (w (i + 1)))]
    exact hloc _ _ hlt
  calc edist (cgFlow n u t x) (cgFlow n u t y)
      ≤ ∑ i ∈ Finset.range N, edist (cgFlow n u t (γ (w i))) (cgFlow n u t (γ (w (i + 1)))) :=
        hchain
    _ ≤ ∑ i ∈ Finset.range N, edist (γ (w (i + 1))) (γ (w i)) := Finset.sum_le_sum hterm
    _ ≤ eVariationOn γ (Icc 0 1) := hsum
    _ ≤ r := hv.le

include hRic hu hΔ hg in
/-- **Target (4)**: `Phi_t` is a metric isometry, `edist (Phi_t x) (Phi_t y) = edist x y`. -/
theorem cgFlow_edist (t : ℝ) (x y : M) :
    edist (cgFlow n u t x) (cgFlow n u t y) = edist x y := by
  refine le_antisymm (cgFlow_edist_le hRic hu hΔ hg t x y) ?_
  have := cgFlow_edist_le hRic hu hΔ hg (-t) (cgFlow n u t x) (cgFlow n u t y)
  rwa [← cgFlow_add hRic hu hΔ hg, ← cgFlow_add hRic hu hΔ hg, neg_add_cancel, cgFlow_zero,
    cgFlow_zero] at this

include hRic hu hΔ hg in
theorem isometry_cgFlow (t : ℝ) : Isometry (cgFlow n u t) :=
  fun x y ↦ cgFlow_edist hRic hu hΔ hg t x y

end Isometry

end RicciGeometry
