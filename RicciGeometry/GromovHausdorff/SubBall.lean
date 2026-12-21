module

public import RicciGeometry.GromovHausdorff.PointedConverse
public import ReifenbergCheegerColding.Frozen.GHEDist
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sub-ball lemma for the pointed GH distance of open balls

If the pointed Gromov–Hausdorff distance (`pghEDist`) of the open balls
`(B_R(a), a)` and `(B_R(b), b)` is `< δ` and both spaces have approximate segments, then for every
`x` and `s > 0` with `d(a, x) + s + 2δ < R` there is a point `y` with `|d(b, y) − d(a, x)| ≤ 2δ`
such that `d_pGH((B_s(x), x), (B_s(y), y)) ≤ 90 δ`. In particular, for `x ∈ B_{1/2}(p)` and
`R = 1`, every `s < 1/2 − d(p, x) − 2δ` is allowed.

* `pghEDist_eball_le_of_small` — two balls of radius `s ≤ η` are at pointed distance `≤ 2η`;
* **`exists_pghEDist_subball_le`** — the sub-ball lemma (metric spaces with approximate segments);
* `EBall.isometryEquivOf` — an isometry `φ` with `φ y = y'` maps `B_s(y)` onto `B_s(y')`;
* **`pghEDist_subball_euclidean_le`** — target `ℝⁿ`: `d_pGH((B_s(x), x), (B_s(0), 0)) ≤ 90 δ`;
* `ghEDist_le_pghEDist`, **`ghEDist_subball_euclidean_le`** — the unpointed corollary
  (`ReifenbergCheegerColding.ghEDist` of the open balls).

For a Riemannian manifold `M` (an extended metric space) apply these to the pointed component
`PointedComponent n p` (a geodesic space, `isGeodesicSpace_pointedComponent`), whose open balls are
isometric to those of `M` (`eballIsometryEquiv`, `RicciGeometry/Cone/ConeLimitManifold.lean`).
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ENNReal

universe u v w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Metric

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- Two balls of radius `s ≤ η` are at pointed GH distance `≤ 2η` (glue the centres). -/
theorem pghEDist_eball_le_of_small {a : X} {b : Y} {s η : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hsη : s ≤ η) :
    pghEDist (EBall a s) (EBall b s) (EBall.center a hs) (EBall.center b hs) ≤
      ENNReal.ofReal (2 * η) := by
  have := pghEDist_le_of_glue (Z := Unit) (fun _ => EBall.center a hs)
    (fun _ => EBall.center b hs) (δ := η) (η := η) hη
    (fun _ _ => by simp only [dist_self, sub_self, abs_zero]; linarith)
    (fun x => ⟨(), by
      rw [EBall.dist_eq, dist_comm]
      exact (mem_eball_ofReal_iff.1 x.2).le.trans hsη⟩)
    (fun y => ⟨(), by
      rw [EBall.dist_eq, dist_comm]
      exact (mem_eball_ofReal_iff.1 y.2).le.trans hsη⟩)
    (x₀ := EBall.center a hs) (y₀ := EBall.center b hs) ()
    (by simp only [dist_self, add_zero]; linarith)
  exact this.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Sub-ball lemma.** If `d_pGH((B_R(a), a), (B_R(b), b)) < δ` (open balls, `pghEDist`) and both
spaces have approximate segments, then for every `x` and `s > 0` with `d(a, x) + s + 2δ < R` there
is `y` with `|d(b, y) − d(a, x)| ≤ 2δ` and `d_pGH((B_s(x), x), (B_s(y), y)) ≤ 90 δ`. -/
theorem exists_pghEDist_subball_le (hX : HasApproxSegments X) (hY : HasApproxSegments Y)
    {a : X} {b : Y} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (h : pghEDist (EBall a R) (EBall b R) (EBall.center a hR) (EBall.center b hR) <
      ENNReal.ofReal δ)
    {x : X} {s : ℝ} (hs : 0 < s) (hxs : dist a x + s + 2 * δ < R) :
    ∃ y : Y, |dist b y - dist a x| ≤ 2 * δ ∧
      pghEDist (EBall x s) (EBall y s) (EBall.center x hs) (EBall.center y hs) ≤
        ENNReal.ofReal (90 * δ) := by
  -- the correspondence map `g` of the coupling
  obtain ⟨c, hc⟩ := iInf_lt_iff.1 h
  rw [max_lt_iff] at hc
  obtain ⟨hH, h0⟩ := hc
  let := c.metric
  have hι : Isometry (Sum.inl : EBall a R → EBall a R ⊕ EBall b R) := c.isometry_inl
  have hκ : Isometry (Sum.inr : EBall b R → EBall a R ⊕ EBall b R) := c.isometry_inr
  have hH' : hausdorffEDist (range (Sum.inl : EBall a R → EBall a R ⊕ EBall b R))
      (range (Sum.inr : EBall b R → EBall a R ⊕ EBall b R)) < ENNReal.ofReal δ := hH
  obtain ⟨g, hga, hdist, hbase, hdense⟩ := exists_corr_of_isometry hR hι hκ
    (fun x ↦ by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self x) hH'
      exact ⟨y, edist_lt_ofReal.1 hy⟩)
    (fun y ↦ by
      rw [hausdorffEDist_comm] at hH'
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self y) hH'
      exact ⟨x, by rw [dist_comm]; exact edist_lt_ofReal.1 hx⟩)
    (edist_lt_ofReal.1 h0)
  have hax : 0 ≤ dist a x := dist_nonneg
  have hxR : x ∈ ball a R := mem_ball'.2 (by linarith)
  refine ⟨g x, ?_, ?_⟩
  · have := hdist a (mem_ball_self hR) x hxR
    rwa [hga] at this
  by_cases hsmall : s < 9 * δ
  · exact (pghEDist_eball_le_of_small hs (by positivity) hsmall.le).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  push Not at hsmall
  have hsub : closedBall x s ⊆ ball a R := fun z hz ↦ by
    rw [mem_closedBall, dist_comm] at hz
    exact mem_ball'.2 (by linarith [dist_triangle a x z])
  have hclose : GHClose g x (g x) s (9 * δ) := by
    refine ⟨by rw [dist_self]; positivity,
      fun u hu v hv ↦ (hdist u (hsub hu) v (hsub hv)).trans (by linarith), fun z hz ↦ ?_⟩
    rw [mem_closedBall] at hz
    have hbx : dist b (g x) ≤ dist a x + 2 * δ := hbase x hxR
    have hzR : z ∈ ball b R :=
      mem_ball'.2 (by linarith [dist_triangle b (g x) z, dist_comm z (g x)])
    obtain ⟨x', hx'R, -, hx'z⟩ := hdense z hzR
    have hxx' : dist x x' ≤ s + 4 * δ := by
      have h1 := hdist x hxR x' hx'R
      rw [abs_le] at h1
      linarith [dist_triangle (g x) z (g x'), dist_comm z (g x), dist_comm z (g x')]
    obtain ⟨x'', hx''1, hx''2⟩ : ∃ x'', dist x x'' ≤ s ∧ dist x'' x' ≤ 5 * δ := by
      by_cases hle : dist x x' ≤ s
      · exact ⟨x', hle, by rw [dist_self]; positivity⟩
      · obtain ⟨w, hw1, hw2⟩ := hX x x' s hs.le (le_of_lt (not_le.1 hle)) δ hδ
        exact ⟨w, hw1, by linarith⟩
    have hx''mem : x'' ∈ closedBall x s := by rw [mem_closedBall, dist_comm]; exact hx''1
    refine ⟨x'', hx''mem, ?_⟩
    have h2 := hdist x'' (hsub hx''mem) x' hx'R
    rw [abs_le] at h2
    linarith [dist_triangle (g x'') (g x') z]
  exact (pghEDist_eball_le_of_ghClose hX hY hs (by positivity) hsmall hclose).trans
    (ENNReal.ofReal_le_ofReal (by linarith))

/-- The unpointed GH distance is at most the pointed one (same couplings). -/
theorem ghEDist_le_pghEDist (x : X) (y : Y) :
    ReifenbergCheegerColding.ghEDist X Y ≤ pghEDist X Y x y := by
  unfold ReifenbergCheegerColding.ghEDist pghEDist
  exact iInf_mono fun _ ↦ le_max_left _ _

end Metric

/-- An isometry `φ` with `φ y = y'` maps the open ball `B_s(y)` isometrically onto `B_s(y')`. -/
def EBall.isometryEquivOf {Y : Type v} {Y' : Type w} [EMetricSpace Y] [EMetricSpace Y']
    (φ : Y ≃ᵢ Y') {y : Y} {y' : Y'} (hy : φ y = y') (s : ℝ) : EBall y s ≃ᵢ EBall y' s where
  toFun z := ⟨φ z.1, by rw [mem_eball', ← hy, φ.edist_eq]; exact mem_eball'.1 z.2⟩
  invFun z := ⟨φ.symm z.1, by
    rw [mem_eball', ← φ.edist_eq, φ.apply_symm_apply, hy]; exact mem_eball'.1 z.2⟩
  left_inv z := Subtype.ext (φ.symm_apply_apply _)
  right_inv z := Subtype.ext (φ.apply_symm_apply _)
  isometry_toFun := fun z w ↦ by
    show edist (φ z.1) (φ w.1) = edist z.1 w.1
    exact φ.edist_eq _ _

section Euclidean

variable {X : Type u} [MetricSpace X] {n : ℕ}

/-- **Sub-ball lemma, Euclidean target.** If `d_pGH((B_R(a), a), (B_R^{ℝⁿ}(0), 0)) < δ` and `X` has
approximate segments, then `d_pGH((B_s(x), x), (B_s^{ℝⁿ}(0), 0)) ≤ 90 δ` for every `x` and `s > 0`
with `d(a, x) + s + 2δ < R`. -/
theorem pghEDist_subball_euclidean_le (hX : HasApproxSegments X) {a : X} {R δ : ℝ} (hR : 0 < R)
    (hδ : 0 < δ)
    (h : pghEDist (EBall a R) (EBall (0 : 𝔼 n) R) (EBall.center a hR) (EBall.center 0 hR) <
      ENNReal.ofReal δ)
    {x : X} {s : ℝ} (hs : 0 < s) (hxs : dist a x + s + 2 * δ < R) :
    pghEDist (EBall x s) (EBall (0 : 𝔼 n) s) (EBall.center x hs) (EBall.center 0 hs) ≤
      ENNReal.ofReal (90 * δ) := by
  obtain ⟨y, -, hy⟩ := exists_pghEDist_subball_le hX hasApproxSegments_of_normedSpace hR hδ h hs hxs
  have hφ : IsometryEquiv.addRight (-y) y = (0 : 𝔼 n) := by simp
  have e := pghEDist_congr (IsometryEquiv.refl (EBall x s))
    (EBall.isometryEquivOf (IsometryEquiv.addRight (-y)) hφ s) (EBall.center x hs)
    (EBall.center y hs)
  have hc : EBall.isometryEquivOf (IsometryEquiv.addRight (-y)) hφ s (EBall.center y hs) =
      EBall.center (0 : 𝔼 n) hs := Subtype.ext hφ
  rw [hc] at e
  exact le_of_eq_of_le e hy

/-- **Unpointed corollary**: under the hypotheses of `pghEDist_subball_euclidean_le`,
`d_GH(B_s(x), B_s^{ℝⁿ}(0)) ≤ 90 δ` (`ReifenbergCheegerColding.ghEDist` of the open balls). -/
theorem ghEDist_subball_euclidean_le (hX : HasApproxSegments X) {a : X} {R δ : ℝ} (hR : 0 < R)
    (hδ : 0 < δ)
    (h : pghEDist (EBall a R) (EBall (0 : 𝔼 n) R) (EBall.center a hR) (EBall.center 0 hR) <
      ENNReal.ofReal δ)
    {x : X} {s : ℝ} (hs : 0 < s) (hxs : dist a x + s + 2 * δ < R) :
    ReifenbergCheegerColding.ghEDist (EBall x s) (EBall (0 : 𝔼 n) s) ≤ ENNReal.ofReal (90 * δ) :=
  (ghEDist_le_pghEDist _ _).trans (pghEDist_subball_euclidean_le hX hR hδ h hs hxs)

end Euclidean

end RicciGeometry
