module

public import RicciGeometry.GromovHausdorff.SubBall
public import RicciGeometry.Cone.ConeLimitManifold

/-!
# Sub-ball lemma on Riemannian manifolds

The sub-ball lemma `pghEDist_subball_euclidean_le` (`RicciGeometry/GromovHausdorff/SubBall.lean`)
for a complete Riemannian manifold `M` (an extended metric space, not necessarily connected): if
`d_pGH((B_R(p), p), (B_R^{ℝⁿ}(0), 0)) < δ` (open balls, `pghEDist`), then for every
`x` with `d(p, x) < ∞` and `s > 0` with `d(p, x) + s + 2δ < R`,
`d_pGH((B_s(x), x), (B_s^{ℝⁿ}(0), 0)) ≤ 90 δ`, and the same bound holds for the unpointed
`ReifenbergCheegerColding.ghEDist` of the open balls. Proof: pass to the pointed
component of `p` (a geodesic space), whose open balls are isometric to those of `M`.

* `eballIsometryEquivPC` — `B_s(x) ⊂ M` is isometric to the ball of the component of `p`;
* **`pghEDist_subball_euclidean_le_of_manifold`**, **`ghEDist_subball_euclidean_le_of_manifold`**.
-/

@[expose] public section

noncomputable section

open Set Metric Manifold Bundle
open scoped ENNReal Manifold

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- A point of `B_s(x)`, `d(p, x) < ∞`, is at finite distance from `p`. -/
theorem edist_ne_top_of_mem_eball_of_ne_top {p x : M} (hx : edist p x ≠ ⊤) {s : ℝ}
    (a : EBall x s) : edist p a.1 ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, ne_top_of_lt (mem_eball'.1 a.2)⟩)
    (edist_triangle _ _ _)

/-- The open ball `B_s(x)` of `M`, `d(p, x) < ∞`, is isometric to the open ball of the component
of `p` centred at `x`. -/
def eballIsometryEquivPC {p x : M} (hx : edist p x ≠ ⊤) (s : ℝ) :
    EBall x s ≃ᵢ EBall (toPC (n := n) hx) s where
  toFun a := ⟨toPC (edist_ne_top_of_mem_eball_of_ne_top hx a), a.2⟩
  invFun b := ⟨pcVal b.1, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := fun _ _ ↦ rfl

variable [CompleteSpace M]

/-- **Sub-ball lemma on a manifold.** If `d_pGH((B_R(p), p), (B_R^{ℝⁿ}(0), 0)) < δ`, then for every
`x` with `d(p, x) < ∞` and every `s > 0` with `d(p, x) + s + 2δ < R`,
`d_pGH((B_s(x), x), (B_s^{ℝⁿ}(0), 0)) ≤ 90 δ`. -/
theorem pghEDist_subball_euclidean_le_of_manifold {p : M} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (h : pghEDist (EBall p R) (EBall (0 : 𝔼 n) R) (EBall.center p hR) (EBall.center 0 hR) <
      ENNReal.ofReal δ)
    {x : M} (hx : edist p x ≠ ⊤) {s : ℝ} (hs : 0 < s)
    (hxs : (edist p x).toReal + s + 2 * δ < R) :
    pghEDist (EBall x s) (EBall (0 : 𝔼 n) s) (EBall.center x hs) (EBall.center 0 hs) ≤
      ENNReal.ofReal (90 * δ) := by
  have hR' : pghEDist (EBall (PointedComponent.base n p) R) (EBall (0 : 𝔼 n) R)
      (EBall.center _ hR) (EBall.center 0 hR) < ENNReal.ofReal δ := by
    have e := pghEDist_congr (eballIsometryEquiv (n := n) p R) (IsometryEquiv.refl _)
      (EBall.center p hR) (EBall.center (0 : 𝔼 n) hR)
    exact lt_of_eq_of_lt e h
  have hd : dist (PointedComponent.base n p) (toPC (n := n) hx) = (edist p x).toReal := rfl
  have key := pghEDist_subball_euclidean_le (isGeodesicSpace_pointedComponent p).hasApproxSegments
    hR hδ hR' (x := toPC (n := n) hx) hs (by rw [hd]; exact hxs)
  have e := pghEDist_congr (eballIsometryEquivPC (n := n) hx s) (IsometryEquiv.refl _)
    (EBall.center x hs) (EBall.center (0 : 𝔼 n) hs)
  exact le_of_eq_of_le e.symm key

/-- **Unpointed corollary**: under the hypotheses of
`pghEDist_subball_euclidean_le_of_manifold`, `d_GH(B_s(x), B_s^{ℝⁿ}(0)) ≤ 90 δ`. -/
theorem ghEDist_subball_euclidean_le_of_manifold {p : M} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (h : pghEDist (EBall p R) (EBall (0 : 𝔼 n) R) (EBall.center p hR) (EBall.center 0 hR) <
      ENNReal.ofReal δ)
    {x : M} (hx : edist p x ≠ ⊤) {s : ℝ} (hs : 0 < s)
    (hxs : (edist p x).toReal + s + 2 * δ < R) :
    ReifenbergCheegerColding.ghEDist (EBall x s) (EBall (0 : 𝔼 n) s) ≤ ENNReal.ofReal (90 * δ) :=
  (ghEDist_le_pghEDist _ _).trans
    (pghEDist_subball_euclidean_le_of_manifold hR hδ h hx hs hxs)

end RicciGeometry
