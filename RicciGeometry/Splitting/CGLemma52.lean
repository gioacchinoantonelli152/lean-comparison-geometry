module

public import RicciGeometry.Splitting.CGLemma52Aux

/-!
# Lemma 5.2 (Cheeger-Gromoll): `IsGradientSplitting` and `lemma_5_2`

Lecture notes, Lemma 5.2 (pp. 23-24).  Let `u : M -> R` be harmonic with `|grad u|^2 = 1` on a complete connected
Riemannian manifold with `Ric >= 0`.  Then `|Hess u| = 0`, `grad u` is parallel, and
`psi : R x N -> M`, `psi (t, x) = Phi_t x` (`N = u^{-1}(0)`, `Phi` the flow of `grad u`) is an
isometry, in the unpacked form `IsGradientSplitting u`:

* (A) the flow lines are integral curves of `grad u`; (B) `u (Phi_t x) = u x + t`;
* (C) `psi` is bijective with inverse `p -> (u p, Phi_{-u p} p)`;
* (D) each `Phi_t` has isometric differential (`cgNorm_mfderiv_of_edist` applied to the metric
  isometry `cgFlow_edist`, then polarization);
* (E) `d Phi_t (grad u) = grad u (Phi_t)`, whence `psi^* g = dt^2 + g|_N`.

Completeness is added to the hypotheses (without it the lemma is false).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

section Def

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The unpacked conclusion "`ψ : ℝ × N → M` is an isometry onto `(M, g)` from `(ℝ × N, dt² + g|_N)`",
`N = u⁻¹(0)`, `ψ(t, x) = Φ t x`, `Φ` the flow of `∇u` (Lemma 5.2 (A)–(E)). -/
def IsGradientSplitting (u : M → ℝ) : Prop :=
  ∃ Φ : ℝ → M → M,
    (∀ x, Φ 0 x = x) ∧
    (∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (rgrad (E := 𝔼 n) u)) ∧                      -- (A)
    (∀ t x, u (Φ t x) = u x + t) ∧                                                       -- (B)
    (∀ t, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (Φ t)) ∧
    Function.Bijective (fun p : ℝ × (u ⁻¹' {0}) ↦ Φ p.1 p.2.1) ∧                         -- (C)
    (∀ p : M, Φ (-u p) p ∈ u ⁻¹' {0} ∧ Φ (u p) (Φ (-u p) p) = p) ∧                      -- (C) inverse
    (∀ t x (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x),                                            -- (D)
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (Φ t x)) _ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (Φ t) x v)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (Φ t) x w) = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w) ∧
    ∀ (t : ℝ) (x : M), u x = 0 → ∀ (a b : ℝ) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x),         -- (E)
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) u x) v = 0 →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) u x) w = 0 →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (Φ t x)) _
          (a • rgrad (E := 𝔼 n) u (Φ t x) + mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (Φ t) x v)
          (b • rgrad (E := 𝔼 n) u (Φ t x) + mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (Φ t) x w) =
        a * b + @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w

end Def

section Inner

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem cgi_add_left (q : M) (a b c : TangentSpace 𝓘(ℝ, 𝔼 n) q) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (a + b) c =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ a c + @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ b c :=
  inner_add_left a b c

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem cgi_add_right (q : M) (a b c : TangentSpace 𝓘(ℝ, 𝔼 n) q) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ a (b + c) =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ a b + @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ a c :=
  inner_add_right a b c

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem cgi_smul_left (q : M) (r : ℝ) (a b : TangentSpace 𝓘(ℝ, 𝔼 n) q) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (r • a) b =
      r * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ a b :=
  real_inner_smul_left a b r

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
theorem cgi_smul_right (q : M) (r : ℝ) (a b : TangentSpace 𝓘(ℝ, 𝔼 n) q) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ a (r • b) =
      r * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ a b :=
  real_inner_smul_right a b r

end Inner

section Proof

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  {u : M → ℝ} (hRic : RicciGE n M 0) (hu : CMDiff ∞ u)
  (hΔ : ∀ x, rlap (𝔼 n) u x = 0) (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1)

include hRic hu hΔ hg in
/-- (D): the differential of `Phi_t` preserves the Riemannian inner product. -/
theorem cgInner_mfderiv (t : ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (cgFlow n u t x)) _
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (cgFlow n u t) x v)
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (cgFlow n u t) x w) =
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w := by
  have hnorm := fun v : TangentSpace 𝓘(ℝ, 𝔼 n) x ↦
    cgNorm_mfderiv_of_edist (contMDiff_cgFlow (n := n) hu t) (cgFlow_edist hRic hu hΔ hg t) x v
  exact (LinearMap.norm_map_iff_inner_map_map
    (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (cgFlow n u t) x)).1 hnorm v w

omit [ConnectedSpace M] in
include hRic hu hΔ hg in
/-- (E): `d Phi_t (grad u (x)) = grad u (Phi_t x)`. -/
theorem cgMfderiv_rgrad (t : ℝ) (x : M) :
    mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (cgFlow n u t) x (rgrad (E := 𝔼 n) u x) =
      rgrad (E := 𝔼 n) u (cgFlow n u t x) := by
  have hΦ : MDiffAt (cgFlow n u t) (cgFlow n u 0 x) :=
    ((contMDiff_cgFlow (n := n) hu t) _).mdifferentiableAt (by simp)
  have h1 := (hΦ.hasMFDerivAt).comp (0 : ℝ) (cgFlow_isMIntegralCurve hRic hu hΔ hg x 0)
  have h2 := cgFlow_isMIntegralCurve hRic hu hΔ hg (cgFlow n u t x) 0
  have heq : (fun s : ℝ ↦ cgFlow n u s (cgFlow n u t x)) =
      (cgFlow n u t) ∘ fun s : ℝ ↦ cgFlow n u s x := by
    funext s
    simp only [Function.comp]
    rw [← cgFlow_add hRic hu hΔ hg, ← cgFlow_add hRic hu hΔ hg, add_comm]
  rw [heq] at h2
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  have h4 : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (cgFlow n u t) (cgFlow n u 0 x)
      ((1 : ℝ) • rgrad (E := 𝔼 n) u (cgFlow n u 0 x)) =
      (1 : ℝ) • rgrad (E := 𝔼 n) u (cgFlow n u t (cgFlow n u 0 x)) := h3
  rw [one_smul, one_smul] at h4
  rw [cgFlow_zero] at h4
  exact h4

end Proof

section Main

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **Lemma 5.2** (lecture notes pp. 23-24; completeness and connectedness added).
For harmonic `u` with `|grad u|^2 = 1` on a complete connected Riemannian manifold with
`Ric >= 0`: `|Hess u|^2 = 0`, `Hess u = 0` (`grad u` is parallel), and the flow of `grad u` gives
the isometry `R x u^{-1}(0) -> M` (`IsGradientSplitting u`). -/
theorem lemma_5_2 [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
    (hRic : RicciGE n M 0) {u : M → ℝ}
    (hu : CMDiff ∞ u) (hΔ : ∀ x, rlap (𝔼 n) u x = 0)
    (hg : ∀ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1) :
    (∀ x, hsNormSq (rhess (𝔼 n) u x) = 0) ∧ (∀ x, rhess (𝔼 n) u x = 0) ∧ IsGradientSplitting (n := n) u := by
  refine ⟨cgHsNormSq_rhess_eq_zero hRic hu hΔ hg, cgRhess_eq_zero hRic hu hΔ hg,
    cgFlow n u, cgFlow_zero n u, cgFlow_isMIntegralCurve hRic hu hΔ hg, u_cgFlow hRic hu hΔ hg,
    fun t ↦ contMDiff_cgFlow (n := n) hu t, cgFlow_bijective hRic hu hΔ hg,
    fun p ↦ ⟨cgFlow_neg_mem hRic hu hΔ hg p, cgFlow_cgFlow_neg hRic hu hΔ hg p⟩,
    cgInner_mfderiv hRic hu hΔ hg, ?_⟩
  intro t x _ a b v w hv hw
  have hn : ‖rgrad (E := 𝔼 n) u x‖ ^ 2 = 1 := hg x
  have hgg : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (rgrad (E := 𝔼 n) u x)
      (rgrad (E := 𝔼 n) u x) = 1 := by
    rw [real_inner_self_eq_norm_sq]; exact hn
  rw [← cgMfderiv_rgrad hRic hu hΔ hg t x]
  set A := mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (cgFlow n u t) x
  have hA := cgInner_mfderiv hRic hu hΔ hg t x
  have hvg : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v (rgrad (E := 𝔼 n) u x) = 0 := by
    rw [real_inner_comm]; exact hv
  rw [cgi_add_left, cgi_add_right, cgi_add_right, cgi_smul_left, cgi_smul_left, cgi_smul_right,
    cgi_smul_right, hA, hA, hA, hA, hgg, hw, hvg]
  ring

end Main

end RicciGeometry
