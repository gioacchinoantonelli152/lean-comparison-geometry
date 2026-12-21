module

public import RicciGeometry.Soul.TotallyGeodesic
public import RicciGeometry.Soul.ConeMapEmbed
public import IntermediateCurvature.Geometry.CutLocus
public import IntermediateCurvature.Geometry.LocalMinimality
public import IntermediateCurvature.Geometry.ConjugateSymm

/-!
# Helpers for the propagation along geodesics

Lecture notes, Lemma 13.7 item 4 (p. 75).

* `mem_segDom_of_isNormalBall` -- a vector of Riemannian length `< ρ` at the centre of a normal ball
  of radius `ρ` is minimizing (`∈ segDom`);
* `dExp_reverse_radial` -- the radial velocity of the reversed ray: with `q = γ(t₀)`,
  `θ = -γ'(t₀)`, one has `D exp_q(t₀θ)[t₀θ] = -(t₀ ν)` (`ν = γ'(0)`);
* `exists_slice` -- a `(k-1)`-dimensional slice of a local parametrization of a `k`-submanifold,
  transverse to a given tangent vector.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- A vector of length `< ρ` at the centre of a normal ball of radius `ρ` is in `segDom`. -/
theorem mem_segDom_of_isNormalBall {y : M} {ρ : ℝ} {e : OpenPartialHomeomorph (𝔼 n) M}
    (h : IsNormalBall (𝔼 n) y ρ e) {u : 𝔼 n}
    (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ u < ρ) : u ∈ segDom (𝔼 n) y := by
  have hu' : u ∈ tangentBall (𝔼 n) y ρ := mem_tangentBall_iff_norm.2 hu
  have h1 := h.riemannianEDist_expMap hu'
  rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n))] at h1
  exact h1

/-- **The radial velocity of the reversed ray.** For `ξ = (x₁, ν)`, `q = γ_ξ(t₀)` and
`θ = -γ_ξ'(t₀)`: `D exp_q(t₀θ)[t₀θ] = -(t₀ ν)`. -/
theorem dExp_reverse_radial (x₁ : M) (ν : 𝔼 n) (t₀ : ℝ) :
    dExp (E := 𝔼 n) (M := M) (geodesicFlow (⟨x₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).1
      (t₀ • (-(geodesicFlow (⟨x₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).2) : 𝔼 n)
      (t₀ • (-(geodesicFlow (⟨x₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).2) : 𝔼 n) =
      -(t₀ • ν : 𝔼 n) := by
  set q : M := (geodesicFlow (⟨x₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).1 with hq
  set θ : 𝔼 n := -(geodesicFlow (⟨x₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀).2 with hθ
  have h1 : dExp q (t₀ • θ : 𝔼 n) (t₀ • θ : 𝔼 n) = t₀ • (dExp q (t₀ • θ : 𝔼 n) θ : 𝔼 n) :=
    (dExp q (t₀ • θ : 𝔼 n)).map_smul t₀ θ
  have h2 : (curveVel (𝔼 n) (geodesic q θ) t₀ : 𝔼 n) = (dExp q (t₀ • θ : 𝔼 n) θ : 𝔼 n) :=
    curveVel_geodesic_eq_dExp q θ t₀
  have h3 : (curveVel (𝔼 n) (geodesic q θ) t₀ : 𝔼 n) = (-1 : ℝ) • ν := by
    have hA := (isGeodesicOn_geodesic (E := 𝔼 n) q θ).hasMFDerivAt
      (mem_geodesicDomain_univ q θ t₀)
    have hB := hasMFDerivAt_comp_affine (a := t₀) (c := -1) (t := t₀) (t' := 0)
      (γ := geodesic x₁ ν) (v := ν) (w := (-1 : ℝ) • ν)
      (isGeodesicFrom_geodesic (E := 𝔼 n) x₁ ν).hasMFDerivAt (by ring) rfl
    have hB' := hB.congr_of_eventuallyEq (f₁ := geodesic q θ)
      (Eventually.of_forall fun τ ↦ by
        have := geodesic_reverse (⟨x₁, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) t₀ τ
        simp only [sub_eq_add_neg, neg_mul, one_mul] at this ⊢
        exact this)
    have h4 := DFunLike.congr_fun (hA.mfderiv.symm.trans hB'.mfderiv) (1 : ℝ)
    have h5 : (1 : ℝ) • (curveVel (𝔼 n) (geodesic q θ) t₀ : 𝔼 n) =
        (1 : ℝ) • ((-1 : ℝ) • ν : 𝔼 n) := h4
    rwa [one_smul, one_smul] at h5
  refine h1.trans ?_
  rw [← h2, h3, neg_one_smul]
  exact smul_neg _ _

/-- Geodesics are continuous curves. -/
theorem continuous_geodesic_curve (x : M) (v : 𝔼 n) :
    Continuous (geodesic x v) :=
  continuous_iff_continuousAt.2 fun t ↦
    ((isGeodesicOn_geodesic (E := 𝔼 n) x v).hasMFDerivAt
      (mem_geodesicDomain_univ x v t)).continuousAt

/-- **Unit-speed reparametrization at a point of a geodesic.** For `v ≠ 0` and every `τ`, there is a
unit vector `ν` at `γ(τ)` with `exp_{γ(τ)}(σ ν) = γ(τ + σ / ‖v‖)`. -/
theorem geodesic_unit_reparam {x : M} {v : 𝔼 n} (hv : v ≠ 0) (τ : ℝ) :
    ∃ ν : 𝔼 n,
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x v τ)) _ ν = 1 ∧
      ∀ σ : ℝ, geodesic (geodesic x v τ) ν σ =
        geodesic x v (τ + (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v)⁻¹ * σ) := by
  set a : ℝ := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v with ha
  have hapos : 0 < a := lt_of_le_of_ne (tnorm_nonneg x v) (Ne.symm ((tnorm_eq_zero x).not.mpr hv))
  set w : 𝔼 n := (geodesicFlow (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) τ).2 with hw
  have hwn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x v τ)) _ w = a :=
    tnorm_geodesicFlow (E := 𝔼 n) x v τ
  refine ⟨a⁻¹ • w, ?_, fun σ ↦ ?_⟩
  · rw [tnorm_smul (geodesic x v τ) a⁻¹ w, abs_of_pos (inv_pos.mpr hapos), hwn,
      inv_mul_cancel₀ hapos.ne']
  · exact (geodesic_smul (E := 𝔼 n) (p := geodesic x v τ) (v := w) (c := a⁻¹) (t := σ)
      (mem_geodesicDomain_univ _ _ _)).trans
      (geodesic_geodesicFlow (q := (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M))
        (mem_geodesicDomain_univ x v τ) (mem_geodesicDomain_univ x v _))

end RicciGeometry
