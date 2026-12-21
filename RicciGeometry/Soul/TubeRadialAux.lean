module

public import RicciGeometry.Soul.NormalBundle
public import RicciGeometry.Soul.ClosestPoint
public import IntermediateCurvature.Analysis.LaplacianComparison
public import IntermediateCurvature.Geometry.ConjugateSymm

/-!
# Geodesic and closest-point facts for the radial field (auxiliary)

* `curveVel_geodesic_reverse` -- velocity of a reversed geodesic;
* `inner_eq_zero_of_closest` -- **normality at a closest point**: if `y ∈ S` is the endpoint of a
  minimizing segment from a point `q` with `d(q, S) = d(q, y)`, then the initial vector of the
  geodesic from `y` to `q` is orthogonal to `T_yS` (`submanifoldTangent`).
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

/-- The Riemannian inner product only depends on the base point up to equality. -/
theorem tangentInner_congr_point {a b : M} (h : a = b) (v w : 𝔼 n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) a) _ v w = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) b) _ v w := by
  subst h; rfl

/-- The Riemannian norm only depends on the base point up to equality. -/
theorem tangentNorm_congr_point {a b : M} (h : a = b) (v : 𝔼 n) :
    @norm (TangentSpace 𝓘(ℝ, 𝔼 n) a) _ v = @norm (TangentSpace 𝓘(ℝ, 𝔼 n) b) _ v := by
  subst h; rfl

/-- **Velocity of a reversed geodesic.** If `γ_{q,θ}(τ) = γ_{x,ν}(t₀ - τ)` for all `τ`, then
`γ'_{q,θ}(t₀) = -ν`. -/
theorem curveVel_geodesic_reverse {q x : M} {θ ν : 𝔼 n} {t₀ : ℝ}
    (hrev : ∀ τ, geodesic (E := 𝔼 n) q θ τ = geodesic (E := 𝔼 n) x ν (t₀ - τ)) :
    (curveVel (𝔼 n) (geodesic (E := 𝔼 n) q θ) t₀ : 𝔼 n) = -ν := by
  have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) (geodesic (E := 𝔼 n) x ν) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ν) :=
    (isGeodesicFrom_geodesic (E := 𝔼 n) x ν).hasMFDerivAt
  have h1 := hasMFDerivAt_comp_affine (E := 𝔼 n) (a := t₀) (c := -1) (t := t₀) (w := -ν)
    h0 (by ring) (neg_one_smul ℝ ν)
  have hf : geodesic (E := 𝔼 n) q θ = fun τ ↦ geodesic (E := 𝔼 n) x ν (t₀ + -1 * τ) :=
    funext fun τ ↦ (hrev τ).trans (by congr 1; ring)
  have h2 := (isGeodesicOn_geodesic (E := 𝔼 n) q θ).hasMFDerivAt
    (mem_geodesicDomain_univ (E := 𝔼 n) q θ t₀)
  have h1' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) (geodesic (E := 𝔼 n) q θ) t₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-ν)) := by rw [hf]; exact h1
  have h3 := DFunLike.congr_fun (h2.mfderiv.symm.trans h1'.mfderiv) (1 : ℝ)
  have e : ∀ w : 𝔼 n, ((1 : ℝ →L[ℝ] ℝ).smulRight w) (1 : ℝ) = w := fun w ↦ by simp
  exact (e _).symm.trans (h3.trans (e _))

/-- **Normality at a closest point.** Let `y ∈ S`, `ν` a unit vector at `y` and `s > 0` with
`s ν` minimizing (`d(y, exp_y(sν)) = s`), and suppose no point of `S` is closer than `s` to
`q = exp_y(sν)`. Then `ν ⟂ T_yS`. -/
theorem inner_eq_zero_of_closest {k : ℕ} {S : Set M} {y : M} {ν : 𝔼 n} {s : ℝ} (hs : 0 < s)
    (hν : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ ν = 1) (hseg : (s • ν : 𝔼 n) ∈ segDom (𝔼 n) y)
    (hmin : ∀ z ∈ S, ENNReal.ofReal s ≤ edist (expMap (E := 𝔼 n) y (s • ν : 𝔼 n)) z) :
    ∀ v ∈ submanifoldTangent (n := n) k S y,
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ v ν = 0 := by
  rintro v ⟨U, W, φ, hl, w₁, hw₁, hφw₁, ξ, hξ⟩
  obtain ⟨hU, hW, hφ, hinj, himg, -⟩ := hl
  have hν0 : (ν : 𝔼 n) ≠ 0 := by
    intro h0
    have h1 := (tnorm_eq_zero (E := 𝔼 n) y (v := ν)).2 h0
    rw [h1] at hν
    exact zero_ne_one hν
  have hnt : Nontrivial (𝔼 n) := ⟨⟨ν, 0, hν0⟩⟩
  have hn : 0 < n := by
    have := Module.finrank_pos (R := ℝ) (M := 𝔼 n)
    rwa [finrank_euclideanSpace_fin] at this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℝ (𝔼 n) = m + 1 :=
    ⟨n - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
  have ht₀ : s / 2 ∈ Ioo 0 s := ⟨by linarith, by linarith⟩
  obtain ⟨hθ, hxq, hsegq, hqy⟩ := reverse_facts (E := 𝔼 n) hν hseg ht₀
  have hinjq := injective_dExp_reverse (E := 𝔼 n) hm hν hseg ht₀
  set q : M := (geodesicFlow (⟨y, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) (s / 2)).1 with hq
  set θ : 𝔼 n := -(geodesicFlow (⟨y, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) (s / 2)).2 with hθdef
  set Q : M := expMap (E := 𝔼 n) y (s • ν : 𝔼 n) with hQ
  have hdqQ : edist q Q = ENNReal.ofReal (s - s / 2) := hqy
  have hdqy : edist q y = ENNReal.ofReal (s / 2) := by
    have h : edist q (expMap (E := 𝔼 n) q ((s / 2) • θ : 𝔼 n)) =
        ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ ((s / 2) • θ : 𝔼 n)) := hsegq
    have hxq' : expMap (E := 𝔼 n) q ((s / 2) • θ : 𝔼 n) = y := hxq
    rwa [hxq', tnorm_unit_smul q hθ ht₀.1.le] at h
  have hφat : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w₁ := hφ.contMDiffAt (hW.mem_nhds hw₁)
  have hφv : φ w₁ = expMap (E := 𝔼 n) q ((s / 2) • θ : 𝔼 n) := by rw [hφw₁]; exact hxq.symm
  have hnorm : edist q (φ w₁) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ ((s / 2) • θ : 𝔼 n)) := by
    rw [tnorm_unit_smul q hθ ht₀.1.le, hφw₁]; exact hdqy
  have hminq : ∀ᶠ w in 𝓝 w₁, edist q (φ w₁) ≤ edist q (φ w) := by
    filter_upwards [hW.mem_nhds hw₁] with w hw
    have hwS : φ w ∈ S := (himg ▸ mem_image_of_mem φ hw : φ w ∈ S ∩ U).1
    have h1 : ENNReal.ofReal s ≤ edist Q (φ w) := hmin _ hwS
    have h2 : edist Q (φ w) ≤ edist Q q + edist q (φ w) := edist_triangle _ _ _
    have h3 : ENNReal.ofReal (s - s / 2) + ENNReal.ofReal (s / 2) ≤
        ENNReal.ofReal (s - s / 2) + edist q (φ w) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith), show s - s / 2 + s / 2 = s by ring]
      rw [edist_comm Q q, hdqQ] at h2
      exact h1.trans h2
    have h4 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h3
    rw [hφw₁, hdqy]; exact h4
  have h0 := inner_dExp_radial_eq_zero_of_closest hinjq hφat hφv hnorm hminq ξ
  -- the radial velocity is `-(s/2) ν`
  have hrev : ∀ τ, geodesic (E := 𝔼 n) q θ τ = geodesic (E := 𝔼 n) y ν (s / 2 - τ) := fun τ ↦
    geodesic_reverse (⟨y, ν⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) (s / 2) τ
  have hvel := curveVel_geodesic_reverse (n := n) hrev
  rw [curveVel_geodesic_eq_dExp q θ (s / 2)] at hvel
  have hR : (dExp (E := 𝔼 n) q ((s / 2) • θ : 𝔼 n) ((s / 2) • θ : 𝔼 n) : 𝔼 n) =
      (-(s / 2)) • ν :=
    ((dExp (E := 𝔼 n) q ((s / 2) • θ : 𝔼 n)).map_smul (s / 2) θ).trans
      ((congrArg (fun z : 𝔼 n ↦ (s / 2) • z) hvel).trans (by rw [smul_neg, neg_smul]))
  have hxq' : expMap (E := 𝔼 n) q ((s / 2) • θ : 𝔼 n) = y := hxq
  have h1 := (tangentInner_congr_point hxq'
    (dExp (E := 𝔼 n) q ((s / 2) • θ : 𝔼 n) ((s / 2) • θ : 𝔼 n))
    (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w₁ ξ : 𝔼 n)).symm.trans h0
  have hξ' : (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w₁ ξ : 𝔼 n) = v := hξ
  rw [hR, hξ'] at h1
  have h2 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ ((-(s / 2)) • ν : 𝔼 n) v =
      (-(s / 2)) * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ ν v :=
    @inner_smul_left ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ _ ν v (-(s / 2))
  rw [h2] at h1
  have h3 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ ν v = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact h
  exact (@real_inner_comm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ v ν).symm.trans h3

end RicciGeometry
