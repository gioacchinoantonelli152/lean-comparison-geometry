module

public import RicciGeometry.Analysis.ConcaveSupport
public import RicciGeometry.Curvature.Sectional
public import RicciGeometry.Splitting.CGBusemann
public import RicciGeometry.Splitting.CGRay
public import IntermediateCurvature.Geometry.HopfRinowRiemannianComplete

/-!
# Definitions for the soul theorem (lecture notes, Lecture 13, pp. 70-73)

* `NonnegSectionalCurvature` -- `K >= 0`;
* `IsConcaveAlongGeodesics` -- a function on a manifold is concave if it is concave along every
  geodesic (p. 71);
* `IsTotallyConvex` -- totally convex set (Theorem 13.1, p. 70);
* `raysFrom` -- `R_o`, the rays starting at `o` (p. 72);
* `busemannInf` -- `f(x) = inf_{gamma in R_o} b_gamma(x)` (p. 72);
* `geodesic_reparam` -- reparametrization of a maximal geodesic at `s₀`;
* `IsConcaveAlongGeodesics.isTotallyConvex_superlevel` -- superlevel sets of concave functions are
  totally convex;
* `isConcaveAlongGeodesics_of_support` -- Lemma 13.2 along geodesics.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable (n M) in
/-- `K ≥ 0`: `0 ≤ sect x v w` for all tangent vectors, with `sect` the unnormalized
`⟨R(v,w)w, v⟩`. -/
def NonnegSectionalCurvature : Prop :=
  ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x), 0 ≤ sect x v w

/-- Concave function on a manifold (p. 71): concave along every maximal geodesic. -/
def IsConcaveAlongGeodesics (f : M → ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x),
    ConcaveOn ℝ (geodesicDomain x v) (fun s ↦ f (geodesic x v s))

/-- Totally convex set (Theorem 13.1, p. 70). -/
def IsTotallyConvex (C : Set M) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), x ∈ C → (1 : ℝ) ∈ geodesicDomain x v →
    geodesic x v 1 ∈ C → ∀ t ∈ Icc (0 : ℝ) 1, geodesic x v t ∈ C

/-- `R_o`, the rays starting at `o` (p. 72). -/
def raysFrom (o : M) : Set (ℝ≥0 → M) := {γ | IsGeodesicRay (n := n) γ ∧ γ 0 = o}

/-- `f(x) = inf_{γ ∈ R_o} b_γ(x)` (p. 72). -/
def busemannInf (o : M) (x : M) : ℝ := sInf ((fun γ ↦ busemann γ x) '' raysFrom (n := n) o)

/-- Reparametrization of a maximal geodesic at `s₀` in its domain: the maximal geodesic from
`γ(s₀)` with the shifted velocity is `τ ↦ γ(s₀ + τ)`, on the shifted domain. -/
theorem geodesic_reparam {x : M} {v : TangentSpace 𝓘(ℝ, 𝔼 n) x} {s₀ : ℝ}
    (hs : s₀ ∈ geodesicDomain x v) :
    ∃ w : TangentSpace 𝓘(ℝ, 𝔼 n) (geodesic x v s₀), ∀ τ : ℝ,
      (τ ∈ geodesicDomain (geodesic x v s₀) w ↔ s₀ + τ ∈ geodesicDomain x v) ∧
      (s₀ + τ ∈ geodesicDomain x v → geodesic (geodesic x v s₀) w τ = geodesic x v (s₀ + τ)) := by
  refine ⟨(geodesicFlow (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) s₀).2, fun τ => ⟨?_, ?_⟩⟩
  · exact mem_geodesicDomain_geodesicFlow_iff (q := (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) hs
  · intro hτ
    exact geodesic_geodesicFlow (q := (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) hs hτ

/-- A concave function (along geodesics) has totally convex superlevel sets. -/
theorem IsConcaveAlongGeodesics.isTotallyConvex_superlevel {f : M → ℝ}
    (hf : IsConcaveAlongGeodesics (n := n) f) (a : ℝ) :
    IsTotallyConvex (n := n) {x | a ≤ f x} := by
  intro x v hx h1 hx1 t ht
  have h0 : (0 : ℝ) ∈ geodesicDomain x v := zero_mem_geodesicDomain x v
  have hc := (hf x v).2 h0 h1 (sub_nonneg.2 ht.2) ht.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, geodesic_zero] at hc
  have hx' : a ≤ f x := hx
  have hx1' : a ≤ f (geodesic x v 1) := hx1
  show a ≤ f (geodesic x v t)
  nlinarith [ht.1, ht.2]

section Complete

variable [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- **Lemma 13.2 along geodesics**: a continuous `f` on a complete manifold that has, at every
point `y`, in every direction `w` and for every `η > 0`, a `C²` upper support `h` along the
geodesic (`f ∘ γ_{y,w} ≤ h` near `0`, equality at `0`, `h''(0) ≤ η`) is concave. -/
theorem isConcaveAlongGeodesics_of_support {f : M → ℝ} (hf : Continuous f)
    (hsupp : ∀ (y : M) (w : TangentSpace 𝓘(ℝ, 𝔼 n) y) (η : ℝ), 0 < η →
      ∃ ε : ℝ, 0 < ε ∧ ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Ioo (-ε) ε) ∧
        (∀ s ∈ Ioo (-ε) ε, f (geodesic y w s) ≤ h s) ∧ f y = h 0 ∧ deriv (deriv h) 0 ≤ η) :
    IsConcaveAlongGeodesics (n := n) f := by
  have hdom : ∀ (y : M) (w : TangentSpace 𝓘(ℝ, 𝔼 n) y) (τ : ℝ), τ ∈ geodesicDomain y w :=
    fun y w τ ↦ eq_univ_iff_forall.1 (geodesicDomain_eq_univ (E := 𝔼 n) y w) τ
  intro x v
  have hdx : geodesicDomain x v = univ := geodesicDomain_eq_univ (E := 𝔼 n) x v
  rw [hdx]
  have hcont : Continuous fun s : ℝ ↦ f (geodesic x v s) := by
    refine hf.comp (continuous_iff_continuousAt.2 fun t => ?_)
    have h := (isGeodesicOn_geodesic (E := 𝔼 n) x v).hasMFDerivAt (s := geodesicDomain x v) (t := t)
      (hdom x v t)
    exact h.continuousAt
  refine concaveOn_of_forall_upper_support ordConnected_univ hcont.continuousOn ?_
  intro t₀ _ η hη
  have hs₀ : t₀ ∈ geodesicDomain x v := hdom x v t₀
  obtain ⟨w, hw⟩ := geodesic_reparam hs₀
  obtain ⟨ε, hε, h, hcd, hle, heq, hd2⟩ := hsupp (geodesic x v t₀) w η hη
  have hgeo : ∀ t : ℝ, geodesic x v t = geodesic (geodesic x v t₀) w (t - t₀) := by
    intro t
    have := (hw (t - t₀)).2 (hdom x v _)
    rw [this]
    congr 1
    ring
  refine ⟨ε, hε, fun _ _ ↦ trivial, fun s ↦ h (s - t₀), ?_, ?_, ?_, ?_⟩
  · refine hcd.comp (contDiffOn_id.sub contDiffOn_const) fun s hs ↦ ?_
    show -ε < s - t₀ ∧ s - t₀ < ε
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    show f (geodesic x v s) ≤ h (s - t₀)
    rw [hgeo s]
    exact hle _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · simp only [sub_self]
    exact heq
  · have e1 : deriv (fun s ↦ h (s - t₀)) = fun s ↦ deriv h (s - t₀) :=
      funext fun s ↦ deriv_comp_sub_const h t₀ s
    rw [e1, deriv_comp_sub_const (deriv h) t₀ t₀]
    simpa using hd2

end Complete

end RicciGeometry
