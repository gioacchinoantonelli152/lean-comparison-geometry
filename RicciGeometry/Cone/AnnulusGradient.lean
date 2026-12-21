module

public import RicciGeometry.Cone.AnnulusDirichlet
public import IntermediateCurvature.Analysis.ChengYauPoisson

/-!
# The gradient bound on the annulus (proof of Proposition 18.8, (γ′))

Lecture notes, proof of Proposition 18.8, p. 124: "(a slight variation of) Moser iteration (on
annuli) gives `sup_{B_{3/2} ∖ B_{3ε/4}} |∇h| ≤ C(n, ν, ε)` (γ′)". Moser
iteration is avoidable: `Δh = 2n` is constant, so the Cheng–Yau estimate for `Δv = c`
(`IntermediateCurvature.norm_rgrad_le_of_poisson`) applied on balls `B_s(y) ⊆ Ω` together with
the sup bound (α) gives the interior gradient bound. No dependency on Moser iteration (15.14).

* `abs_distFn_sub_le` — `|d_p(z) − d_p(y)| ≤ d(y, z)`;
* `eball_subset_openAnnulus` — `B_s(y) ⊆ {a < d_p < b}` when `a + s ≤ d_p(y)`, `d_p(y) + s ≤ b`;
* `annulus_grad_bound` — (γ′): `|∇h(y)| ≤ C_CY(n) A / s` at such `y`, where `|h| ≤ A` on `Ω`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `|d_p(z) − d_p(y)| ≤ d(y, z)` in a connected space. -/
theorem abs_distFn_sub_le {M : Type u} [EMetricSpace M] [ConnectedSpace M] (p y z : M) :
    |distFn p z - distFn p y| ≤ distFn y z := by
  have hf : ∀ x x' : M, edist x x' ≠ ⊤ := edist_ne_top_of_connectedSpace
  have h1 : distFn p z ≤ distFn p y + distFn y z := by
    unfold distFn
    rw [← ENNReal.toReal_add (hf _ _) (hf _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf _ _, hf _ _⟩) (edist_triangle _ _ _)
  have h2 : distFn p y ≤ distFn p z + distFn y z := by
    unfold distFn
    rw [edist_comm y z, ← ENNReal.toReal_add (hf _ _) (hf _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf _ _, hf _ _⟩) (edist_triangle _ _ _)
  rw [abs_le]; constructor <;> linarith

theorem eball_subset_openAnnulus {M : Type u} [EMetricSpace M] [ConnectedSpace M] (p : M)
    {a b s : ℝ} {y : M} (h1 : a + s ≤ distFn p y) (h2 : distFn p y + s ≤ b) :
    eball y (ENNReal.ofReal s) ⊆ openAnnulus p a b := fun z hz ↦ by
  have hz' := mem_eball_ofReal_iff.1 hz
  have := abs_le.1 (abs_distFn_sub_le p y z)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]

/-- **(γ′)**: interior gradient bound for `Δh = 2n` on the annulus. -/
theorem annulus_grad_bound (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciGE n M (-κ)) (p : M)
    {a b s A : ℝ} (hs : 0 < s) (hκs : κ * s ^ 2 ≤ 1) (hA : 0 < A) (hcA : 2 * n * s ^ 2 ≤ A)
    {h : M → ℝ} (hh : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h (openAnnulus p a b))
    (hΔ : ∀ y ∈ openAnnulus p a b, rlap (𝔼 n) h y = 2 * n)
    (hbd : ∀ y ∈ openAnnulus p a b, |h y| ≤ A) {y : M} (h1 : a + s ≤ distFn p y)
    (h2 : distFn p y + s ≤ b) :
    ‖rgrad (E := 𝔼 n) h y‖ ≤ cyPoissonConst n * A / s := by
  have hsub := eball_subset_openAnnulus p h1 h2
  exact norm_rgrad_le_of_poisson hn hs hκ hκs hRic (by positivity) hA hcA (hh.mono hsub)
    (fun z hz ↦ hΔ z (hsub hz)) fun z hz ↦ hbd z (hsub hz)

end RicciGeometry
