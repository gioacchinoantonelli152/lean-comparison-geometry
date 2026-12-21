module

public import RicciGeometry.Cone.AnnulusCutoff
public import RicciGeometry.Cone.AnnulusPoincare
public import RicciGeometry.Cone.AnnulusGradient

/-!
# Proposition 18.8, the `L²` gradient estimate (c) with all inputs assembled

Lecture notes, Proposition 18.8 (p. 123) and its proof (pp. 123–124), steps (α), (I), (II), (β)
and the `L²` form of (c), on a complete **connected** manifold of dimension `n = m + 1` (the
polar coordinates and the PDE toolkit of `intermediate_curvature` are stated on connected
manifolds; the reduction to the component of `p` is not done here).

`exists_annulus_conical_energy` (intermediate result, explicit constants): there is `C = C(n)`
(the constant of `(35)`) such that for `δ ∈ (0, 1]`, `Ric ≥ −(n − 1)δ` (#0), the pinching (#2)
at radii `8, 16`, `0 < a < b ≤ 8` with `(n − 1)²δ b² ≤ 1`, and `η ∈ (0, 1]`, there are `g`
(smooth, `|g − d_p²| ≤ η` on `B̄_b(p)`) and `h` smooth on `Ω = {a < d_p < b}` with `Δh = 2n`,
`h − g ∈ H¹₀(Ω)`, `|h| ≤ A₀ = 2b^{n+2}/aⁿ + b² + 1` on `Ω` (α), and
`∫_Ω |∇h − ∇d_p²|² ≤ 2((A₀ + b² + 2)(2c₁|Ω| + 4Cδ) + η)`, `c₁ = 2b√((n − 1)²δ)`.

All the hypotheses of the Proposition except (#1) enter; (#2′) enters through (#2)
(`RicciGeometry.pinching_eight_of_pinching`). The right-hand side tends to `0` with `δ` and `η`
for fixed `a, b` (`|Ω| ≤ V(n, −1, b)` by Bishop–Gromov).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Proposition 18.8, `L²` form of (c), with (α)** (intermediate; connected `M`,
`n = m + 1`, explicit constants). -/
theorem exists_annulus_conical_energy (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
        [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] [CompleteSpace M] [ConnectedSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume (m + 1) M μ →
        RicciGE (m + 1) M (-((((m + 1 : ℕ) : ℝ) - 1) * δ)) →
        ∀ p : M, ballVolume μ p 8 / volModel (m + 1) (-δ) 8 -
          ballVolume μ p 16 / volModel (m + 1) (-δ) 16 < δ →
        ∀ a b η : ℝ, 0 < a → a < b → b ≤ 8 → (m : ℝ) * (m * δ) * b ^ 2 ≤ 1 → 0 < η → η ≤ 1 →
        ∃ g h : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
          (∀ y, distFn p y ≤ b → |g y - distFn p y ^ 2| ≤ η) ∧
          ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) ∞ h (openAnnulus p a b) ∧
          (∀ y ∈ openAnnulus p a b, rlap (𝔼 (m + 1)) h y = 2 * ((m + 1 : ℕ) : ℝ)) ∧
          PDE.IsH10Limit (n := m + 1) μ (openAnnulus p a b) (h - g) ∧
          (∀ y ∈ openAnnulus p a b,
            |h y| ≤ 2 * b ^ (m + 1 + 2) / a ^ (m + 1) + b ^ 2 + 1) ∧
          IntegrableOn (fun y ↦ ‖rgrad (E := 𝔼 (m + 1)) h y -
            rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ^ 2) (openAnnulus p a b) μ ∧
          ∫ y in openAnnulus p a b, ‖rgrad (E := 𝔼 (m + 1)) h y -
            rgrad (E := 𝔼 (m + 1)) (fun z ↦ distFn p z ^ 2) y‖ ^ 2 ∂μ ≤
            2 * ((2 * b ^ (m + 1 + 2) / a ^ (m + 1) + b ^ 2 + 1 + b ^ 2 + 1 + 1) *
              (2 * (2 * b * √((((m + 1 : ℕ) : ℝ) - 1) * (m * δ))) *
                μ.real (openAnnulus p a b) + 4 * (C * δ)) + η) := by
  obtain ⟨C, hC0, h35⟩ := eq_thirtyfive.{u} m
  refine ⟨C, hC0, ?_⟩
  intro δ hδ hδ1 M _ _ _ _ _ _ _ _ _ _ μ hμ hRic p h2 a b η ha hab hb8 hκb hη hη1
  have hm1 : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  have hκ : 0 ≤ (m : ℝ) * δ := by positivity
  have hRic' : RicciGE (m + 1) M (-((m : ℝ) * δ)) := by rw [← hm1]; exact hRic
  have hκb' : (((m + 1 : ℕ) : ℝ) - 1) * (m * δ) * b ^ 2 ≤ 1 := by rw [hm1]; exact hκb
  obtain ⟨L, hL⟩ := exists_isOrthonormalCoord (n := m + 1) p
  have hE : ∀ s, 0 < s → s ≤ b →
      |((m + 1 : ℕ) : ℝ) * ballVolume μ p s - s * (polarPerimeter p L s).toReal| ≤ C * δ :=
    fun s hs hsb ↦ h35 δ hδ hδ1 M μ hμ hRic p L hL h2 s hs (hsb.trans hb8)
  obtain ⟨g, h, hg, hgc, hgd, hgi, hgη, hh, hΔ, hH⟩ :=
    exists_annulus_poisson_dirichlet hμ p ha hab hη
  have hbd := annulus_poisson_bounds (n := m + 1) (by omega) hμ hκ hRic' p ha hab hκb' hg hgc hgd hh
    hΔ hH
  set A₀ := 2 * b ^ (m + 1 + 2) / a ^ (m + 1) + b ^ 2 + 1 with hA₀
  have hb0 : 0 ≤ b := ha.le.trans hab.le
  have hA0 : 0 ≤ 2 * b ^ (m + 1 + 2) / a ^ (m + 1) := by positivity
  have hhA : ∀ y ∈ openAnnulus p a b, |h y| ≤ A₀ := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := hbd y hy
    rw [abs_le]; constructor
    · have : 0 ≤ b ^ 2 := sq_nonneg b
      linarith [hA₀]
    · linarith [hA₀]
  have hgA : ∀ y ∈ openAnnulus p a b, |g y| ≤ b ^ 2 + 1 := fun y hy ↦ by
    have h1 := abs_le.1 (hgd y hy.2.le)
    have h3 : distFn p y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (distFn_nonneg p y) hy.2.le 2
    have h4 : 0 ≤ distFn p y ^ 2 := sq_nonneg _
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have hw : ∀ y ∈ openAnnulus p a b, |h y - g y| ≤ A₀ + b ^ 2 + 1 := fun y hy ↦
    (abs_sub _ _).trans (add_le_add (hhA y hy) (hgA y hy)) |>.trans_eq (by ring)
  have hrad := exists_annulus_radial_test hμ hL (κ := -δ) (by linarith)
    (ricciGE_mul_neg_of_pinching hRic) ha hab hE
  have hen := annulus_energy_le (n := m + 1) (by omega) hμ hκ hRic' p ha hab hg hh hΔ hH
    (C₀ := A₀ + b ^ 2 + 1) (by positivity) hw hgi hgη hrad
  exact ⟨g, h, hg, hgc, hgd, hh, hΔ, hH, hhA, hen.1, hen.2.trans_eq (by ring)⟩

end RicciGeometry
