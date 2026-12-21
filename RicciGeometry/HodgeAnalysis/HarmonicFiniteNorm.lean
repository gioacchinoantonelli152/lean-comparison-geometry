module

public import RicciGeometry.HodgeAnalysis.HarmonicFiniteCompact
public import RicciGeometry.Hodge.Harmonic
public import RicciGeometry.Hodge.GardingBound
public import RicciGeometry.Forms.Adjoint

/-!
# The `L²` inner-product space of harmonic forms; sequential compactness of its unit ball

On a closed manifold with Riemannian volume `μ`:

* `harmFin_hodgeDirichlet_eq_zero`: for a harmonic form the Hodge Dirichlet integral vanishes
  (from `∫ ⟨Δ_H h, h⟩ = ∫ |dh|² + |δh|²`; no connectedness needed, `μ` is a hypothesis);
* `harmFin_exists_bound_covNormSq`: `∫ |∇h|² ≤ K ∫ |h|²` for harmonic `h` (Gårding);
* `harmFin_harmonic_cauchy_subseq`: every sequence of harmonic `p`-forms with `∫ |h_k|² ≤ B` has an
  `L²`-Cauchy subsequence (Rellich on the components, `harmFin_cauchy_subseq`);
* `HarmL2 n M μ p`: the type of harmonic `p`-forms with the `L²` inner product (a type synonym
  for `harmonicForms`, carrying `NormedAddCommGroup` and `InnerProductSpace ℝ` instances once
  `Fact (IsRiemannianVolume n M μ)` is available).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe w

set_option linter.unusedSectionVars false

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume)

variable {n : ℕ} {M : Type w} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {μ : Measure M}

/-- For a harmonic form the Hodge Dirichlet integral vanishes. -/
theorem harmFin_hodgeDirichlet_eq_zero (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    {h : Form (𝔼 n) M p} (hh : h ∈ harmonicForms (𝔼 n) M p) : hodgeDirichlet μ p h = 0 := by
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  cases p with
  | zero =>
    have h1 := integral_hodgeLap_inner_zero hμ h hh.1 (hasCompactSupportForm_of_compactSpace h)
    rw [hh.2] at h1
    have h0 : ∀ x, formInner ((0 : Form (𝔼 n) M 0) x) (h x) = 0 := fun x ↦ formInner_zero_left' _
    simp only [h0, integral_zero] at h1
    exact h1.symm
  | succ q =>
    have h1 := integral_hodgeLap_inner hμ h hh.1 (hasCompactSupportForm_of_compactSpace h)
    rw [hh.2] at h1
    have h0 : ∀ x, formInner ((0 : Form (𝔼 n) M (q + 1)) x) (h x) = 0 := fun x ↦
      formInner_zero_left' _
    simp only [h0, integral_zero] at h1
    exact h1.symm

/-- Gårding for harmonic forms: `∫ |∇h|² ≤ K ∫ |h|²`. -/
theorem harmFin_exists_bound_covNormSq (hμ : IsRiemannianVolume n M μ) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h ∈ harmonicForms (𝔼 n) M p,
      ∫ z, covNormSq h z ∂μ ≤ K * ∫ z, formInner (h z) (h z) ∂μ := by
  obtain ⟨K, hK0, hK⟩ := exists_garding hμ p
  refine ⟨K, hK0, fun h hh ↦ ?_⟩
  have := hK h hh.1
  rwa [harmFin_hodgeDirichlet_eq_zero hμ hh, zero_add] at this

/-- **Sequential compactness of harmonic forms in `L²`.** Every sequence of harmonic `p`-forms with
`∫ |h_k|² ≤ B` has an `L²`-Cauchy subsequence. -/
theorem harmFin_harmonic_cauchy_subseq (hμ : IsRiemannianVolume n M μ) {p : ℕ} {B : ℝ}
    (h : ℕ → Form (𝔼 n) M p) (hh : ∀ k, h k ∈ harmonicForms (𝔼 n) M p)
    (hb : ∀ k, ∫ z, formInner (h k z) (h k z) ∂μ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ z, formInner ((h (φ k) - h (φ l)) z) ((h (φ k) - h (φ l)) z) ∂μ < ε := by
  obtain ⟨P⟩ := exists_chartPOU (n := n) (M := M)
  obtain ⟨K, hK0, hK⟩ := harmFin_exists_bound_covNormSq hμ p
  refine harmFin_cauchy_subseq hμ P (B := max B (K * B)) h (fun k ↦ (hh k).1)
    (fun k ↦ (hb k).trans (le_max_left _ _)) (fun k ↦ ?_)
  exact ((hK _ (hh k)).trans (mul_le_mul_of_nonneg_left (hb k) hK0)).trans (le_max_right _ _)

/-- The harmonic `p`-forms with the `L²(μ)` inner product (type synonym). -/
def HarmL2 (n : ℕ) (M : Type w) [EMetricSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [MeasurableSpace M] (_μ : Measure M) (p : ℕ) : Type w :=
  harmonicForms (𝔼 n) M p

namespace HarmL2

variable {p : ℕ}

instance : AddCommGroup (HarmL2 n M μ p) := inferInstanceAs (AddCommGroup (harmonicForms _ _ _))

instance : Module ℝ (HarmL2 n M μ p) := inferInstanceAs (Module ℝ (harmonicForms _ _ _))

/-- Underlying form. -/
def toForm (a : HarmL2 n M μ p) : Form (𝔼 n) M p :=
  Subtype.val (p := (· ∈ harmonicForms (𝔼 n) M p)) a

theorem isSmoothForm_toForm (a : HarmL2 n M μ p) : IsSmoothForm a.toForm :=
  (Subtype.property (p := (· ∈ harmonicForms (𝔼 n) M p)) a).1

theorem toForm_add (a b : HarmL2 n M μ p) : (a + b).toForm = a.toForm + b.toForm := rfl

theorem toForm_sub (a b : HarmL2 n M μ p) : (a - b).toForm = a.toForm - b.toForm := rfl

theorem toForm_smul (c : ℝ) (a : HarmL2 n M μ p) : (c • a).toForm = c • a.toForm := rfl

theorem toForm_zero : (0 : HarmL2 n M μ p).toForm = 0 := rfl

theorem toForm_injective : Function.Injective (toForm (n := n) (M := M) (μ := μ) (p := p)) :=
  fun a b h ↦ show (a : harmonicForms (𝔼 n) M p) = b from Subtype.ext h

variable [Fact (IsRiemannianVolume n M μ)]

theorem integrable_inner (a b : HarmL2 n M μ p) :
    Integrable (fun z ↦ formInner (a.toForm z) (b.toForm z)) μ :=
  integrable_of_continuous_compact (Fact.out : IsRiemannianVolume n M μ)
    (continuous_formInner a.isSmoothForm_toForm b.isSmoothForm_toForm)

/-- The `L²` inner-product core. -/
@[instance_reducible]
def harmL2Core (p : ℕ) : InnerProductSpace.Core ℝ (HarmL2 n M μ p) where
  inner a b := ∫ z, formInner (a.toForm z) (b.toForm z) ∂μ
  conj_inner_symm a b := by
    simp only [conj_trivial]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ formInner_comm _ _)
  re_inner_nonneg a := by
    show 0 ≤ ∫ z, formInner (a.toForm z) (a.toForm z) ∂μ
    exact integral_nonneg fun z ↦ formInner_self_nonneg _
  add_left a b c := by
    show ∫ z, formInner ((a + b).toForm z) (c.toForm z) ∂μ = _
    simp only [toForm_add, Pi.add_apply, formInner_add_left]
    exact integral_add (integrable_inner a c) (integrable_inner b c)
  smul_left a b c := by
    show ∫ z, formInner ((c • a).toForm z) (b.toForm z) ∂μ = _
    simp only [toForm_smul, Pi.smul_apply, formInner_smul_left, conj_trivial]
    exact integral_const_mul _ _
  definite a ha := by
    have ha' : ∫ z, formInner (a.toForm z) (a.toForm z) ∂μ = 0 := ha
    have hz := eq_zero_of_integral_eq_zero_aux (Fact.out : IsRiemannianVolume n M μ)
      (continuous_formInner a.isSmoothForm_toForm a.isSmoothForm_toForm)
      (fun z ↦ formInner_self_nonneg _) ha'
    exact toForm_injective (funext fun z ↦ formInner_self_eq_zero.1 (hz z))

@[instance_reducible]
instance : NormedAddCommGroup (HarmL2 n M μ p) := (harmL2Core (n := n) (M := M) (μ := μ) p).toNormedAddCommGroup

instance : InnerProductSpace ℝ (HarmL2 n M μ p) :=
  InnerProductSpace.ofCore (harmL2Core (n := n) (M := M) (μ := μ) p).toCore

theorem inner_def (a b : HarmL2 n M μ p) :
    inner ℝ a b = ∫ z, formInner (a.toForm z) (b.toForm z) ∂μ := rfl

theorem norm_sq_sub (a b : HarmL2 n M μ p) :
    ‖a - b‖ ^ 2 = ∫ z, formInner ((a.toForm - b.toForm) z) ((a.toForm - b.toForm) z) ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_def, toForm_sub]

end HarmL2

end RicciGeometry
