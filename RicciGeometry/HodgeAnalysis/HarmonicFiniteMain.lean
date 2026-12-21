module

public import RicciGeometry.HodgeAnalysis.HarmonicFiniteNorm
public import RicciGeometry.Hodge.BettiBounds

/-!
# Harmonic forms on a closed manifold: finite dimension and `L²`-orthogonal projection

On a closed manifold with Riemannian volume `μ`:

* `harmFin_finiteDimensional`: `FiniteDimensional ℝ (harmonicForms (𝔼 n) M p)` (no regularity,
  no connectedness).  Riesz: if the `L²`-unit ball of `HarmL2` were not compact-like, Mathlib's
  `exists_seq_norm_le_one_le_norm_sub'` gives a bounded sequence with pairwise distances `≥ 1`,
  contradicting the `L²`-Cauchy subsequence of `harmFin_harmonic_cauchy_subseq`.
* `harmFin_exists_orthogonalProjection`: for every smooth `p`-form `φ` there is a harmonic `h`
  with `∫ ⟨φ - h, h'⟩ = 0` for all harmonic `h'` (Riesz representation on the finite-dimensional
  inner-product space `HarmL2`).
* `harmFin_bettiNumber_lt_aleph0`: under `HodgeRepresentativeInput` all Betti numbers are finite.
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

/-- `HarmL2` is finite-dimensional. -/
theorem harmFin_finiteDimensional_harmL2 (hμ : IsRiemannianVolume n M μ) (p : ℕ) :
    have : Fact (IsRiemannianVolume n M μ) := ⟨hμ⟩
    FiniteDimensional ℝ (HarmL2 n M μ p) := by
  have : Fact (IsRiemannianVolume n M μ) := ⟨hμ⟩
  by_contra hfin
  obtain ⟨f, hf1, hf2⟩ := exists_seq_norm_le_one_le_norm_sub' (𝕜 := ℝ) (E := HarmL2 n M μ p)
    (c := (3 / 2 : ℝ)) (R := 2) (by norm_num) (by norm_num) hfin
  have hb : ∀ k, ∫ z, formInner ((f k).toForm z) ((f k).toForm z) ∂μ ≤ 4 := fun k ↦ by
    have h := hf1 k
    have : ‖f k‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (f k)]
    rwa [← real_inner_self_eq_norm_sq] at this
  obtain ⟨φ, hφ, hC⟩ := harmFin_harmonic_cauchy_subseq hμ (B := 4) (fun k ↦ (f k).toForm)
    (fun k ↦ (f k).2) hb
  obtain ⟨N, hN⟩ := hC (1 / 2) (by norm_num)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have h1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have h2 := hf2 hne
  rw [← HarmL2.norm_sq_sub] at h1
  nlinarith [norm_nonneg (f (φ N) - f (φ (N + 1)))]

/-- **Finite dimensionality of harmonic forms.** On a closed manifold the space of harmonic
`p`-forms `ℋ^p` is finite-dimensional. -/
theorem harmFin_finiteDimensional (hμ : IsRiemannianVolume n M μ) (p : ℕ) :
    FiniteDimensional ℝ (harmonicForms (𝔼 n) M p) := by
  have := harmFin_finiteDimensional_harmL2 hμ p
  exact LinearEquiv.finiteDimensional
    (LinearEquiv.refl ℝ (HarmL2 n M μ p) : HarmL2 n M μ p ≃ₗ[ℝ] harmonicForms (𝔼 n) M p)

/-- The functional `h ↦ ∫ ⟨φ, h⟩` on `HarmL2`. -/
def harmFinFunctional (hμ : IsRiemannianVolume n M μ) {p : ℕ} (φ : Form (𝔼 n) M p)
    (hφ : IsSmoothForm φ) : HarmL2 n M μ p →ₗ[ℝ] ℝ where
  toFun h := ∫ z, formInner (φ z) (h.toForm z) ∂μ
  map_add' a b := by
    have ia := integrable_of_continuous_compact hμ (continuous_formInner hφ a.isSmoothForm_toForm)
    have ib := integrable_of_continuous_compact hμ (continuous_formInner hφ b.isSmoothForm_toForm)
    simp only [HarmL2.toForm_add, Pi.add_apply, formInner_add_right]
    exact integral_add ia ib
  map_smul' c a := by
    simp only [HarmL2.toForm_smul, Pi.smul_apply, formInner_smul_right, RingHom.id_apply,
      smul_eq_mul]
    exact integral_const_mul _ _

/-- **`L²`-orthogonal projection onto harmonic forms.** For every smooth `p`-form `φ` on a closed
manifold there is a harmonic form `h` with `∫ ⟨φ - h, h'⟩ dμ = 0` for every harmonic `h'`. -/
theorem harmFin_exists_orthogonalProjection (hμ : IsRiemannianVolume n M μ) {p : ℕ}
    (φ : Form (𝔼 n) M p) (hφ : IsSmoothForm φ) :
    ∃ h ∈ harmonicForms (𝔼 n) M p, ∀ h' ∈ harmonicForms (𝔼 n) M p,
      ∫ z, formInner ((φ - h) z) (h' z) ∂μ = 0 := by
  have : Fact (IsRiemannianVolume n M μ) := ⟨hμ⟩
  have := harmFin_finiteDimensional_harmL2 hμ p
  let ℓ := LinearMap.toContinuousLinearMap (harmFinFunctional hμ φ hφ)
  let h0 : HarmL2 n M μ p := (InnerProductSpace.toDual ℝ (HarmL2 n M μ p)).symm ℓ
  refine ⟨h0.toForm, (Subtype.property (p := (· ∈ harmonicForms (𝔼 n) M p)) h0), ?_⟩
  intro h' hh'
  let b : HarmL2 n M μ p := (⟨h', hh'⟩ : harmonicForms (𝔼 n) M p)
  have key : inner ℝ h0 b = ∫ z, formInner (φ z) (h' z) ∂μ :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := HarmL2 n M μ p) (x := b) (y := ℓ)
  rw [HarmL2.inner_def] at key
  have i1 := integrable_of_continuous_compact hμ (continuous_formInner hφ hh'.1)
  have i2 := integrable_of_continuous_compact hμ
    (continuous_formInner h0.isSmoothForm_toForm hh'.1)
  simp only [Pi.sub_apply, formInner_sub_left]
  rw [integral_sub i1 i2]
  have : ∫ z, formInner (h0.toForm z) (h' z) ∂μ = ∫ z, formInner (φ z) (h' z) ∂μ := key
  rw [this, sub_self]

/-- **Finiteness of all Betti numbers under `HodgeRepresentativeInput`** (via
`deRhamEquivHarmonic` and `harmFin_finiteDimensional`; unconditional finiteness is separate). -/
theorem harmFin_bettiNumber_lt_aleph0 [ConnectedSpace M]
    (hH : HodgeRepresentativeInput n M) (p : ℕ) :
    bettiNumber (𝔼 n) M p < Cardinal.aleph0 := by
  cases p with
  | zero => exact lt_of_le_of_lt bettiNumber_zero_le_one Cardinal.one_lt_aleph0
  | succ q =>
    obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
    have := harmFin_finiteDimensional hμ (q + 1)
    show Module.rank ℝ ↥(deRhamSucc (𝔼 n) M q) < _
    rw [← (deRhamEquivHarmonic hH q).rank_eq]
    exact Module.rank_lt_aleph0 _ _

end RicciGeometry
