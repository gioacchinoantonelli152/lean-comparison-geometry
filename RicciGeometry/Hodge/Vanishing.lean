module

public import RicciGeometry.Hodge.Harmonic
public import RicciGeometry.Hodge.ParallelForms
public import RicciGeometry.Hodge.VanishingAux

/-!
# Vanishing theorems and Betti number bounds

Lecture notes, Section 5.  Let `M` be closed and connected, modelled on `𝔼 n`.
Everything that uses the Hodge theorem takes `hH : HodgeRepresentativeInput n M` (conditional).

* `deRham_subsingleton_of_weitz_pos` (Thm 5.5, first part): `⟨R_p a, a⟩ > 0` for nonzero `a`
  gives `H^p_dR = 0`.
* `deRham_one_subsingleton_of_ricci_pos` (Thm 5.3 (a)): `Ric > 0` gives `H^1_dR = 0`.
* `deRham_subsingleton_of_const_sect_pos` (Thm 5.5, second part): `sect ≡ k > 0` gives
  `H^α_dR = 0` for `1 ≤ α ≤ n - 1`.
* `bettiNumber_succ_le_choose_of_weitz_nonneg` (Ex 5.12, inequality) and
  `bettiNumber_one_le_of_ricciGE` (Thm 5.3 (b)): harmonic forms are parallel.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory Module exteriorPower
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume RicciGE)

universe u

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- On a connected nonempty manifold the space of parallel `p`-forms has rank at most
`(n choose p)`, `n = dim E`. -/
theorem rank_parallelForms_le' [ConnectedSpace M] (p : ℕ) :
    Module.rank ℝ ↥(parallelForms E M p) ≤ (Nat.choose (Module.finrank ℝ E) p : Cardinal) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hinj : Function.Injective ((formToVecₗ (E := E) (M := M) (p := p) (x := x)).comp
      (parallelEval (E := E) (M := M) (p := p) x)) :=
    formToVec_injective.comp (parallelEval_injective x)
  have hfin : Module.Finite ℝ (⋀[ℝ]^p (TangentSpace 𝓘(ℝ, E) x)) := inferInstance
  have hA : Module.Finite ℝ ↥(parallelForms E M p) := Module.Finite.of_injective _ hinj
  rw [← Module.finrank_eq_rank]
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [exteriorPower.finrank_eq] at h
  exact_mod_cast h

end Generic

section Closed

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [CompactSpace M] [ConnectedSpace M]

/-- On a closed connected manifold, if `⟨R_p a, a⟩ ≥ 0` for every `p`-covector, harmonic `p`-forms
are parallel (integrated Bochner formula). -/
theorem harmonicForms_le_parallelForms (p : ℕ)
    (hR : ∀ (x : M) (a : FormAt (𝔼 n) p x), 0 ≤ formInner (weitz p a) a) :
    harmonicForms (𝔼 n) M p ≤ parallelForms (𝔼 n) M p := by
  intro om hom
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  have h := bochner_forms_nonneg hμ om hom.1 hom.2 fun x ↦ hR x (om x)
  exact ⟨hom.1, fun x v ↦ formCov_eq_zero_of_covNormSq_eq_zero om x (h x).1 v⟩

/-- **Thm 5.5 (first part)** (conditional on the Hodge input): if `⟨R_{p+1} a, a⟩ > 0` for every
nonzero `(p+1)`-covector `a`, then `H^{p+1}_dR(M) = 0`. -/
theorem deRham_subsingleton_of_weitz_pos (hH : HodgeRepresentativeInput n M) (p : ℕ)
    (hpos : ∀ (x : M) (a : FormAt (𝔼 n) (p + 1) x), a ≠ 0 → 0 < formInner (weitz (p + 1) a) a) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M p), c₁ = c₂ := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  have hz : ∀ c : ↥(deRhamSucc (𝔼 n) M p), c = 0 := by
    intro c
    obtain ⟨h, rfl⟩ := (deRhamEquivHarmonic hH p).surjective c
    have h0 : h = 0 := Subtype.ext (bochner_forms_pos hμ h.1 h.2.1 h.2.2 hpos)
    rw [h0]; exact LinearEquiv.map_zero _
  intro c₁ c₂
  rw [hz c₁, hz c₂]

/-- **Thm 5.3 (a)** (conditional on the Hodge input): `Ric > 0` (pointwise `0 < Ric(v,v)` for
`v ≠ 0`) implies `H^1_dR(M) = 0`. -/
theorem deRham_one_subsingleton_of_ricci_pos (hH : HodgeRepresentativeInput n M)
    (hRic : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), v ≠ 0 →
      0 < (IntermediateCurvature.curvTensor (E := 𝔼 n) x).ricci v v) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M 0), c₁ = c₂ :=
  deRham_subsingleton_of_weitz_pos hH 0 fun x a ha ↦ formInner_weitz_one_pos hRic x a ha

/-- **Thm 5.5 (second part)** (conditional on the Hodge input): if the sectional curvature is the
constant `k > 0` then `H^α_dR(M) = 0` for `1 ≤ α ≤ n - 1` (`α = p + 1`). -/
theorem deRham_subsingleton_of_const_sect_pos (hH : HodgeRepresentativeInput n M) {k : ℝ}
    (hk0 : 0 < k)
    (hk : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x), ‖v‖ = 1 → ‖w‖ = 1 →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w = 0 → sect x v w = k)
    (p : ℕ) (hp : p + 1 ≤ n - 1) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M p), c₁ = c₂ := by
  refine deRham_subsingleton_of_weitz_pos hH p fun x a ha ↦ ?_
  rw [formInner_weitz_const_curv k hk x (p + 1) a]
  have h1 : 0 < formInner a a :=
    lt_of_le_of_ne (formInner_self_nonneg a) fun h ↦ ha (formInner_self_eq_zero.1 h.symm)
  have h2 : (0 : ℝ) < (n : ℝ) - ((p + 1 : ℕ) : ℝ) := by
    have : p + 1 < n := by omega
    have : ((p + 1 : ℕ) : ℝ) < n := by exact_mod_cast this
    linarith
  have h3 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  exact mul_pos (mul_pos (mul_pos hk0 h3) h2) h1

/-- **Ex 5.12, inequality** (conditional on the Hodge input): if `⟨R_{p+1} a, a⟩ ≥ 0` for every
`(p+1)`-covector, then `b_{p+1}(M) ≤ (n choose p+1)`. -/
theorem bettiNumber_succ_le_choose_of_weitz_nonneg (hH : HodgeRepresentativeInput n M) (p : ℕ)
    (hR : ∀ (x : M) (a : FormAt (𝔼 n) (p + 1) x), 0 ≤ formInner (weitz (p + 1) a) a) :
    bettiNumber (𝔼 n) M (p + 1) ≤ (Nat.choose n (p + 1) : Cardinal) := by
  show Module.rank ℝ ↥(deRhamSucc (𝔼 n) M p) ≤ _
  calc Module.rank ℝ ↥(deRhamSucc (𝔼 n) M p)
      = Module.rank ℝ ↥(harmonicForms (𝔼 n) M (p + 1)) := (deRhamEquivHarmonic hH p).rank_eq.symm
    _ ≤ Module.rank ℝ ↥(parallelForms (𝔼 n) M (p + 1)) :=
        Submodule.rank_mono (harmonicForms_le_parallelForms (p + 1) hR)
    _ ≤ _ := by simpa using rank_parallelForms_le' (E := 𝔼 n) (M := M) (p + 1)

/-- **Thm 5.3 (b)** (conditional on the Hodge input): `Ric ≥ 0` implies `b_1(M) ≤ n`
(`M` closed and connected). -/
theorem bettiNumber_one_le_of_ricciGE (hH : HodgeRepresentativeInput n M)
    (hRic : RicciGE n M 0) : bettiNumber (𝔼 n) M 1 ≤ (n : Cardinal) := by
  have := bettiNumber_succ_le_choose_of_weitz_nonneg hH 0 fun x a ↦
    formInner_weitz_one_nonneg hRic x a
  rwa [Nat.choose_one_right] at this

end Closed

end RicciGeometry
