module

public import RicciGeometry.HodgeAnalysis.LocalRegForm
public import RicciGeometry.HodgeAnalysis.GlobalRegSub
public import RicciGeometry.HodgeAnalysis.WeitzSmooth
public import RicciGeometry.HodgeAnalysis.Assembly
public import RicciGeometry.HodgeAnalysis.HarmonicFiniteMain
public import RicciGeometry.Hodge.Vanishing
public import RicciGeometry.Hodge.BettiBounds
public import RicciGeometry.Hodge.PetersenWinkStarVanishing

/-!
# The Hodge theorem on closed manifolds and the unconditional vanishing theorems

* `hodgeRegularity_holds`: the regularity interface `HodgeRegularity` holds for the Riemannian
  volume of a closed manifold. Chart-local regularity is `localReg_subseq`, the gluing is
  `localRegConclusion_of_subseq` and `hodgeRegularity_of_local`, and the Weitzenböck coefficient
  is smooth by `contDiffOn_chartCoefr`.
* `hodgeRepresentativeInput_holds`: on a closed connected manifold every closed smooth form is
  harmonic plus exact. This discharges the named input `HodgeRepresentativeInput`.
* Unconditional forms of Thm 5.3 (de Rham form), Thm 5.5 (both parts), Ex 5.12 (inequality),
  Cor 5.13 (inequality and `b₁ = n` under equality), Thm 5.11, the Hodge isomorphism
  `H^{p+1}_dR ≅ ℋ^{p+1}`, and finiteness of all Betti numbers.

The conditional versions remain; each theorem here applies one of them to
`hodgeRepresentativeInput_holds`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [CompactSpace M]

/-- **Elliptic regularity for the Hodge Dirichlet form** on a closed manifold with its Riemannian
volume: the interface `HodgeRegularity` holds. -/
theorem hodgeRegularity_holds [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) : HodgeRegularity n μ :=
  hodgeRegularity_of_local hμ (localRegConclusion_of_subseq hμ
    (localReg_subseq hμ (fun x₀ _ J K ↦ contDiffOn_chartCoefr (x₀ := x₀) J K)))

variable [ConnectedSpace M]

/-- **Hodge theorem (representatives)**: on a closed connected Riemannian manifold every closed
smooth `(p+1)`-form is the sum of a smooth harmonic form and an exact smooth form. -/
theorem hodgeRepresentativeInput_holds : HodgeRepresentativeInput n M := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  exact hodgeRepresentativeInput_of_regularity hμ (hodgeRegularity_holds hμ)

/-- **Hodge isomorphism** `H^{p+1}_dR(M) ≅ ℋ^{p+1}(M)` on a closed connected manifold. -/
theorem deRham_harmonic_equiv_nonempty (p : ℕ) :
    Nonempty (↥(deRhamSucc (𝔼 n) M p) ≃ₗ[ℝ] ↥(harmonicForms (𝔼 n) M (p + 1))) :=
  ⟨(deRhamEquivHarmonic hodgeRepresentativeInput_holds p).symm⟩

/-- All Betti numbers of a closed connected manifold are finite. -/
theorem bettiNumber_lt_aleph0 (p : ℕ) : bettiNumber (𝔼 n) M p < Cardinal.aleph0 := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  exact harmFin_bettiNumber_lt_aleph0 hodgeRepresentativeInput_holds p

/-- **Theorem 5.3 (a)**, de Rham form: `Ric > 0` on a closed connected manifold gives
`H¹_dR(M) = 0`. -/
theorem theorem_5_3_a_deRham
    (hRic : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x), v ≠ 0 →
      0 < (curvTensor (E := 𝔼 n) x).ricci v v) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M 0), c₁ = c₂ :=
  deRham_one_subsingleton_of_ricci_pos hodgeRepresentativeInput_holds hRic

/-- **Theorem 5.3 (b)**, de Rham form: `Ric ≥ 0` on a closed connected manifold gives `b₁ ≤ n`. -/
theorem theorem_5_3_b_deRham (hRic : RicciGE n M 0) : bettiNumber (𝔼 n) M 1 ≤ (n : Cardinal) :=
  bettiNumber_one_le_of_ricciGE hodgeRepresentativeInput_holds hRic

/-- **Theorem 5.5 (first part)**: if `⟨R_{p+1} a, a⟩ > 0` for every nonzero `(p+1)`-covector, then
`H^{p+1}_dR(M) = 0`. -/
theorem theorem_5_5_deRham (p : ℕ)
    (hpos : ∀ (x : M) (a : FormAt (𝔼 n) (p + 1) x), a ≠ 0 → 0 < formInner (weitz (p + 1) a) a) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M p), c₁ = c₂ :=
  deRham_subsingleton_of_weitz_pos hodgeRepresentativeInput_holds p hpos

/-- **Theorem 5.5 (second part)**: constant sectional curvature `k > 0` gives `H^α_dR(M) = 0` for
`1 ≤ α ≤ n - 1` (`α = p + 1`). -/
theorem theorem_5_5_constSect {k : ℝ} (hk0 : 0 < k)
    (hk : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x), ‖v‖ = 1 → ‖w‖ = 1 →
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w = 0 → sect x v w = k)
    (p : ℕ) (hp : p + 1 ≤ n - 1) :
    ∀ c₁ c₂ : ↥(deRhamSucc (𝔼 n) M p), c₁ = c₂ :=
  deRham_subsingleton_of_const_sect_pos hodgeRepresentativeInput_holds hk0 hk p hp

/-- **Exercise 5.12 (inequality)**: `⟨R_{p+1} a, a⟩ ≥ 0` gives `b_{p+1}(M) ≤ (n choose p+1)`. -/
theorem exercise_5_12_deRham (p : ℕ)
    (hR : ∀ (x : M) (a : FormAt (𝔼 n) (p + 1) x), 0 ≤ formInner (weitz (p + 1) a) a) :
    bettiNumber (𝔼 n) M (p + 1) ≤ (Nat.choose n (p + 1) : Cardinal) :=
  bettiNumber_succ_le_choose_of_weitz_nonneg hodgeRepresentativeInput_holds p hR

/-- **Corollary 5.13 (inequality)**: `⟨R_p a, a⟩ ≥ 0` for `1 ≤ p ≤ n - 1` gives
`Σ_{p=0}^n b_p(M) ≤ 2ⁿ`. -/
theorem corollary_5_13_deRham
    (hR : ∀ p : ℕ, 1 ≤ p → p ≤ n - 1 →
      ∀ (x : M) (a : FormAt (𝔼 n) p x), 0 ≤ formInner (weitz p a) a) :
    ∑ p ∈ Finset.range (n + 1), bettiNumber (𝔼 n) M p ≤ 2 ^ n :=
  sum_bettiNumber_le_two_pow hodgeRepresentativeInput_holds hR

/-- **Corollary 5.13 (equality case)**: under the same hypotheses, `Σ b_p = 2ⁿ` forces `b₁ = n`. -/
theorem corollary_5_13_eq_deRham
    (hR : ∀ p : ℕ, 1 ≤ p → p ≤ n - 1 →
      ∀ (x : M) (a : FormAt (𝔼 n) p x), 0 ≤ formInner (weitz p a) a)
    (hsum : ∑ p ∈ Finset.range (n + 1), bettiNumber (𝔼 n) M p = 2 ^ n) :
    bettiNumber (𝔼 n) M 1 = n :=
  bettiNumber_one_eq_of_sum_eq hodgeRepresentativeInput_holds hR hsum

/-- **Theorem 5.11 (Petersen–Wink)**, printed range `1 ≤ p ≤ ⌊n/2⌋`: if at every point the sum of
the `n - p` smallest eigenvalues of the curvature operator is positive, then
`b_p(M) = b_{n-p}(M) = 0`. -/
theorem theorem_5_11_deRham {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n / 2)
    (hev : ∀ x : M, EigenvalueSumPos (curvTensor (E := 𝔼 n) x) (n - p)) :
    bettiNumber (𝔼 n) M p = 0 ∧ bettiNumber (𝔼 n) M (n - p) = 0 :=
  theorem_5_11_printed hodgeRepresentativeInput_holds hp hpn hev

end RicciGeometry
