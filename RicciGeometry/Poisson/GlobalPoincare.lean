module

public import RicciGeometry.Analysis.PoincareTwo
public import RicciGeometry.Spectral.RicciBoundCompact

/-!
# A global `L²` Poincaré inequality on a closed connected manifold

On a closed connected Riemannian manifold `M` with its Riemannian
volume, there is `C ≥ 0` with `∫ u² ≤ C ∫ |∇u|²` for every smooth `u` with `∫ u = 0`.

Proof: `M` is compact, hence complete, with a lower Ricci bound
(`exists_ricciGE_of_compact`); every ball of radius larger than the (finite) extended diameter
is `M`, so the ball Poincaré inequality `lintegral_sq_le_of_integral_eq_zero` is global.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- On a compact connected `M`, some real `R > 0` has `eball p (ofReal R) = univ` (and the same
for `2R`). -/
lemma exists_eball_eq_univ (p : M) :
    ∃ R : ℝ, 0 < R ∧ eball p (ENNReal.ofReal R) = univ ∧
      eball p (ENNReal.ofReal (2 * R)) = univ := by
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := M))
    (continuous_const.edist continuous_id : Continuous fun x : M ↦ edist p x).continuousOn
  have hq' : edist p q ≠ ⊤ := edist_ne_top_of_connectedSpace p q
  have hlt : ∀ x : M, edist p x < ENNReal.ofReal ((edist p q).toReal + 1) := fun x ↦ by
    calc edist p x ≤ edist p q := hq (mem_univ x)
      _ = ENNReal.ofReal (edist p q).toReal := (ENNReal.ofReal_toReal hq').symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hR : 0 < (edist p q).toReal + 1 := by positivity
  refine ⟨(edist p q).toReal + 1, hR, ?_, ?_⟩
  · exact eq_univ_of_forall fun x ↦ mem_eball'.2 (hlt x)
  · refine eq_univ_of_forall fun x ↦ mem_eball'.2 ((hlt x).trans_le ?_)
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Global `L²` Poincaré inequality on a closed connected manifold.** -/
theorem exists_global_poincare (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → ℝ, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u → ∫ x, u x ∂μ = 0 →
      ∫ x, u x ^ 2 ∂μ ≤ C * ∫ x, ‖rgrad (E := 𝔼 n) u x‖ ^ 2 ∂μ := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p⟩⟩
  · exact ⟨0, le_rfl, fun u _ _ ↦ by
    rw [Subsingleton.elim μ 0]; simp⟩
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  obtain ⟨κ, hκ, hRic⟩ := exists_ricciGE_of_compact (n := n) (M := M) hn
  obtain ⟨R, hR, hB1, hB2⟩ := exists_eball_eq_univ (M := M) p
  have hRic' : RicciGE n M (((n : ℝ) - 1) * (-κ)) := by
    have e : ((n : ℝ) - 1) * (-κ) = -(((n : ℝ) - 1) * κ) := by ring
    rwa [e]
  refine ⟨2 * segConst (n - 1) ((-κ) * R ^ 2) * R ^ 2, ?_, fun u hu h0 ↦ ?_⟩
  · have := segConst_pos (n - 1) ((-κ) * R ^ 2)
    positivity
  have key := lintegral_sq_le_of_integral_eq_zero hn (neg_nonpos.2 hκ) hRic' hμ hu p hR
    (by rw [hB1, Measure.restrict_univ]; exact h0)
  rw [hB1, hB2, Measure.restrict_univ] at key
  have huc : Continuous u := hu.continuous
  have hg := continuous_norm_rgrad (n := n) (M := M) hu
  have i1 : Integrable (fun x ↦ u x ^ 2) μ :=
    (huc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun x ↦ ‖rgrad (E := 𝔼 n) u x‖ ^ 2) μ :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal i2 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by
      have := segConst_pos (n - 1) ((-κ) * R ^ 2)
      positivity)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by
      have := segConst_pos (n - 1) ((-κ) * R ^ 2)
      positivity) (integral_nonneg fun _ ↦ sq_nonneg _))).1 key

end RicciGeometry
