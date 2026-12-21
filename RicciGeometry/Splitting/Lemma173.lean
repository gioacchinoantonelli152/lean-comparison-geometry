module

public import RicciGeometry.Splitting.Lemma173Connected
public import RicciGeometry.Splitting.Lemma172

/-!
# Lemma 17.3

Lecture notes, Lemma 17.3 (p. 108): *For every `ε > 0` there is `δ > 0` such that the following
holds under the assumptions of Theorem 17.1 (`Ric ≥ -(n - 1)`, `u` a `(k, δ)`-splitting map on
`B_16(p)`). If `x ∈ B_2(p)` and `v ∈ ℝᵏ` satisfy `|v - u(x)| ≤ 4`, then there exists
`y ∈ B_8(p)` such that `||u(x) - u(y)| - d(x, y)| ≤ ε` and `|u(y) - v| ≤ ε`.*

Formal reading: `δ = δ(n, ε)`
uniform in `k` (every `k`; `k > n` vacuous by the rank lemma), `M` complete and not necessarily
connected, every `n`; `|·|` on `ℝᵏ` the Euclidean norm of `𝔼 k`; `y ∈ eball p 8`.

Route (M-level): gradient flow of `a · u`, see
`exists_point_of_isSplittingMap_connected`. Colding's Lemma 17.4 (Liouville measure on the unit
sphere bundle) is not used.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclidean173 (n : ℕ) :
    LocallyConnectedSpace (𝔼 n) := inferInstance

universe u

/-- **Lemma 17.3**, lecture notes p. 108. -/
theorem lemma_17_3 (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
        [CompleteSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-((n : ℝ) - 1)) →
        ∀ (k : ℕ) (p : M) (u : Fin k → M → ℝ), IsSplittingMap n μ k δ 16 p u →
        ∀ x ∈ eball p (ENNReal.ofReal 2), ∀ v : 𝔼 k,
          ‖v - WithLp.toLp 2 (fun i ↦ u i x)‖ ≤ 4 →
          ∃ y ∈ eball p (ENNReal.ofReal 8),
            |‖(WithLp.toLp 2 (fun i ↦ u i x) : 𝔼 k) - WithLp.toLp 2 (fun i ↦ u i y)‖ -
              (edist x y).toReal| ≤ ε ∧
            ‖(WithLp.toLp 2 (fun i ↦ u i y) : 𝔼 k) - v‖ ≤ ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: `B_16(p) = {p}` carries no splitting map with `k ≥ 1` (rank lemma); `k = 0`
    -- gives `v = u(x)`.
    refine ⟨1 / 2, by norm_num, fun M _ _ _ _ _ _ _ _ _ μ hμ _ k p u hu x hx v hv ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨x, ?_, ?_, ?_⟩
      · exact eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num)) hx
      · simp [hε.le]
      · have : (WithLp.toLp 2 (fun i ↦ u i x) : 𝔼 0) - v = 0 := Subsingleton.elim _ _
        rw [this, norm_zero]; exact hε.le
    · exact (not_isSplittingMap_of_lt_of_isRiemannianVolume hμ (n := 0) hk (by norm_num)
        (by norm_num) p u hu).elim
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨δ, hδ0, -, hδn, j, r, hr0, hr4, hjr, hk⟩ :=
    exists_params_17_2 m
      (add_nonneg (pythConst_nonneg m) (by positivity) : (0 : ℝ) ≤ pythConst m + 2 * (m + 1))
      (by norm_num : (0 : ℝ) < 7) hε
  refine ⟨δ, hδ0, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic k p u hu x hx v hv ↦ ?_⟩
  have hkn : k ≤ m + 1 := by
    by_contra hcon
    exact not_isSplittingMap_of_lt_of_isRiemannianVolume hμ (by omega) hδn (by norm_num) p u hu
  obtain ⟨hAV, hψ, hη'⟩ := hk k hkn
  by_cases hv0 : v = WithLp.toLp 2 (fun i ↦ u i x)
  · refine ⟨x, eball_subset_eball (ENNReal.ofReal_le_ofReal (by norm_num)) hx, ?_, ?_⟩
    · simp [hε.le]
    · rw [hv0, sub_self, norm_zero]; exact hε.le
  set C := componentOpens (𝔼 (m + 1)) p with hCdef
  have hμC : IsRiemannianVolume (m + 1) C (μ.comap Subtype.val) :=
    isRiemannianVolume_comap C hμ
  have hRicC : RicciGE (m + 1) C (m * (-1)) := by
    have := ricciGE_restrict C hRic
    convert this using 1
    push_cast; ring
  obtain ⟨hxC, hxB⟩ := exists_mem_eball_component (n := m + 1) hx
  obtain ⟨yC, hyB, h1, h2⟩ := exists_point_of_isSplittingMap_connected hμC hRicC hkn hδ0
    hu.component hr0 hr4 hjr hAV hψ hxB hv0 hv
  refine ⟨yC, hyB, h1.trans hη', h2.trans hη'⟩

end RicciGeometry
