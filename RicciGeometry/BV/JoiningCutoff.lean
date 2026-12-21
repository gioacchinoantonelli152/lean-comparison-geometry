module

public import RicciGeometry.BV.Lsc
public import RicciGeometry.Analysis.SobolevDensity

/-!
# Lipschitz cutoffs and converging approximants

* `exists_lipschitz_cutoff`: for `K` compact `⊆ U` open there is a Lipschitz `φ : M → [0, 1]` with `φ = 1` on
  a neighbourhood of `K` and `tsupport φ` compact `⊆ U` (no completeness of `M`);
* `exists_isLipApprox_tendsto`: if `|Df|(A) < ∞` there is an admissible approximating sequence for `|Df|(A)`
  whose energies *converge* to `|Df|(A)` (diagonal argument over a compact exhaustion of `A`).

Reading: `M` is connected (stated explicitly), as in `BV/Lsc.lean`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

include n in
variable (n) in
/-- **Lipschitz cutoff**: for `K` compact `⊆ U` open there is a Lipschitz `φ : M → [0, 1]`, equal to `1`
on a neighbourhood of `K`, with `tsupport φ` compact and contained in `U`. -/
theorem exists_lipschitz_cutoff {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (φ : M → ℝ) (L : ℝ≥0), LipschitzWith L φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ K, φ x = 1) ∧ IsCompact (tsupport φ) ∧ tsupport φ ⊆ U := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨S, hS, hKS, hSU⟩ := exists_compact_between hK hU hKU
  obtain ⟨ψ, h1, h0, hI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, 𝔼 n))
    (n := ⊤) hK.isClosed hKS
  have hsub : tsupport ψ ⊆ S := by
    refine closure_minimal (fun x hx ↦ ?_) hS.isClosed
    by_contra hxS
    exact hx (h0 x hxS)
  have hc : HasCompactSupport ψ := (hS.of_isClosed_subset isClosed_closure hsub)
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_contMDiff (n := n) ψ.contMDiff hc
  exact ⟨ψ, L, hL, hI, h1, hc, hsub.trans hSU⟩

variable {A : Set M} {f : M → ℝ}

/-- **Converging approximants**: if `|Df|(A) < ∞` there is an admissible sequence whose energies converge
to `|Df|(A)`. -/
theorem exists_isLipApprox_tendsto (hA : IsOpen A) (hfin : tvOpen n μ f A < ⊤) :
    ∃ u : ℕ → M → ℝ, IsLipApprox μ f A u ∧
      Tendsto (fun k ↦ ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) atTop
        (𝓝 (tvOpen n μ f A)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  obtain ⟨K, hK, hKmono, hKex⟩ := exists_compact_exhaustion hA
  set T := tvOpen n μ f A with hT
  have hpos : ∀ j : ℕ, (0 : ℝ≥0∞) < (j : ℝ≥0∞)⁻¹ := fun j ↦ ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j)
  have step : ∀ j : ℕ, ∃ g : M → ℝ, LocallyLipschitzOn A g ∧
      T ≤ (∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) g x‖ ∂μ) + (j : ℝ≥0∞)⁻¹ ∧
      (∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) g x‖ ∂μ) < T + (j : ℝ≥0∞)⁻¹ ∧
      ∫⁻ x in K j, ‖g x - f x‖ₑ ∂μ < (j : ℝ≥0∞)⁻¹ := by
    intro j
    obtain ⟨u, hu, hut⟩ := exists_isLipApprox_lt (n := n) (ENNReal.lt_add_right hfin.ne (hpos j).ne')
    have hlim := tvOpen_le_of_isLipApprox (n := n) hu
    have h1 : ∀ᶠ k in atTop, ∫⁻ x in K j, ‖u k x - f x‖ₑ ∂μ < (j : ℝ≥0∞)⁻¹ :=
      (hu.2 (K j) (hK j).2 (hK j).1).eventually (gt_mem_nhds (hpos j))
    have h2 : ∀ᶠ k in atTop, T ≤ (∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) +
        (j : ℝ≥0∞)⁻¹ := by
      by_cases hδT : (j : ℝ≥0∞)⁻¹ ≤ T
      · by_cases hT0 : T = 0
        · rw [hT0] at hδT ⊢
          exact Eventually.of_forall fun _ ↦ bot_le
        have hlt : T - (j : ℝ≥0∞)⁻¹ < T := ENNReal.sub_lt_self hfin.ne hT0 (hpos j).ne'
        filter_upwards [eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt hlim) (by isBoundedDefault)]
          with k hk
        exact tsub_le_iff_right.1 hk.le
      · exact Eventually.of_forall fun k ↦ (not_le.1 hδT).le.trans le_add_self
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact ⟨u k, hu.1 k, hk2, hut k, hk1⟩
  choose g hgL hgT hgU hgK using step
  have happrox : IsLipApprox μ f A g := by
    refine ⟨hgL, fun C hCA hC ↦ ?_⟩
    obtain ⟨j0, hj0⟩ := hKex C hCA hC
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop j0] with j hj
    exact (lintegral_mono_set (hj0.trans (hKmono hj))).trans (hgK j).le
  refine ⟨g, happrox, ?_⟩
  have hδ := ENNReal.tendsto_inv_nat_nhds_zero
  have hup : Tendsto (fun j : ℕ ↦ T + (j : ℝ≥0∞)⁻¹) atTop (𝓝 T) := by
    simpa using (tendsto_const_nhds (x := T)).add hδ
  have hlo : Tendsto (fun j : ℕ ↦ T - (j : ℝ≥0∞)⁻¹) atTop (𝓝 T) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := T)) hδ (Or.inl hfin.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun j ↦ ?_) fun j ↦ (hgU j).le
  exact tsub_le_iff_right.2 (hgT j)

end RicciGeometry
