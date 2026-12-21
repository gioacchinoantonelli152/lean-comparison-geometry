module

public import RicciGeometry.BV.CompactnessLocal
public import RicciGeometry.BV.Lsc

/-!
# Compactness of `BV` sequences and of sets of finite perimeter

Lecture notes, "Further properties and
exercises" (p. 35), item (2).

* `exists_strictMono_ae_tendsto_local`: local core. Locally integrable `f k` with locally uniformly bounded
  `L¹` norms and locally uniformly bounded total variation on relatively compact open sets have a subsequence
  converging in `L¹_loc` (and almost everywhere) to a locally integrable, strongly measurable `g`.
  Proof: a diagonal subsequence of the local Cauchy subsequences on a compact exhaustion, thinned so that
  the `L¹(K j)` oscillation along the `k`-th term is `≤ 2⁻ᵏ`, then the Riesz–Fischer argument of Mathlib on
  every `K j`.
* `exists_strictMono_lintegral_tendsto_local`: the same without the almost everywhere conclusion.
* `exists_bv_subseq_tendsto_of_lintegral_add_tvOpen_le` (function version) and
  `exists_subseq_tendsto_of_measure_add_perimeter_le` (Further property (2)).

The connectedness of `M` is assumed (the author's convention), as in every BV entry. The bound on the
measures `m(E_k)` is only used to get a limit of finite (not merely locally finite) perimeter (Fatou).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

/-- **Local compactness, core** (K5): a subsequence converging in `L¹_loc` and almost everywhere to a
strongly measurable locally integrable limit. -/
theorem exists_strictMono_ae_tendsto_local (hμ : IsRiemannianVolume n M μ)
    {f : ℕ → M → ℝ} (hf : ∀ k, LocallyIntegrable (f k) μ)
    (hL1 : ∀ K : Set M, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k, ∫⁻ x in K, ‖f k x‖ₑ ∂μ ≤ C)
    (hTV : ∀ A : Set M, IsOpen A → IsCompact (closure A) →
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k, tvOpen n μ (f k) A ≤ C) :
    ∃ g : M → ℝ, StronglyMeasurable g ∧ LocallyIntegrable g μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ K : Set M, IsCompact K →
        Tendsto (fun k ↦ ∫⁻ x in K, ‖f (φ k) x - g x‖ₑ ∂μ) atTop (𝓝 0)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  obtain ⟨K, hK, hKmono, hKex⟩ := exists_compact_exhaustion (M := M) (A := univ) isOpen_univ
  -- diagonal subsequence, Cauchy on every `K j`
  let Q : ℕ → (ℕ → ℕ) → Prop := fun j σ ↦ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N,
    ∫⁻ x in K j, ‖f (σ a) x - f (σ b) x‖ₑ ∂μ < ε
  have hmono : ∀ j σ τ, Q j σ → StrictMono τ → Q j (σ ∘ τ) := by
    intro j σ τ hQ hτ ε hε
    obtain ⟨N, hN⟩ := hQ ε hε
    exact ⟨N, fun a ha b hb ↦ hN _ (ha.trans (hτ.id_le a)) _ (hb.trans (hτ.id_le b))⟩
  have hstep : ∀ j ψ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Q j (ψ ∘ σ) := by
    intro j ψ
    obtain ⟨σ, hσ, h⟩ := exists_strictMono_lintegral_cauchy_local (n := n) (μ := μ) hμ
      (f := fun k ↦ f (ψ k)) (fun k ↦ hf _)
      (fun C hC ↦ by
        obtain ⟨c, hc, hb⟩ := hL1 C hC
        exact ⟨c, hc, fun k ↦ hb _⟩)
      (fun A hA hcl ↦ by
        obtain ⟨c, hc, hb⟩ := hTV A hA hcl
        exact ⟨c, hc, fun k ↦ hb _⟩) (hK j).1
    exact ⟨σ, hσ, h⟩
  obtain ⟨φ0, hφ0, hQ⟩ := KolmogorovRiesz.exists_diag_subseq Q hmono hstep
  have hP : ∀ j, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N,
      ∫⁻ x in K j, ‖f (φ0 a) x - f (φ0 b) x‖ₑ ∂μ < ε := by
    intro j ε hε
    obtain ⟨N, hN⟩ := hQ j ε hε
    refine ⟨N + j, fun a ha b hb ↦ ?_⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + j := ⟨a - j, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + j := ⟨b - j, by omega⟩
    exact hN a' (by omega) b' (by omega)
  -- thinning: oscillation on `K j` along the `k`-th term is `< 2⁻ᵏ`
  choose m hm using fun j : ℕ ↦ hP j ((2 : ℝ≥0∞)⁻¹ ^ j) (ENNReal.pow_pos (by simp) j)
  let m' : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range (k + 1), m i + k
  have hm'mono : StrictMono m' := strictMono_nat_of_lt_succ fun k ↦ by
    simp only [m']
    rw [Finset.sum_range_succ _ (k + 1)]
    omega
  have hm'ge : ∀ k, m k ≤ m' k := fun k ↦ by
    have := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_self k))
    exact Nat.le_add_right_of_le this
  set ψ : ℕ → ℕ := φ0 ∘ m' with hψdef
  have hψ : StrictMono ψ := hφ0.comp hm'mono
  have hfast : ∀ j N a b : ℕ, N ≤ a → N ≤ b →
      ∫⁻ x in K j, ‖f (ψ (a + j)) x - f (ψ (b + j)) x‖ₑ ∂μ < (2 : ℝ≥0∞)⁻¹ ^ N := by
    intro j N a b ha hb
    have h1 : m (N + j) ≤ m' (a + j) := (hm'ge _).trans (hm'mono.monotone (by omega))
    have h2 : m (N + j) ≤ m' (b + j) := (hm'ge _).trans (hm'mono.monotone (by omega))
    have h3 := hm (N + j) _ h1 _ h2
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h3 ?_)
    · exact lintegral_mono_set (hKmono (by omega))
    · exact pow_le_pow_right_of_le_one' (by simp) (by omega)
  have hB : ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ i ≠ ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    simp
  have hmem : ∀ j k, MemLp (f (ψ (k + j))) 1 (μ.restrict (K j)) := fun j k ↦
    memLp_one_iff_integrable.2 ((hf _).integrableOn_isCompact (hK j).1)
  have hcau : ∀ j N a b : ℕ, N ≤ a → N ≤ b →
      eLpNorm ((fun k ↦ f (ψ (k + j))) a - (fun k ↦ f (ψ (k + j))) b) 1 (μ.restrict (K j)) <
        (2 : ℝ≥0∞)⁻¹ ^ N := by
    intro j N a b ha hb
    rw [eLpNorm_one_eq_lintegral_enorm
      ((hmem j a).aestronglyMeasurable.sub (hmem j b).aestronglyMeasurable)]
    simpa using hfast j N a b ha hb
  have haej : ∀ j, ∀ᵐ x ∂μ.restrict (K j), ∃ l : ℝ,
      Tendsto (fun k ↦ f (ψ k) x) atTop (𝓝 l) := by
    intro j
    have := Lp.ae_tendsto_of_cauchy_eLpNorm (μ := μ.restrict (K j))
      (f := fun k ↦ f (ψ (k + j))) (fun k ↦ (hmem j k).aestronglyMeasurable) le_rfl hB (hcau j)
    filter_upwards [this] with x ⟨l, hl⟩
    exact ⟨l, (tendsto_add_atTop_iff_nat j).1 hl⟩
  have hae : ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun k ↦ f (ψ k) x) atTop (𝓝 l) := by
    have hU : (⋃ j, K j) = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨j, hj⟩ := hKex {x} (subset_univ _) isCompact_singleton
      exact mem_iUnion.2 ⟨j, hj rfl⟩
    have := (ae_restrict_iUnion_iff K (fun x ↦ ∃ l : ℝ,
      Tendsto (fun k ↦ f (ψ k) x) atTop (𝓝 l))).2 haej
    rwa [hU, Measure.restrict_univ] at this
  obtain ⟨g, hgm, hg⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun k ↦ (hf (ψ k)).aestronglyMeasurable) hae
  have hkey : ∀ j, MemLp g 1 (μ.restrict (K j)) ∧
      Tendsto (fun k ↦ ∫⁻ x in K j, ‖f (ψ k) x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
    intro j
    have hlim : ∀ᵐ x ∂μ.restrict (K j),
        Tendsto (fun k ↦ (fun k ↦ f (ψ (k + j))) k x) atTop (𝓝 (g x)) := by
      filter_upwards [ae_restrict_of_ae hg] with x hx
      exact (tendsto_add_atTop_iff_nat j).2 hx
    have ht := Lp.cauchy_tendsto_of_tendsto (μ := μ.restrict (K j)) (p := 1)
      (fun k ↦ (hmem j k).aestronglyMeasurable) g hB (hcau j) hlim
    refine ⟨Lp.memLp_of_cauchy_tendsto le_rfl (hmem j) g ht, ?_⟩
    have ht' : Tendsto (fun k ↦ ∫⁻ x in K j, ‖f (ψ (k + j)) x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
      refine ht.congr fun k ↦ ?_
      rw [eLpNorm_one_eq_lintegral_enorm
        ((hmem j k).aestronglyMeasurable.sub hgm.aestronglyMeasurable)]
      rfl
    exact (tendsto_add_atTop_iff_nat j).1 ht'
  refine ⟨g, hgm, ?_, ψ, hψ, fun C hC ↦ ?_, ?_⟩
  · rw [locallyIntegrable_iff]
    intro C hC
    obtain ⟨j, hj⟩ := hKex C (subset_univ _) hC
    exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (hkey j).1) hj
  · obtain ⟨j, hj⟩ := hKex C (subset_univ _) hC
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hkey j).2
      (fun _ ↦ bot_le) fun k ↦ lintegral_mono_set hj
  · filter_upwards [hg] with x hx using hx

/-- **Local compactness** (K5): a subsequence converging in `L¹_loc` to a locally integrable function. -/
theorem exists_strictMono_lintegral_tendsto_local (hμ : IsRiemannianVolume n M μ)
    {f : ℕ → M → ℝ} (hf : ∀ k, LocallyIntegrable (f k) μ)
    (hL1 : ∀ K : Set M, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k, ∫⁻ x in K, ‖f k x‖ₑ ∂μ ≤ C)
    (hTV : ∀ A : Set M, IsOpen A → IsCompact (closure A) →
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k, tvOpen n μ (f k) A ≤ C) :
    ∃ g : M → ℝ, LocallyIntegrable g μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K : Set M, IsCompact K →
        Tendsto (fun k ↦ ∫⁻ x in K, ‖f (φ k) x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨g, -, hg, φ, hφ, hconv, -⟩ := exists_strictMono_ae_tendsto_local hμ hf hL1 hTV
  exact ⟨g, hg, φ, hφ, hconv⟩

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] in
/-- Fatou and lower semicontinuity for an `L¹_loc` and almost everywhere limit: if the `L¹` norms and the
total variations of `f k` are bounded by `C < ⊤`, the limit `g` is integrable and `|Dg|(M) ≤ C`. -/
theorem integrable_tvOpen_le_of_ae_limit {f : ℕ → M → ℝ} {g : M → ℝ}
    (hf : ∀ k, LocallyIntegrable (f k) μ)
    (hconv : ∀ K : Set M, IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖f k x - g x‖ₑ ∂μ) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    {C : ℝ≥0∞} (hC : C < ⊤) (h1 : ∀ k, ∫⁻ x, ‖f k x‖ₑ ∂μ ≤ C)
    (h2 : ∀ k, tvOpen n μ (f k) univ ≤ C) :
    Integrable g μ ∧ tvOpen n μ g univ ≤ C := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  have : SecondCountableTopology M := EMetric.secondCountable_of_sigmaCompact M
  have hmf : ∀ k, AEStronglyMeasurable (f k) μ := fun k ↦ (hf k).aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop hmf hae
  refine ⟨?_, (tvOpen_le_liminf (n := n) isOpen_univ hf fun K _ hK ↦ hconv K hK).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall h2))⟩
  have hb : eLpNorm g 1 μ ≤ C := by
    refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall fun k ↦ ?_) hmf hgm hae
    rw [eLpNorm_one_eq_lintegral_enorm (hmf k)]
    exact h1 k
  refine ⟨hgm, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, ← eLpNorm_one_eq_lintegral_enorm hgm]
  exact lt_of_le_of_lt hb hC

/-- **Compactness of `BV` sequences** (function version of Further property (2)):
integrable `f k` with `‖f k‖_{L¹} + |Df k|(M)` uniformly bounded have a subsequence converging in `L¹_loc` to
a `BV` function. -/
theorem exists_bv_subseq_tendsto_of_lintegral_add_tvOpen_le (hμ : IsRiemannianVolume n M μ)
    {f : ℕ → M → ℝ} (hf : ∀ k, Integrable (f k) μ)
    (hb : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k, ∫⁻ x, ‖f k x‖ₑ ∂μ + tvOpen n μ (f k) univ ≤ C) :
    ∃ g : M → ℝ, BV n μ g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K : Set M, IsCompact K →
        Tendsto (fun k ↦ ∫⁻ x in K, ‖f (φ k) x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hCk⟩ := hb
  obtain ⟨g, -, -, φ, hφ, hconv, hae⟩ := exists_strictMono_ae_tendsto_local (n := n) hμ
    (f := f) (fun k ↦ (hf k).locallyIntegrable)
    (fun K _ ↦ ⟨C, hC, fun k ↦ (setLIntegral_le_lintegral K _).trans (le_self_add.trans (hCk k))⟩)
    (fun A _ _ ↦ ⟨C, hC, fun k ↦
      (tvOpen_mono_set (subset_univ A)).trans (le_add_self.trans (hCk k))⟩)
  obtain ⟨hint, htv⟩ := integrable_tvOpen_le_of_ae_limit (n := n) (f := fun k ↦ f (φ k))
    (fun k ↦ (hf _).locallyIntegrable) hconv hae hC (fun k ↦ le_self_add.trans (hCk _))
    (fun k ↦ le_add_self.trans (hCk _))
  exact ⟨g, ⟨hint, lt_of_le_of_lt htv hC⟩, φ, hφ, hconv⟩

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [EMetricSpace M] [BorelSpace M] in
theorem lintegral_enorm_indicator_one {E : Set M} (hE : MeasurableSet E) :
    ∫⁻ x, ‖E.indicator (1 : M → ℝ) x‖ₑ ∂μ = μ E := by
  rw [← lintegral_indicator_one (μ := μ) hE]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ E <;> simp [hx]

/-- **Further property (2)** (p. 35): compactness of sets with
`sup_k (m(E_k) + P(E_k)) < ∞`. -/
theorem exists_subseq_tendsto_of_measure_add_perimeter_le (hμ : IsRiemannianVolume n M μ)
    {E : ℕ → Set M} (hE : ∀ k, HasFinitePerimeter n μ (E k))
    (hb : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k, μ (E k) + perimeter n μ (E k) ≤ C) :
    ∃ F : Set M, HasFinitePerimeter n μ F ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
        ‖(E (φ k)).indicator (1 : M → ℝ) x - F.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hCk⟩ := hb
  have hmeas : ∀ k, MeasurableSet (E k) := fun k ↦ (hE k).1
  have hint : ∀ k, ∫⁻ x, ‖(E k).indicator (1 : M → ℝ) x‖ₑ ∂μ = μ (E k) := fun k ↦
    lintegral_enorm_indicator_one (hmeas k)
  have hper : ∀ k, tvOpen n μ ((E k).indicator (1 : M → ℝ)) univ = perimeter n μ (E k) :=
    fun k ↦ rfl
  have hloc : ∀ k, LocallyIntegrable ((E k).indicator (1 : M → ℝ)) μ :=
    fun k ↦ (hE k).2.1.locallyIntegrable
  have h1 : ∀ k, ∫⁻ x, ‖(E k).indicator (1 : M → ℝ) x‖ₑ ∂μ ≤ C := fun k ↦
    (hint k).le.trans (le_self_add.trans (hCk k))
  have h2 : ∀ k, tvOpen n μ ((E k).indicator (1 : M → ℝ)) univ ≤ C := fun k ↦
    (hper k).le.trans (le_add_self.trans (hCk k))
  obtain ⟨g, hgm, -, φ, hφ, hconv, hae⟩ := exists_strictMono_ae_tendsto_local (n := n) hμ
    (f := fun k ↦ (E k).indicator (1 : M → ℝ)) hloc
    (fun K _ ↦ ⟨C, hC, fun k ↦ (setLIntegral_le_lintegral K _).trans (h1 k)⟩)
    (fun A _ _ ↦ ⟨C, hC, fun k ↦ (tvOpen_mono_set (subset_univ A)).trans (h2 k)⟩)
  set F : Set M := {x | 1 / 2 < g x} with hFdef
  have hFm : MeasurableSet F := measurableSet_lt measurable_const hgm.measurable
  have hgF : ∀ᵐ x ∂μ, g x = F.indicator (1 : M → ℝ) x := by
    filter_upwards [hae] with x hx
    have hmem : g x ∈ ({0, 1} : Set ℝ) := by
      refine (Set.toFinite ({0, 1} : Set ℝ)).isClosed.mem_of_tendsto hx (Eventually.of_forall fun k ↦ ?_)
      by_cases h : x ∈ E (φ k) <;> simp [h]
    rcases hmem with h | h
    all_goals replace h := Set.mem_singleton_iff.1 h
    · have : x ∉ F := by
        show ¬ (1 / 2 < g x)
        rw [h]; norm_num
      simp [this, h]
    · have : x ∈ F := by
        show 1 / 2 < g x
        rw [h]; norm_num
      simp [this, h]
  have hae' : ∀ᵐ x ∂μ, Tendsto (fun k ↦ (E (φ k)).indicator (1 : M → ℝ) x) atTop
      (𝓝 (F.indicator (1 : M → ℝ) x)) := by
    filter_upwards [hae, hgF] with x hx hF
    rwa [hF] at hx
  have hconv' : ∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
      ‖(E (φ k)).indicator (1 : M → ℝ) x - F.indicator (1 : M → ℝ) x‖ₑ ∂μ) atTop (𝓝 0) := by
    intro K hK
    refine (hconv K hK).congr fun k ↦ lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hgF] with x hx
    rw [hx]
  obtain ⟨hFint, hFtv⟩ := integrable_tvOpen_le_of_ae_limit (n := n)
    (f := fun k ↦ (E (φ k)).indicator (1 : M → ℝ)) (g := F.indicator (1 : M → ℝ))
    (fun k ↦ hloc _) hconv' hae' hC (fun k ↦ h1 _) (fun k ↦ h2 _)
  exact ⟨F, ⟨hFm, hFint, lt_of_le_of_lt hFtv hC⟩, φ, hφ, hconv'⟩

end RicciGeometry
