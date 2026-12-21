module

public import RicciGeometry.BV.CompactnessChart
public import RicciGeometry.BV.JoiningCutoff
public import RicciGeometry.Analysis.KolmogorovRiesz

/-!
# Local `L¹` compactness on a manifold

If the `f k` are locally integrable, with locally
uniformly bounded `L¹` norms and locally uniformly bounded total variation (`tvOpen`) on relatively compact
open sets, then every compact `K` has a subsequence along which `f k` is Cauchy in `L¹(K)`
(`exists_strictMono_lintegral_cauchy_local`).

Proof. Cover `K` by finitely many compact patches `V i` inside chart patches of `exists_chartTransfer`,
with Lipschitz cutoffs `ψ i = 1` on `V i`. Replace `f k` by locally Lipschitz approximants `u k` with
`∫_S |u k - f k| < 1/(k+1)` and `∫_A |∇ u k| ≤ tvOpen + 1`, push `ψ i u k` to the chart, extract by
Kolmogorov–Riesz a subsequence along which all the (finitely many) chart functions are `L¹`-Cauchy, and
transfer back with the back-transfer constants. The connectedness of `M` is assumed (the author's
convention), as in every BV entry.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)


/-- A common subsequence for finitely many "subsequence-stable" properties. -/
theorem exists_strictMono_forall_finset {ι : Type*} (Q : ι → (ℕ → ℕ) → Prop)
    (hQ : ∀ i (σ τ : ℕ → ℕ), Q i σ → StrictMono τ → Q i (σ ∘ τ))
    (s : Finset ι)
    (hex : ∀ i ∈ s, ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ Q i (σ ∘ τ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, Q i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a s ha ih =>
    obtain ⟨φ, hφ, hQs⟩ := ih fun i hi ↦ hex i (Finset.mem_insert_of_mem hi)
    obtain ⟨τ, hτ, hQa⟩ := hex a (Finset.mem_insert_self a s) φ hφ
    refine ⟨φ ∘ τ, hφ.comp hτ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hQa
    · exact hQ i φ τ (hQs i hi) hτ

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M}

omit [EMetricSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- Triangle inequality for the `L¹(s)` seminorm of three differences. -/
theorem lintegral_enorm_sub_le_three {s : Set M} {a b c d : M → ℝ}
    (ha : AEStronglyMeasurable a (μ.restrict s)) (hb : AEStronglyMeasurable b (μ.restrict s))
    (hc : AEStronglyMeasurable c (μ.restrict s)) :
    ∫⁻ x in s, ‖a x - d x‖ₑ ∂μ ≤ ∫⁻ x in s, ‖a x - b x‖ₑ ∂μ + ∫⁻ x in s, ‖b x - c x‖ₑ ∂μ +
      ∫⁻ x in s, ‖c x - d x‖ₑ ∂μ := by
  have hab : AEMeasurable (fun x ↦ ‖a x - b x‖ₑ) (μ.restrict s) := (ha.sub hb).enorm
  have hbc : AEMeasurable (fun x ↦ ‖b x - c x‖ₑ) (μ.restrict s) := (hb.sub hc).enorm
  have e1 : ∫⁻ x in s, (‖a x - b x‖ₑ + ‖b x - c x‖ₑ) ∂μ =
      ∫⁻ x in s, ‖a x - b x‖ₑ ∂μ + ∫⁻ x in s, ‖b x - c x‖ₑ ∂μ := lintegral_add_left' hab _
  have e2 : ∫⁻ x in s, (‖a x - b x‖ₑ + ‖b x - c x‖ₑ + ‖c x - d x‖ₑ) ∂μ =
      ∫⁻ x in s, (‖a x - b x‖ₑ + ‖b x - c x‖ₑ) ∂μ + ∫⁻ x in s, ‖c x - d x‖ₑ ∂μ :=
    lintegral_add_left' (hab.add hbc) _
  calc ∫⁻ x in s, ‖a x - d x‖ₑ ∂μ
      ≤ ∫⁻ x in s, (‖a x - b x‖ₑ + ‖b x - c x‖ₑ + ‖c x - d x‖ₑ) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        calc ‖a x - d x‖ₑ = ‖(a x - b x) + (b x - c x) + (c x - d x)‖ₑ := by congr 1; ring
          _ ≤ ‖(a x - b x) + (b x - c x)‖ₑ + ‖c x - d x‖ₑ := enorm_add_le _ _
          _ ≤ ‖a x - b x‖ₑ + ‖b x - c x‖ₑ + ‖c x - d x‖ₑ := by
            gcongr; exact enorm_add_le _ _
    _ = _ := by rw [e2, e1]

/-- **Local `L¹` compactness** (K4): a subsequence which is Cauchy in `L¹(K)`. -/
theorem exists_strictMono_lintegral_cauchy_local (hμ : IsRiemannianVolume n M μ)
    {f : ℕ → M → ℝ} (hf : ∀ k, LocallyIntegrable (f k) μ)
    (hL1 : ∀ K : Set M, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k, ∫⁻ x in K, ‖f k x‖ₑ ∂μ ≤ C)
    (hTV : ∀ A : Set M, IsOpen A → IsCompact (closure A) →
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k, tvOpen n μ (f k) A ≤ C)
    {K : Set M} (hK : IsCompact K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫⁻ x in K, ‖f (φ k) x - f (φ l) x‖ₑ ∂μ < ε := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  -- the relatively compact open set `A ⊇ K`
  obtain ⟨S0, hS0, hKS0, -⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  set A : Set M := interior S0 with hAdef
  have hA : IsOpen A := isOpen_interior
  have hclA : IsCompact (closure A) :=
    hS0.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hS0.isClosed)
  have hKA : K ⊆ A := hKS0
  obtain ⟨CA, hCA, hTVk⟩ := hTV A hA hclA
  -- chart patches
  choose W C Λ hWo hpW hWs hCc hmain D hD using
    fun p : M ↦ exists_chartTransfer (n := n) (M := M) (μ := μ) hμ p
  have hV : ∀ x : K, ∃ V : Set M, IsCompact V ∧ (x : M) ∈ interior V ∧ V ⊆ A ∩ W x :=
    fun x ↦ by
      obtain ⟨V, hVc, hVi, hVs⟩ := exists_compact_between isCompact_singleton
        (hA.inter (hWo x)) (singleton_subset_iff.2 ⟨hKA x.2, hpW x⟩)
      exact ⟨V, hVc, hVi rfl, hVs⟩
  choose V hVc hVi hVs using hV
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx ↦ V ⟨x, hx⟩) fun x hx ↦
    mem_of_superset (isOpen_interior.mem_nhds (hVi ⟨x, hx⟩)) interior_subset
  have hcut : ∀ x : K, ∃ (ψ : M → ℝ) (L : ℝ≥0), LipschitzWith L ψ ∧ (∀ y, ψ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ y in 𝓝ˢ (V x), ψ y = 1) ∧ IsCompact (tsupport ψ) ∧ tsupport ψ ⊆ A ∩ W x :=
    fun x ↦ exists_lipschitz_cutoff (n := n) (hVc x) (hA.inter (hWo x)) (hVs x)
  choose ψ Lψ hψL hψI hψ1 hψc hψs using hcut
  have habs : ∀ x : K, ∀ y, |ψ x y| ≤ 1 := fun x y ↦
    abs_le.2 ⟨by linarith [(hψI x y).1], (hψI x y).2⟩
  have hψone : ∀ x : K, ∀ y ∈ V x, ψ x y = 1 := fun x y hy ↦
    ((eventually_nhdsSet_iff_forall.1 (hψ1 x)) y hy).self_of_nhds
  have hψA : ∀ x : K, tsupport (ψ x) ⊆ A := fun x ↦ (hψs x).trans inter_subset_left
  have hψW : ∀ x : K, tsupport (ψ x) ⊆ W x := fun x ↦ (hψs x).trans inter_subset_right
  -- the compact set `S ⊆ A`
  set S : Set M := ⋃ x ∈ t, tsupport (ψ x) with hSdef
  have hSc : IsCompact S := t.isCompact_biUnion fun x _ ↦ hψc x
  have hSA : S ⊆ A := iUnion₂_subset fun x _ ↦ hψA x
  have hKS : K ⊆ S := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz)
    refine mem_iUnion₂.2 ⟨x, hx, subset_tsupport _ ?_⟩
    rw [Function.mem_support, hψone x z hzx]; exact one_ne_zero
  obtain ⟨CS, hCS, hSb⟩ := hL1 S hSc
  -- approximants
  have happ : ∀ k : ℕ, ∃ u : M → ℝ, LocallyLipschitzOn A u ∧
      ∫⁻ x in S, ‖u x - f k x‖ₑ ∂μ < (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ ∧
      ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) u x‖ ∂μ < CA + 1 := by
    intro k
    have hfin : tvOpen n μ (f k) A < ⊤ := (hTVk k).trans_lt hCA
    obtain ⟨u, hu, hut⟩ := exists_isLipApprox_tendsto (n := n) hA hfin
    have h1 : ∀ᶠ j in atTop, ∫⁻ x in S, ‖u j x - f k x‖ₑ ∂μ < (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ :=
      (hu.2 S hSA hSc).eventually (gt_mem_nhds
        (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)))
    have h2 : ∀ᶠ j in atTop, ∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u j) x‖ ∂μ < CA + 1 :=
      hut.eventually (gt_mem_nhds
        (lt_of_le_of_lt (hTVk k) (ENNReal.lt_add_right hCA.ne one_ne_zero)))
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    exact ⟨u j, hu.1 j, hj1, hj2⟩
  choose u hulip hu_err hu_en using happ
  have hSmeas : ∀ k, AEMeasurable (fun x ↦ ‖f k x‖ₑ) (μ.restrict S) := fun k ↦
    ((hf k).integrableOn_isCompact hSc).aestronglyMeasurable.enorm
  have hub : ∀ k, ∫⁻ x in S, ‖u k x‖ₑ ∂μ ≤ CS + 1 := by
    intro k
    calc ∫⁻ x in S, ‖u k x‖ₑ ∂μ ≤ ∫⁻ x in S, (‖f k x‖ₑ + ‖u k x - f k x‖ₑ) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          calc ‖u k x‖ₑ = ‖f k x + (u k x - f k x)‖ₑ := by congr 1; ring
            _ ≤ _ := enorm_add_le _ _
      _ = ∫⁻ x in S, ‖f k x‖ₑ ∂μ + ∫⁻ x in S, ‖u k x - f k x‖ₑ ∂μ :=
          lintegral_add_left' (hSmeas k) _
      _ ≤ CS + 1 := add_le_add (hSb k) ((hu_err k).le.trans (ENNReal.inv_le_one.2
          (by exact_mod_cast Nat.succ_pos k)))
  -- chart functions and their uniform bounds
  set w : K → ℕ → (𝔼 n) → ℝ := fun x k ↦ chartPush (n := n) (x : M) fun z ↦ ψ x z * u k z with hw
  have hmain' := fun (x : K) k ↦ hmain (x : M) hA (hulip k) (hψL x) (habs x) (hψc x) (hψs x)
  have hbound : ∀ x ∈ t, ∀ k, ∫⁻ y, ‖w x k y‖ₑ ≤ (Λ x : ℝ≥0∞) * (CS + 1) ∧
      ∀ h : 𝔼 n, ∫⁻ y, ‖w x k (y + h) - w x k y‖ₑ ≤
        ((Λ x : ℝ≥0∞) * ((CA + 1) + (Lψ x : ℝ≥0∞) * (CS + 1))) * ‖h‖ₑ := by
    intro x hx k
    have hI : ∫⁻ z in tsupport (ψ x), ‖u k z‖ₑ ∂μ ≤ CS + 1 :=
      (lintegral_mono_set (subset_biUnion_of_mem (u := fun x ↦ tsupport (ψ x)) hx)).trans (hub k)
    obtain ⟨-, -, -, h1, -, h3⟩ := hmain' x k
    refine ⟨h1.trans (mul_le_mul' le_rfl hI), fun h ↦ (h3 h).trans ?_⟩
    exact mul_le_mul' (mul_le_mul' le_rfl (add_le_add (hu_en k).le (mul_le_mul' le_rfl hI))) le_rfl
  have hfinB : ∀ x : K, (Λ x : ℝ≥0∞) * (CS + 1) ≠ ⊤ := fun x ↦
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hCS.ne, ENNReal.one_ne_top⟩)
  have hfinT : ∀ x : K, (Λ x : ℝ≥0∞) * ((CA + 1) + (Lψ x : ℝ≥0∞) * (CS + 1)) ≠ ⊤ := fun x ↦
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨hCA.ne, ENNReal.one_ne_top⟩,
        ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.add_ne_top.2 ⟨hCS.ne, ENNReal.one_ne_top⟩)⟩)
  -- a common Cauchy subsequence of the finitely many chart sequences
  let Q : K → (ℕ → ℕ) → Prop := fun x σ ↦ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
    ∫⁻ y, ‖w x (σ k) y - w x (σ l) y‖ₑ < ε
  have hQmono : ∀ x (σ τ : ℕ → ℕ), Q x σ → StrictMono τ → Q x (σ ∘ τ) := by
    intro x σ τ hQ hτ ε hε
    obtain ⟨N, hN⟩ := hQ ε hε
    exact ⟨N, fun k hk l hl ↦ hN (τ k) (hk.trans (hτ.id_le k)) (τ l) (hl.trans (hτ.id_le l))⟩
  have hex : ∀ x ∈ t, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Q x (σ ∘ τ) := by
    intro x hx σ _
    obtain ⟨τ, hτ, hQ⟩ := KolmogorovRiesz.exists_strictMono_lintegral_cauchy
      (w := fun k ↦ w x (σ k)) (hCc x) (fun k ↦ (hmain' x (σ k)).1)
      (fun k y hy ↦ (hmain' x (σ k)).2.1 y hy)
      (B := (Λ x * (CS + 1)).toNNReal) (T := ((Λ x : ℝ≥0∞) * ((CA + 1) +
        (Lψ x : ℝ≥0∞) * (CS + 1))).toNNReal)
      (fun k ↦ ((hbound x hx (σ k)).1.trans (le_of_eq (ENNReal.coe_toNNReal (hfinB x)).symm)))
      (fun k h ↦ ((hbound x hx (σ k)).2 h).trans_eq (by rw [ENNReal.coe_toNNReal (hfinT x)]))
    exact ⟨τ, hτ, hQ⟩
  obtain ⟨φ, hφ, hQφ⟩ := exists_strictMono_forall_finset Q hQmono t hex
  -- measurability and back-transfer
  have hmeasg : ∀ (x : K) a b, Measurable fun z ↦ ‖ψ x z * u a z - ψ x z * u b z‖ₑ := by
    intro x a b
    obtain ⟨Ka, hKa⟩ := exists_lipschitzWith_mul_of_locallyLipschitzOn (n := n) hA (hulip a)
      (hψL x) (habs x) (hψc x) (hψA x)
    obtain ⟨Kb, hKb⟩ := exists_lipschitzWith_mul_of_locallyLipschitzOn (n := n) hA (hulip b)
      (hψL x) (habs x) (hψc x) (hψA x)
    exact (hKa.continuous.sub hKb.continuous).enorm.measurable
  have hback : ∀ (x : K) a b, ∫⁻ z, ‖ψ x z * u a z - ψ x z * u b z‖ₑ ∂μ ≤
      (D x : ℝ≥0∞) * ∫⁻ y, ‖w x a y - w x b y‖ₑ := by
    intro x a b
    have hz : ∀ z ∉ W x, ψ x z * u a z - ψ x z * u b z = 0 := by
      intro z hz
      have : ψ x z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hψW x h)
      simp [this]
    have hcp : ∀ y, chartPush (n := n) (x : M) (fun z ↦ ψ x z * u a z - ψ x z * u b z) y =
        w x a y - w x b y := by
      intro y
      by_cases hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (x : M)).target
      · simp only [hw, chartPush_of_mem _ hy]
      · simp only [hw, chartPush_of_notMem _ hy, sub_zero]
    calc _ ≤ (D x : ℝ≥0∞) * ∫⁻ y, ‖chartPush (n := n) (x : M)
          (fun z ↦ ψ x z * u a z - ψ x z * u b z) y‖ₑ := hD x _ (hmeasg x a b).aemeasurable hz
      _ = _ := by simp only [hcp]
  have hloc : ∀ a b, ∫⁻ z in K, ‖u a z - u b z‖ₑ ∂μ ≤
      ∑ x ∈ t, (D x : ℝ≥0∞) * ∫⁻ y, ‖w x a y - w x b y‖ₑ := by
    intro a b
    have hpt : ∀ z ∈ K, ‖u a z - u b z‖ₑ ≤ ∑ x ∈ t, ‖ψ x z * u a z - ψ x z * u b z‖ₑ := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz)
      calc ‖u a z - u b z‖ₑ = ‖ψ x z * u a z - ψ x z * u b z‖ₑ := by
            rw [hψone x z hzx]; simp
        _ ≤ _ := Finset.single_le_sum (f := fun x ↦ ‖ψ x z * u a z - ψ x z * u b z‖ₑ)
          (fun _ _ ↦ bot_le) hx
    calc ∫⁻ z in K, ‖u a z - u b z‖ₑ ∂μ
        ≤ ∫⁻ z in K, ∑ x ∈ t, ‖ψ x z * u a z - ψ x z * u b z‖ₑ ∂μ :=
          setLIntegral_mono' hK.measurableSet hpt
      _ ≤ ∫⁻ z, ∑ x ∈ t, ‖ψ x z * u a z - ψ x z * u b z‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      _ = ∑ x ∈ t, ∫⁻ z, ‖ψ x z * u a z - ψ x z * u b z‖ₑ ∂μ :=
          lintegral_finsetSum t fun x _ ↦ hmeasg x a b
      _ ≤ _ := Finset.sum_le_sum fun x _ ↦ hback x a b
  have hfK : ∀ a, AEStronglyMeasurable (f a) (μ.restrict K) := fun a ↦
    ((hf a).integrableOn_isCompact hK).aestronglyMeasurable
  have huK : ∀ a, AEStronglyMeasurable (u a) (μ.restrict K) := fun a ↦
    ((hulip a).continuousOn.mono hKA).aestronglyMeasurable hK.measurableSet
  have herr : ∀ a, ∫⁻ x in K, ‖u a x - f a x‖ₑ ∂μ ≤ (((a + 1 : ℕ) : ℝ≥0∞))⁻¹ := fun a ↦
    (lintegral_mono_set hKS).trans (hu_err a).le
  have hF : ∀ a b, ∫⁻ x in K, ‖f a x - f b x‖ₑ ∂μ ≤ (((a + 1 : ℕ) : ℝ≥0∞))⁻¹ +
      (∑ x ∈ t, (D x : ℝ≥0∞) * ∫⁻ y, ‖w x a y - w x b y‖ₑ) + (((b + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    intro a b
    refine (lintegral_enorm_sub_le_three (hfK a) (huK a) (huK b)).trans ?_
    refine add_le_add (add_le_add ?_ (hloc a b)) (herr b)
    simpa only [enorm_sub_rev (f a _)] using herr a
  -- the limit
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hinv : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hG : ∀ x ∈ t, Tendsto (fun p : ℕ × ℕ ↦ ∫⁻ y, ‖w x (φ p.1) y - w x (φ p.2) y‖ₑ)
      atTop (𝓝 0) := by
    intro x hx
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hQφ x hx ε hε
    exact eventually_atTop_prod_self.2 ⟨N, fun k l hk hl ↦ (hN k hk l hl).le⟩
  have hsum : Tendsto (fun p : ℕ × ℕ ↦ (((φ p.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ +
      (∑ x ∈ t, (D x : ℝ≥0∞) * ∫⁻ y, ‖w x (φ p.1) y - w x (φ p.2) y‖ₑ) +
      (((φ p.2 + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
    have h1 := (hinv.comp (hφ.tendsto_atTop.comp hfst))
    have h2 := (hinv.comp (hφ.tendsto_atTop.comp hsnd))
    have h3 := tendsto_finsetSum t fun x hx ↦
      ENNReal.Tendsto.const_mul (hG x hx) (Or.inr (ENNReal.coe_ne_top (r := D x)))
    simpa using (h1.add h3).add h2
  have hlim : Tendsto (fun p : ℕ × ℕ ↦ ∫⁻ x in K, ‖f (φ p.1) x - f (φ p.2) x‖ₑ ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
      fun p ↦ hF _ _
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1 (hlim.eventually (gt_mem_nhds hε))
  exact ⟨N, fun k hk l hl ↦ hN k hk l hl⟩

end RicciGeometry
