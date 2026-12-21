module

public import RicciGeometry.BV.DualityPartitionAux
public import RicciGeometry.BV.DualityPartitionCover

/-!
# The partition assembly of the duality formula

For a closed set `s` inside an open `A`, a locally
integrable `f` and `ε, η > 0`, `exists_smooth_partition_approx` produces a smooth `u : M → ℝ` with

* `∫_s |u - f| ≤ ε`;
* `∫ u div X ≤ (1 + η) L + ε` for every test field `X` on `interior s` with `|X| ≤ 1`, where
  `L = sup { ∫ f div Y : Y ∈ 𝔛_c(A), |Y| ≤ 1 }` (`ofReal`-form in `[0, ∞]`);
* support control: if `f = 0` off `F`, then `u = 0` at points at distance `≥ 1` from `F`.

The function is `u = ∑ᶠ_a h_a`, where `h_a` is the chart mollification (`exists_patch`) of `ψ_a f` for a
smooth partition of unity `ψ` subordinate to the locally finite patches of
`exists_locallyFinite_patches`; the mollification scale `j_a` is chosen with errors `≤ ε 2^{-(m+1)}`
for `m = code a`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

section Bookkeeping

variable {α : Type*} {s : Set M} {W : α → Set M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- A locally finite family has finitely many members through a point. -/
theorem finite_mem_of_locallyFinite (hfin : LocallyFinite W) (z : M) : {a | z ∈ W a}.Finite :=
  (hfin.finite_nonempty_inter_compact isCompact_singleton).subset fun _ ha ↦ ⟨z, ha, rfl⟩

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- A finite subsum of a partition of unity is at most `1`. -/
theorem partition_sum_le_one (ψ : SmoothPartitionOfUnity α 𝓘(ℝ, 𝔼 n) M s) (hψW : ψ.IsSubordinate W)
    (hfin : LocallyFinite W) (F : Finset α) (z : M) : ∑ a ∈ F, ψ a z ≤ 1 := by
  classical
  set S := (finite_mem_of_locallyFinite hfin z).toFinset
  have hsupp : support (fun a ↦ ψ a z) ⊆ ↑(F ∪ S) := fun a ha ↦ by
    have : z ∈ W a := hψW a (subset_tsupport _ ha)
    simp [S]; exact Or.inr this
  calc ∑ a ∈ F, ψ a z ≤ ∑ a ∈ F ∪ S, ψ a z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun a _ _ ↦ ψ.nonneg a z
    _ = ∑ᶠ a, ψ a z := (finsum_eq_sum_of_support_subset _ hsupp).symm
    _ ≤ 1 := ψ.sum_le_one z

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] in
/-- Near a compact `K ⊆ interior s` the finitely many pieces meeting `K` sum to `1`, so their gradients
cancel on `K`. -/
theorem partition_rgrad_sum_eq_zero (ψ : SmoothPartitionOfUnity α 𝓘(ℝ, 𝔼 n) M s)
    (hψW : ψ.IsSubordinate W) (hfin : LocallyFinite W) {K : Set M} (hKs : K ⊆ interior s)
    (F : Finset α) (hF : ∀ a, (W a ∩ K).Nonempty → a ∈ F) {z : M} (hz : z ∈ K) :
    ∑ a ∈ F, rgrad (E := 𝔼 n) (ψ a) z = 0 := by
  classical
  have hlf : LocallyFinite fun a : {a // a ∉ F} ↦ tsupport (ψ a) :=
    (hfin.comp_injective Subtype.val_injective).subset fun a ↦ hψW a
  have hC : IsClosed (⋃ a : {a // a ∉ F}, tsupport (ψ a)) :=
    hlf.isClosed_iUnion fun a ↦ isClosed_tsupport _
  have hN : IsOpen (interior s ∩ (⋃ a : {a // a ∉ F}, tsupport (ψ a))ᶜ) :=
    isOpen_interior.inter hC.isOpen_compl
  have hzN : z ∈ interior s ∩ (⋃ a : {a // a ∉ F}, tsupport (ψ a))ᶜ := by
    refine ⟨hKs hz, fun hzC ↦ ?_⟩
    obtain ⟨⟨a, haF⟩, ha⟩ := mem_iUnion.1 hzC
    exact haF (hF a ⟨z, hψW a ha, hz⟩)
  have hsum : ∀ w ∈ interior s ∩ (⋃ a : {a // a ∉ F}, tsupport (ψ a))ᶜ, ∑ a ∈ F, ψ a w = 1 := by
    intro w hw
    rw [← ψ.sum_eq_one (interior_subset hw.1)]
    refine (finsum_eq_sum_of_support_subset (fun a ↦ ψ a w) fun a ha ↦ ?_).symm
    by_contra haF
    exact hw.2 (mem_iUnion.2 ⟨⟨a, haF⟩, subset_tsupport _ ha⟩)
  have hsumfun : (∑ a ∈ F, (ψ a : M → ℝ)) =ᶠ[𝓝 z] fun _ ↦ 1 := by
    filter_upwards [hN.mem_nhds hzN] with w hw
    rw [Finset.sum_apply]; exact hsum w hw
  have h1 := (rgrad_finset_sum (n := n) F (f := fun a ↦ (ψ a : M → ℝ)) (y := z)
    fun a _ ↦ ((ψ a).contMDiff z).mdifferentiableAt (by simp)).1
  rw [← h1, rgrad_congr hsumfun, rgrad_const]

end Bookkeeping

/-- A locally integrable function times a continuous compactly supported one is integrable. -/
theorem integrable_mul_of_compactSupport
    {f g : M → ℝ} (hf : LocallyIntegrable f μ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun z ↦ f z * g z) μ := by
  simpa using hf.integrable_smul_right_of_hasCompactSupport hg hgc

/-- **The partition assembly**. -/
theorem exists_smooth_partition_approx [ConnectedSpace M] (hμ : IsRiemannianVolume n M μ)
    {A : Set M} (hA : IsOpen A) {s : Set M} (hs : IsClosed s) (hsA : s ⊆ A) {f : M → ℝ}
    (hf : LocallyIntegrable f μ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ u : M → ℝ, CMDiff ∞ u ∧ ∫⁻ z in s, ‖u z - f z‖ₑ ∂μ ≤ ENNReal.ofReal ε ∧
      (∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn (interior s) X → (∀ z, ‖X z‖ ≤ 1) →
        ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ) ≤ ENNReal.ofReal (1 + η) *
          (⨆ (Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn A Y) (_ : ∀ z, ‖Y z‖ ≤ 1),
            ENNReal.ofReal (∫ z, f z * rdiv Y z ∂μ)) + ENNReal.ofReal ε) ∧
      ∀ F : Set M, (∀ y ∉ F, f y = 0) → ∀ x, (∀ y ∈ F, 1 ≤ edist x y) → u x = 0 := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  obtain ⟨α, c, W, hcs, hWo, hcW, hWc, hWsrc, hWA, hWb, hcov, hfin, hcount⟩ :=
    exists_locallyFinite_patches (n := n) hA hs hsA
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, 𝔼 n) hs W hWo hcov
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat α
  set g : ℕ → ℝ := fun m ↦ ε * (1 / 2) ^ (m + 1) with hg
  have hgpos : ∀ m, 0 < g m := fun m ↦ by simp only [hg]; positivity
  have hex := fun a : α ↦ exists_patch hμ hA (hWo a) (hWc a) (hWsrc a) (hWA a) (ψ a).contMDiff
    (hψ a) hf hη (hgpos (code a))
  choose h hhs hhW hhz hhL T hT using hex
  set u : M → ℝ := fun z ↦ ∑ᶠ a, h a z with hu
  have hsupp : LocallyFinite fun a ↦ support (h a) :=
    hfin.subset fun a z hz ↦ by
      by_contra hn
      exact hz (hhW a z hn)
  have hu_smooth : CMDiff ∞ u := contMDiff_finsum (fun a ↦ hhs a) hsupp
  have hfinz : ∀ z : M, {a | z ∈ W a}.Finite := finite_mem_of_locallyFinite hfin
  have hu_eq : ∀ (z : M) (S : Finset α), (∀ a, z ∈ W a → a ∈ S) → u z = ∑ a ∈ S, h a z := by
    intro z S hS
    refine finsum_eq_sum_of_support_subset (fun a ↦ h a z) fun a ha ↦ ?_
    by_contra hn
    exact ha (hhW a z fun hz ↦ hn (hS a hz))
  have hψ_eq : ∀ (z : M) (S : Finset α), (∀ a, z ∈ W a → a ∈ S) →
      ∑ᶠ a, ψ a z = ∑ a ∈ S, ψ a z := by
    intro z S hS
    refine finsum_eq_sum_of_support_subset (fun a ↦ ψ a z) fun a ha ↦ ?_
    exact hS a (hψ a (subset_tsupport _ ha))
  have hψc : ∀ a, IsCompact (tsupport (ψ a)) := fun a ↦
    (hWc a).of_isClosed_subset (isClosed_tsupport _) ((hψ a).trans subset_closure)
  have hψ1 : ∀ a, CMDiff 1 (ψ a : M → ℝ) := fun a ↦ (ψ a).contMDiff.of_le (by simp)
  -- the `L¹` estimate
  have hptw : ∀ z ∈ s, ‖u z - f z‖ₑ ≤ ∑' a, ‖h a z - ψ a z * f z‖ₑ := by
    intro z hz
    set S := (hfinz z).toFinset with hS
    have hSm : ∀ a, z ∈ W a → a ∈ S := fun a ha ↦ by simpa [hS] using ha
    have h2 : ∑ a ∈ S, ψ a z = 1 := (hψ_eq z S hSm).symm.trans (ψ.sum_eq_one hz)
    have h3 : u z - f z = ∑ a ∈ S, (h a z - ψ a z * f z) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h2, one_mul, hu_eq z S hSm]
    rw [h3]
    exact (enorm_sum_le _ _).trans (sum_le_tsum S)
  have hL1 : ∫⁻ z in s, ‖u z - f z‖ₑ ∂μ ≤ ENNReal.ofReal ε := by
    calc ∫⁻ z in s, ‖u z - f z‖ₑ ∂μ ≤ ∫⁻ z in s, ∑' a, ‖h a z - ψ a z * f z‖ₑ ∂μ :=
          setLIntegral_mono' hs.measurableSet hptw
      _ ≤ ∫⁻ z, ∑' a, ‖h a z - ψ a z * f z‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      _ = ∑' a, ∫⁻ z, ‖h a z - ψ a z * f z‖ₑ ∂μ :=
          lintegral_tsum fun a ↦ ((hhs a).continuous.aestronglyMeasurable.sub
            ((ψ a).contMDiff.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)).enorm
      _ ≤ ∑' a, ENNReal.ofReal (g (code a)) := tsum_le_tsum hhL
      _ ≤ ∑' m, ENNReal.ofReal (g m) :=
          tsum_comp_le_tsum_of_injective hcode (fun m ↦ ENNReal.ofReal (g m))
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (hgpos m).le) (summable_weights ε),
            tsum_weights]
  refine ⟨u, hu_smooth, hL1, ?_, ?_⟩
  · intro X hX hX1
    obtain ⟨K, hKc, hKs, hXK, hdK⟩ := hX.rdiv_eq_zero
    have hfinK : {a | (W a ∩ K).Nonempty}.Finite := hfin.finite_nonempty_inter_compact hKc
    set F := hfinK.toFinset with hFdef
    have hF : ∀ a, (W a ∩ K).Nonempty → a ∈ F := fun a ha ↦ by simpa [hFdef] using ha
    have hXs : CMDiff ∞ (T% X) := hX.1
    -- the transformed fields
    have hTa := fun a : α ↦ hT a X hXs hX1
    set Y : α → Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := fun a ↦ T a X with hYdef
    have hY : ∀ a, IsTestFieldOn A (Y a) := fun a ↦ (hTa a).1
    have hYn : ∀ a z, ‖Y a z‖ ≤ 1 + η := fun a ↦ (hTa a).2.1
    have hYid : ∀ a, ∫ z, h a z * rdiv X z ∂μ = ∫ z, (ψ a z * f z) * rdiv (Y a) z ∂μ :=
      fun a ↦ (hTa a).2.2.1
    have hYgr : ∀ a, |∫ z, f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, Y a z⟫ ∂μ -
        ∫ z, f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, X z⟫ ∂μ| ≤ g (code a) := fun a ↦ (hTa a).2.2.2
    -- `∫ u div X = ∑ I_a`
    have hdXc : Continuous (rdiv X) := hX.continuous_rdiv
    have hint : ∀ a, Integrable (fun z ↦ h a z * rdiv X z) μ := fun a ↦
      ((hhs a).continuous.mul hdXc).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hKc fun z hz ↦ by simp [hdK z hz])
    have hpt : ∀ z, u z * rdiv X z = ∑ a ∈ F, h a z * rdiv X z := by
      intro z
      by_cases hz : z ∈ K
      · rw [← Finset.sum_mul, hu_eq z F fun a ha ↦ hF a ⟨z, ha, hz⟩]
      · simp [hdK z hz]
    have e1 : ∫ z, u z * rdiv X z ∂μ = ∑ a ∈ F, ∫ z, (ψ a z * f z) * rdiv (Y a) z ∂μ := by
      have : (fun z ↦ u z * rdiv X z) = fun z ↦ ∑ a ∈ F, h a z * rdiv X z := funext hpt
      rw [this, integral_finsetSum _ fun a _ ↦ hint a]
      exact Finset.sum_congr rfl fun a _ ↦ hYid a
    -- the test field `Z`
    set Z : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := fun z ↦ ∑ a ∈ F, ψ a z • Y a z with hZdef
    have hYs : ∀ a, IsTestFieldOn A ((ψ a : M → ℝ) • Y a) := fun a ↦
      (hY a).smul (ψ a).contMDiff
    have hZt : IsTestFieldOn A Z := isTestFieldOn_finset_sum F (Y := fun a ↦ (ψ a : M → ℝ) • Y a)
      fun a _ ↦ hYs a
    have hZn : ∀ z, ‖Z z‖ ≤ 1 + η := fun z ↦ by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ a ∈ F, ‖ψ a z • Y a z‖ ≤ ∑ a ∈ F, ψ a z * (1 + η) :=
            Finset.sum_le_sum fun a _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (ψ.nonneg a z)]
              exact mul_le_mul_of_nonneg_left (hYn a z) (ψ.nonneg a z)
        _ = (∑ a ∈ F, ψ a z) * (1 + η) := by rw [Finset.sum_mul]
        _ ≤ 1 * (1 + η) :=
            mul_le_mul_of_nonneg_right (partition_sum_le_one ψ hψ hfin F z) (by linarith)
        _ = 1 + η := one_mul _
    have hdivZ : ∀ z, rdiv Z z =
        ∑ a ∈ F, (ψ a z * rdiv (Y a) z + ⟪rgrad (E := 𝔼 n) (ψ a) z, Y a z⟫) := fun z ↦
      (rdiv_finset_sum F (Y := fun a ↦ (ψ a : M → ℝ) • Y a)
        (fun a _ ↦ ((hYs a).1.of_le (by simp)) z)).trans
        (Finset.sum_congr rfl fun a _ ↦ rdiv_smul' (((hY a).1.of_le (by simp)) z
          |>.mdifferentiableAt one_ne_zero) (((hψ1 a) z).mdifferentiableAt one_ne_zero))
    have hgrc : ∀ a, CMDiff 1 (T% (rgrad (E := 𝔼 n) (ψ a))) := fun a ↦
      (cmdiff_infty_rgrad (ψ a).contMDiff).of_le (by simp)
    have iA : ∀ a, Integrable (fun z ↦ (ψ a z * f z) * rdiv (Y a) z) μ := fun a ↦ by
      have := integrable_mul_of_compactSupport hf
        ((ψ a).contMDiff.continuous.mul (hY a).continuous_rdiv)
        (HasCompactSupport.intro (hψc a) fun z hz ↦ by
          simp [image_eq_zero_of_notMem_tsupport hz])
      refine this.congr (Eventually.of_forall fun z ↦ ?_)
      simp only [Pi.mul_apply]; ring
    have hiB : ∀ (V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) a, CMDiff 1 (T% V) →
        Integrable (fun z ↦ f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, V z⟫) μ := fun V a hV ↦ by
      refine integrable_mul_of_compactSupport hf (continuous_inner_sections (hgrc a) hV)
        (HasCompactSupport.intro (hψc a) fun z hz ↦ ?_)
      simp [IntermediateCurvature.rgrad_eq_zero_of_notMem_tsupport hz]
    have iB : ∀ a, Integrable (fun z ↦ f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, Y a z⟫) μ := fun a ↦
      hiB (Y a) a ((hY a).1.of_le (by simp))
    have jB : ∀ a, Integrable (fun z ↦ f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, X z⟫) μ := fun a ↦
      hiB X a (hXs.of_le (by simp))
    have hZint : ∫ z, f z * rdiv Z z ∂μ = ∑ a ∈ F, (∫ z, (ψ a z * f z) * rdiv (Y a) z ∂μ +
        ∫ z, f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, Y a z⟫ ∂μ) := by
      have : (fun z ↦ f z * rdiv Z z) = fun z ↦ ∑ a ∈ F, ((ψ a z * f z) * rdiv (Y a) z +
          f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, Y a z⟫) := funext fun z ↦ by
        rw [hdivZ z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      have hI : ∀ a ∈ F, Integrable (fun z ↦ (ψ a z * f z) * rdiv (Y a) z +
          f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, Y a z⟫) μ := fun a _ ↦ (iA a).add (iB a)
      rw [this, integral_finsetSum F hI]
      exact Finset.sum_congr rfl fun a _ ↦ integral_add (iA a) (iB a)
    -- the gradient terms of `X` cancel
    have hJ0 : ∑ a ∈ F, ∫ z, f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, X z⟫ ∂μ = 0 := by
      rw [← integral_finsetSum _ fun a _ ↦ jB a]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
      show ∑ a ∈ F, f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, X z⟫ = 0
      rw [← Finset.mul_sum, ← sum_inner]
      by_cases hz : z ∈ K
      · rw [partition_rgrad_sum_eq_zero ψ hψ hfin hKs F hF hz]; simp
      · simp [hXK z hz]
    -- the weights
    have hw : ∑ a ∈ F, g (code a) ≤ ε := by
      calc ∑ a ∈ F, g (code a) = ∑ m ∈ F.image code, g m :=
            (Finset.sum_image fun a _ b _ hab ↦ hcode hab).symm
        _ ≤ ∑' m, g m := (summable_weights ε).sum_le_tsum _ fun m _ ↦ (hgpos m).le
        _ = ε := tsum_weights ε
    have hreal : ∫ z, u z * rdiv X z ∂μ ≤ ∫ z, f z * rdiv Z z ∂μ + ε := by
      rw [e1, hZint, Finset.sum_add_distrib]
      have hd : ∀ a ∈ F, -g (code a) ≤ ∫ z, f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, Y a z⟫ ∂μ -
          ∫ z, f z * ⟪rgrad (E := 𝔼 n) (ψ a) z, X z⟫ ∂μ := fun a _ ↦ (abs_le.1 (hYgr a)).1
      have := Finset.sum_le_sum hd
      rw [Finset.sum_sub_distrib, hJ0, Finset.sum_neg_distrib] at this
      linarith
    -- the supremum
    have hne : (1 + η) ≠ 0 := by linarith
    have hZ' : ENNReal.ofReal (∫ z, f z * rdiv Z z ∂μ) ≤ ENNReal.ofReal (1 + η) *
        (⨆ (Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn A Y) (_ : ∀ z, ‖Y z‖ ≤ 1),
          ENNReal.ofReal (∫ z, f z * rdiv Y z ∂μ)) := by
      set c : ℝ := (1 + η)⁻¹ with hc
      have hc0 : 0 < c := inv_pos.2 (by linarith)
      have hZ'test : IsTestFieldOn A (c • Z) := hZt.const_smul c
      have hZ'n : ∀ z, ‖(c • Z) z‖ ≤ 1 := fun z ↦ by
        show ‖c • Z z‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg hc0.le]
        calc c * ‖Z z‖ ≤ c * (1 + η) := mul_le_mul_of_nonneg_left (hZn z) hc0.le
          _ = 1 := inv_mul_cancel₀ hne
      have hdiv' : ∀ z, rdiv (c • Z) z = c * rdiv Z z := fun z ↦ by
        have := rdiv_smul' (E := 𝔼 n) (g := fun _ : M ↦ c) (X := Z) (x := z)
          ((hZt.1.of_le (by simp)) z |>.mdifferentiableAt one_ne_zero) mdifferentiableAt_const
        rw [rgrad_const] at this
        have e : ((fun _ : M ↦ c) • Z) = c • Z := rfl
        rw [e] at this
        simpa using this
      have hle : ENNReal.ofReal (∫ z, f z * rdiv (c • Z) z ∂μ) ≤
          ⨆ (Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn A Y) (_ : ∀ z, ‖Y z‖ ≤ 1),
            ENNReal.ofReal (∫ z, f z * rdiv Y z ∂μ) :=
        le_iSup₂_of_le (c • Z) hZ'test (le_iSup_of_le hZ'n le_rfl)
      have hrel : ∫ z, f z * rdiv Z z ∂μ = (1 + η) * ∫ z, f z * rdiv (c • Z) z ∂μ := by
        simp_rw [hdiv']
        rw [← integral_const_mul]
        congr 1; funext z
        simp only [hc]
        field_simp
      rw [hrel, ENNReal.ofReal_mul (by linarith)]
      exact mul_le_mul_right hle _
    calc ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ) ≤ ENNReal.ofReal (∫ z, f z * rdiv Z z ∂μ + ε) :=
          ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal (∫ z, f z * rdiv Z z ∂μ) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add hZ' le_rfl
  · intro F hF x hx
    have hz : ∀ a, h a x = 0 := fun a ↦ by
      by_contra hne
      have hxW : x ∈ W a := by
        by_contra hn
        exact hne (hhW a x hn)
      have hnz : ¬ ∀ z, ψ a z * f z = 0 := fun hz ↦ hne (hhz a hz x)
      push Not at hnz
      obtain ⟨z, hz⟩ := hnz
      have hzW : z ∈ W a := by
        by_contra hn
        exact hz (by simp [image_eq_zero_of_notMem_tsupport (fun ht ↦ hn (hψ a ht))])
      have hzF : z ∈ F := by
        by_contra hn
        exact hz (by simp [hF z hn])
      have h1 := hx z hzF
      have h2 : edist x z < 1 := calc
        edist x z ≤ edist x (c a) + edist (c a) z := edist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add (hWb a hxW) (by rw [edist_comm]; exact hWb a hzW)
        _ = 1 := ENNReal.add_halves 1
      exact absurd h1 (not_le.2 h2)
    simp [hu, hz]

end RicciGeometry
