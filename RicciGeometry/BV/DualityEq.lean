module

public import RicciGeometry.BV.DualityPartition
public import RicciGeometry.BV.DualityLimit
public import RicciGeometry.BV.InnerRegular
public import RicciGeometry.BV.Lsc
public import RicciGeometry.BV.LipschitzVariation
public import RicciGeometry.Analysis.StrongMaxBarrierAux2

/-!
# The duality formula, both halves, and the global strict approximation

For a connected Riemannian manifold
with Riemannian volume `μ`, `f ∈ L¹_loc` and `A` open:

* `tvOpen_eq_iSup_integral_mul_rdiv`: `|Df|(A) = sup { ∫ f div X : X ∈ 𝔛_c(A), |X| ≤ 1 }`
  in `[0, ∞]` (the supremum of the `ofReal`s); `tvOpen_univ_eq_iSup_integral_mul_rdiv` is the case
  `A = M`; `tvOpen_eq_iSup_integral_mul_rdiv_C1` is the `C¹` sandwich;
* `exists_smooth_strict_approx`: there are smooth `u_k → f` in `L¹(M)` with
  `∫ |∇u_k| → |Df|(M)`; `exists_smooth_strict_approx_of_support` adds the support control.

The "≥" direction uses the partition assembly `exists_smooth_partition_approx`, smooth
duality and lower semicontinuity (`tvOpen_le_liminf`); the "≤" direction is
`ofReal_integral_mul_rdiv_le_tvOpen`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {A : Set M}

section Limits

/-- `ofReal (1 + 1/(k+1)) * L + ofReal (1/(k+1)) → L` for `L ≠ ⊤`. -/
theorem tendsto_ofReal_one_add_mul_add {L : ℝ≥0∞} (hL : L ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) * L +
      ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 L) := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1))) atTop (𝓝 1) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).add h0)
    rwa [add_zero, ENNReal.ofReal_one] at h
  have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h0
  simpa using (ENNReal.Tendsto.mul_const h1 (Or.inr hL)).add h2

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] in
/-- A smooth function is locally integrable. -/
theorem locallyIntegrable_of_cmdiff {u : M → ℝ} (hu : CMDiff ∞ u) (μ : Measure M) [IsLocallyFiniteMeasure μ] :
    LocallyIntegrable u μ :=
  hu.continuous.locallyIntegrable

end Limits

/-- **The "≥" half of the duality formula**: `|Df|(A) ≤ sup { ∫ f div X : X ∈ 𝔛_c(A), |X| ≤ 1 }`. -/
theorem tvOpen_le_iSup_integral_mul_rdiv (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyIntegrable f μ) :
    tvOpen n μ f A ≤ ⨆ (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn A X)
      (_ : ∀ z, ‖X z‖ ≤ 1), ENNReal.ofReal (∫ z, f z * rdiv X z ∂μ) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set L := ⨆ (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn A X)
    (_ : ∀ z, ‖X z‖ ≤ 1), ENNReal.ofReal (∫ z, f z * rdiv X z ∂μ) with hL
  rw [tvOpen_eq_iSup_relCompact hμ hf hA]
  refine iSup_le fun A' ↦ iSup_le fun hA'o ↦ iSup_le fun hA'c ↦ iSup_le fun hA'A ↦ ?_
  by_cases hLtop : L = ⊤
  · rw [hLtop]; exact le_top
  set s := closure A' with hs
  have hsA : s ⊆ A := hA'A
  have hex : ∀ k : ℕ, ∃ u : M → ℝ, CMDiff ∞ u ∧
      ∫⁻ z in s, ‖u z - f z‖ₑ ∂μ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      (∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn (interior s) X → (∀ z, ‖X z‖ ≤ 1) →
        ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ) ≤ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) * L +
          ENNReal.ofReal (1 / ((k : ℝ) + 1))) ∧
      ∀ F : Set M, (∀ y ∉ F, f y = 0) → ∀ x, (∀ y ∈ F, 1 ≤ edist x y) → u x = 0 := fun k ↦
    exists_smooth_partition_approx hμ hA isClosed_closure hsA hf (by positivity) (by positivity)
  choose u hus hL1 hdual _hsup using hex
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hconv : ∀ K ⊆ A', IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖u k x - f x‖ₑ ∂μ) atTop (𝓝 0) := fun K hK _ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun k ↦ (lintegral_mono_set (hK.trans subset_closure)).trans (hL1 k)
  have hb : ∀ k, tvOpen n μ (u k) A' ≤ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) * L +
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦ by
    rw [tvOpen_eq_lintegral_norm_rgrad hμ hA'o (locallyLipschitzOn_of_contMDiff (hus k) A')]
    refine (lintegral_mono_set (hA'o.subset_interior_iff.2 subset_closure)).trans ?_
    refine (lintegral_norm_rgrad_le_iSup hμ isOpen_interior (hus k)).trans ?_
    exact iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hX1 ↦ hdual k X hX hX1
  calc tvOpen n μ f A' ≤ liminf (fun k ↦ tvOpen n μ (u k) A') atTop :=
        tvOpen_le_liminf hA'o (fun k ↦ locallyIntegrable_of_cmdiff (hus k) μ) hconv
    _ ≤ liminf (fun k : ℕ ↦ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) * L +
          ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop :=
        liminf_le_liminf (Eventually.of_forall hb)
    _ = L := (tendsto_ofReal_one_add_mul_add hLtop).liminf_eq

/-- **Duality formula after Definition 6.8 (p. 33), both halves, on every open set**. -/
theorem tvOpen_eq_iSup_integral_mul_rdiv (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyIntegrable f μ) :
    tvOpen n μ f A = ⨆ (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn A X)
      (_ : ∀ z, ‖X z‖ ≤ 1), ENNReal.ofReal (∫ z, f z * rdiv X z ∂μ) := by
  refine le_antisymm (tvOpen_le_iSup_integral_mul_rdiv hμ hA hf) ?_
  refine iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hX1 ↦ ?_
  obtain ⟨hXs, K, hK, hKA, hXK⟩ := hX
  exact ofReal_integral_mul_rdiv_le_tvOpen hμ hA hK hKA hf (hXs.of_le (by simp)) hXK hX1

/-- **The printed case `A = M`** of the duality formula. -/
theorem tvOpen_univ_eq_iSup_integral_mul_rdiv (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : LocallyIntegrable f μ) :
    tvOpen n μ f univ = ⨆ (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn univ X)
      (_ : ∀ z, ‖X z‖ ≤ 1), ENNReal.ofReal (∫ z, f z * rdiv X z ∂μ) :=
  tvOpen_eq_iSup_integral_mul_rdiv hμ isOpen_univ hf

/-- **The `C¹` sandwich**: the supremum over `C¹` fields with compact support in `A` and `|X| ≤ 1`
is also `|Df|(A)`. -/
theorem tvOpen_eq_iSup_integral_mul_rdiv_C1 (hμ : IsRiemannianVolume n M μ) (hA : IsOpen A)
    {f : M → ℝ} (hf : LocallyIntegrable f μ) :
    tvOpen n μ f A = ⨆ (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : CMDiff 1 (T% X))
      (_ : ∃ S : Set M, IsCompact S ∧ S ⊆ A ∧ ∀ z ∉ S, X z = 0) (_ : ∀ z, ‖X z‖ ≤ 1),
      ENNReal.ofReal (∫ z, f z * rdiv X z ∂μ) := by
  refine le_antisymm ?_ ?_
  · rw [tvOpen_eq_iSup_integral_mul_rdiv hμ hA hf]
    refine iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hX1 ↦ ?_
    exact le_iSup_of_le X (le_iSup_of_le (hX.1.of_le (by simp)) (le_iSup_of_le
      (let ⟨K, hK, hKA, hXK⟩ := hX.2; ⟨K, hK, hKA, hXK⟩) (le_iSup_of_le hX1 le_rfl)))
  · refine iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun ⟨S, hS, hSA, hXS⟩ ↦ iSup_le fun hX1 ↦ ?_
    exact ofReal_integral_mul_rdiv_le_tvOpen hμ hA hS hSA hf hX hXS hX1

/-- **Global strict smooth approximation with support control** (supporting form):
if `f = 0` off `F`, every `u k` vanishes at the points at distance `≥ 1` from `F`. -/
theorem exists_smooth_strict_approx_of_support (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : LocallyIntegrable f μ) :
    ∃ u : ℕ → M → ℝ, (∀ k, CMDiff ∞ (u k)) ∧
      Tendsto (fun k ↦ ∫⁻ x, ‖u k x - f x‖ₑ ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) atTop
        (𝓝 (tvOpen n μ f univ)) ∧
      ∀ F : Set M, (∀ y ∉ F, f y = 0) → ∀ k x, (∀ y ∈ F, 1 ≤ edist x y) → u k x = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hLeq := tvOpen_univ_eq_iSup_integral_mul_rdiv hμ hf
  set L := tvOpen n μ f univ with hL
  have hex : ∀ k : ℕ, ∃ u : M → ℝ, CMDiff ∞ u ∧
      ∫⁻ z in univ, ‖u z - f z‖ₑ ∂μ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      (∀ X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x, IsTestFieldOn (interior (univ : Set M)) X →
        (∀ z, ‖X z‖ ≤ 1) →
        ENNReal.ofReal (∫ z, u z * rdiv X z ∂μ) ≤ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) *
          (⨆ (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (_ : IsTestFieldOn univ X)
            (_ : ∀ z, ‖X z‖ ≤ 1), ENNReal.ofReal (∫ z, f z * rdiv X z ∂μ)) +
          ENNReal.ofReal (1 / ((k : ℝ) + 1))) ∧
      ∀ F : Set M, (∀ y ∉ F, f y = 0) → ∀ x, (∀ y ∈ F, 1 ≤ edist x y) → u x = 0 := fun k ↦
    exists_smooth_partition_approx hμ isOpen_univ isClosed_univ (subset_refl _) hf
      (by positivity) (by positivity)
  choose u hus hL1 hdual hsup using hex
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hL1' : Tendsto (fun k ↦ ∫⁻ x, ‖u k x - f x‖ₑ ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun k ↦ by simpa using hL1 k
  have hb : ∀ k, ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ ≤
      ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) * L + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    fun k ↦ by
      rw [hLeq]
      have h1 := lintegral_norm_rgrad_le_iSup (A := univ) hμ isOpen_univ (hus k)
      rw [Measure.restrict_univ] at h1
      refine h1.trans ?_
      exact iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hX1 ↦ hdual k X (by simpa using hX) hX1
  have hlow : L ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) atTop := by
    have h1 := tvOpen_le_liminf (n := n) (A := univ) (μ := μ) isOpen_univ (F := u) (f := f)
      (fun k ↦ locallyIntegrable_of_cmdiff (hus k) μ) (fun K _ _ ↦
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1' (fun _ ↦ zero_le)
          fun k ↦ setLIntegral_le_lintegral _ _)
    refine h1.trans (liminf_le_liminf (Eventually.of_forall fun k ↦ ?_))
    rw [tvOpen_eq_lintegral_norm_rgrad hμ isOpen_univ (locallyLipschitzOn_of_contMDiff (hus k) univ),
      Measure.restrict_univ]
  have hup : limsup (fun k ↦ ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) atTop ≤ L := by
    by_cases hLtop : L = ⊤
    · rw [hLtop]; exact le_top
    exact (limsup_le_limsup (Eventually.of_forall hb)).trans
      (tendsto_ofReal_one_add_mul_add hLtop).limsup_eq.le
  exact ⟨u, hus, hL1', tendsto_of_le_liminf_of_limsup_le hlow hup,
    fun F hF k x hx ↦ hsup k F hF x hx⟩

/-- **Global strict smooth approximation** (Meyers–Serrin for `|Df|(M)`). -/
theorem exists_smooth_strict_approx (hμ : IsRiemannianVolume n M μ) {f : M → ℝ}
    (hf : LocallyIntegrable f μ) :
    ∃ u : ℕ → M → ℝ, (∀ k, CMDiff ∞ (u k)) ∧
      Tendsto (fun k ↦ ∫⁻ x, ‖u k x - f x‖ₑ ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ) atTop
        (𝓝 (tvOpen n μ f univ)) :=
  let ⟨u, h1, h2, h3, _⟩ := exists_smooth_strict_approx_of_support hμ hf
  ⟨u, h1, h2, h3⟩

end RicciGeometry
