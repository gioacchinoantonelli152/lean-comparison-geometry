module

public import RicciGeometry.HeatMinimal.LocalTupleAux

/-!
# The local tuple estimate

`localTuple_estimate`: a domain-independent interior `C^m` estimate for weak tuples
`(u_0, …, u_J)` on a Euclidean ball `B = ball y₀ ε` (`div (A ∇u_j) = a u_{j+1}` weakly, `A` smooth
uniformly elliptic on compacts, `a` smooth). The first entry `u_0` has a `C^m` representative on
`ball y₀ ρ` whose derivatives up to order `m` are bounded on `closedBall y₀ ρ` by
`C Σ_j (‖u_j‖_{L²(B)} + ‖G_j‖_{L²(B)})`, where `J` and `C` depend only on `A`, `a`, the radii and `m`.

Proof: regularity by the iterated two-derivative gain (`hmLT_rep`); the bound by the closed graph
lemma `heatEigD_abstract` on the Banach space `hmLTSub` of weak tuples with `L²(B)` entries.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RicciGeometry

open IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The entries of a point of the product, as a tuple of functions (zero beyond `J`). -/
def hmLTU {y₀ : 𝔼 n} {ε : ℝ} {J : ℕ} (x : hmLTProd n y₀ ε J) : ℕ → (𝔼 n) → ℝ :=
  fun j ↦ if h : j < J + 1 then ⇑(x.1 ⟨j, h⟩) else 0

/-- The gradient entries of a point of the product (zero beyond `J`). -/
def hmLTG {y₀ : 𝔼 n} {ε : ℝ} {J : ℕ} (x : hmLTProd n y₀ ε J) : ℕ → (𝔼 n) → (𝔼 n) :=
  fun j ↦ if h : j < J + 1 then ⇑(x.2 ⟨j, h⟩) else 0

theorem hmLT_memLpLoc {E : Type*} [NormedAddCommGroup E] {y₀ : 𝔼 n} {ε : ℝ} {f : (𝔼 n) → E}
    (hf : MemLp f 2 (volume.restrict (ball y₀ ε))) : MemLpLoc (ball y₀ ε) 2 f :=
  fun _ hK _ ↦ hf.mono_measure (Measure.restrict_mono hK le_rfl)

/-- Elements of the space of weak tuples are weak tuples. -/
theorem hmLT_isWeakTuple_of_mem {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} {a : (𝔼 n) → ℝ} {y₀ : 𝔼 n}
    {ε : ℝ} {J : ℕ} (hA : ContinuousOn A (ball y₀ ε)) (ha : ContinuousOn a (ball y₀ ε))
    {x : hmLTProd n y₀ ε J} (hx : x ∈ hmLTSet A a y₀ ε J) :
    IsWeakTuple A a (ball y₀ ε) J (hmLTU x) (hmLTG x) := by
  refine ⟨fun j hj v ↦ ?_, fun j hj ψ hψ ↦ ?_⟩
  · have hj' : j < J + 1 := by omega
    simp only [hmLTU, hmLTG, hj', ↓reduceDIte]
    have hu := hmLT_memLpLoc (Lp.memLp (x.1 ⟨j, hj'⟩))
    have hG := hmLT_memLpLoc (Lp.memLp (x.2 ⟨j, hj'⟩))
    refine ⟨(hu.mono_exponent one_le_two).locallyIntegrableOn isOpen_ball,
      ((hG.inner_const v).mono_exponent one_le_two).locallyIntegrableOn isOpen_ball,
      fun ψ hψ ↦ ?_⟩
    obtain ⟨h1L, h10⟩ := hmLT_test1 hψ v
    obtain ⟨h2L, h20⟩ := hmLT_test2 hψ v
    have e := hx.1 ⟨j, hj'⟩ v ψ hψ (h1L.toLp _) (h2L.toLp _) h1L.coeFn_toLp h2L.coeFn_toLp
    rw [hmLT_inner_eq _ _ EventuallyEq.rfl h1L.coeFn_toLp h10,
      hmLT_inner_eq _ _ EventuallyEq.rfl h2L.coeFn_toLp h20] at e
    have e1 : ∫ y, ⟪(x.1 ⟨j, hj'⟩) y, fderiv ℝ ψ y v⟫ = ∫ y, (x.1 ⟨j, hj'⟩) y * fderiv ℝ ψ y v :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [Real.inner_apply])
    have e2 : ∫ y, ⟪(x.2 ⟨j, hj'⟩) y, ψ y • v⟫ = ∫ y, ⟪(x.2 ⟨j, hj'⟩) y, v⟫ * ψ y :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [real_inner_smul_right]; ring)
    rw [e1, e2] at e
    linarith
  · have hj1 : j < J + 1 := by omega
    have hj2 : j + 1 < J + 1 := by omega
    simp only [hmLTU, hmLTG, hj1, hj2, ↓reduceDIte]
    obtain ⟨h3L, h30⟩ := hmLT_test3 hA hψ
    obtain ⟨h4L, h40⟩ := hmLT_test4 ha hψ
    have e := hx.2 j hj ψ hψ (h3L.toLp _) (h4L.toLp _) h3L.coeFn_toLp h4L.coeFn_toLp
    rw [hmLT_inner_eq _ _ EventuallyEq.rfl h3L.coeFn_toLp h30,
      hmLT_inner_eq _ _ EventuallyEq.rfl h4L.coeFn_toLp h40] at e
    have e3 : ∫ y, ⟪(x.2 ⟨j, hj1⟩) y, ContinuousLinearMap.adjoint (A y) (gradient ψ y)⟫ =
        ∫ y, ⟪A y ((x.2 ⟨j, hj1⟩) y), gradient ψ y⟫ :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by
        simp only [ContinuousLinearMap.adjoint_inner_right])
    have e4 : ∫ y, ⟪(x.1 ⟨j + 1, hj2⟩) y, a y * ψ y⟫ = ∫ y, a y * (x.1 ⟨j + 1, hj2⟩) y * ψ y :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [Real.inner_apply]; ring)
    rw [e3, e4] at e
    linarith

/-- The point of the product given by a tuple with `L²(B)` entries. -/
def hmLTOf {y₀ : 𝔼 n} {ε : ℝ} {J : ℕ} (u : ℕ → (𝔼 n) → ℝ) (G : ℕ → (𝔼 n) → (𝔼 n))
    (hL : ∀ j ≤ J, MemLp (u j) 2 (volume.restrict (ball y₀ ε)) ∧
      MemLp (G j) 2 (volume.restrict (ball y₀ ε))) : hmLTProd n y₀ ε J :=
  (fun j ↦ (hL j.1 (Nat.lt_succ_iff.1 j.2)).1.toLp (u j),
    fun j ↦ (hL j.1 (Nat.lt_succ_iff.1 j.2)).2.toLp (G j))

/-- Weak tuples with `L²(B)` entries are elements of the space of weak tuples. -/
theorem hmLT_mem_of_isWeakTuple {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} {a : (𝔼 n) → ℝ} {y₀ : 𝔼 n}
    {ε : ℝ} {J : ℕ} {u : ℕ → (𝔼 n) → ℝ} {G : ℕ → (𝔼 n) → (𝔼 n)}
    (hA : ContinuousOn A (ball y₀ ε)) (ha : ContinuousOn a (ball y₀ ε))
    (ht : IsWeakTuple A a (ball y₀ ε) J u G)
    (hL : ∀ j ≤ J, MemLp (u j) 2 (volume.restrict (ball y₀ ε)) ∧
      MemLp (G j) 2 (volume.restrict (ball y₀ ε))) :
    hmLTOf u G hL ∈ hmLTSet A a y₀ ε J := by
  refine ⟨fun j v ψ hψ φ₁ φ₂ h1 h2 ↦ ?_, fun j hj ψ hψ φ₃ φ₄ h3 h4 ↦ ?_⟩
  · have hjJ : j.1 ≤ J := Nat.lt_succ_iff.1 j.2
    simp only [hmLTOf]
    rw [hmLT_inner_eq (f' := u j) _ _ (MemLp.coeFn_toLp _) h1 (hmLT_test1 hψ v).2,
      hmLT_inner_eq (f' := G j) _ _ (MemLp.coeFn_toLp _) h2 (hmLT_test2 hψ v).2]
    have e := ((ht.1 j.1 hjJ) v).2.2 ψ hψ
    have e1 : ∫ y, ⟪u j y, fderiv ℝ ψ y v⟫ = ∫ y, u j y * fderiv ℝ ψ y v :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [Real.inner_apply])
    have e2 : ∫ y, ⟪G j y, ψ y • v⟫ = ∫ y, ⟪G j y, v⟫ * ψ y :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [real_inner_smul_right]; ring)
    rw [e1, e2, e]
    ring
  · simp only [hmLTOf]
    rw [hmLT_inner_eq (f' := G j) _ _ (MemLp.coeFn_toLp _) h3 (hmLT_test3 hA hψ).2,
      hmLT_inner_eq (f' := u (j + 1)) _ _ (MemLp.coeFn_toLp _) h4 (hmLT_test4 ha hψ).2]
    have e := ht.2 j hj ψ hψ
    have e3 : ∫ y, ⟪G j y, ContinuousLinearMap.adjoint (A y) (gradient ψ y)⟫ =
        ∫ y, ⟪A y (G j y), gradient ψ y⟫ :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by
        simp only [ContinuousLinearMap.adjoint_inner_right])
    have e4 : ∫ y, ⟪u (j + 1) y, a y * ψ y⟫ = ∫ y, a y * u (j + 1) y * ψ y :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [Real.inner_apply]; ring)
    rw [e3, e4, e]
    ring

/-- **Local tuple estimate.** On a Euclidean ball `B = ball y₀ ε`, with `A` smooth and
uniformly elliptic on compact subsets and `a` smooth, there are `J` and `C` such that for every
weak tuple `(u_j, G_j)_{j ≤ J}` (`G_j` the weak gradient of `u_j`, `div (A G_j) = a u_{j+1}` weakly
for `j < J`) with `L²(B)` entries, `u 0` has a `C^m` representative `f` on `ball y₀ ρ` with
`‖D^i f‖ ≤ C Σ_{j ≤ J} (‖u_j‖_{L²(B)} + ‖G_j‖_{L²(B)})` on `closedBall y₀ ρ` for all `i ≤ m`. -/
theorem localTuple_estimate {A : (𝔼 n) → (𝔼 n) →L[ℝ] (𝔼 n)} {a : (𝔼 n) → ℝ} {y₀ : 𝔼 n}
    {ε ρ : ℝ} (hA : ContDiffOn ℝ ∞ A (ball y₀ ε))
    (hell : ∀ K ⊆ ball y₀ ε, IsCompact K →
      ∃ c > 0, ∀ x ∈ K, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫)
    (ha : ContDiffOn ℝ ∞ a (ball y₀ ε)) (hρ : 0 < ρ) (hρε : ρ < ε) (m : ℕ) :
    ∃ (J : ℕ) (C : ℝ), ∀ (u : ℕ → (𝔼 n) → ℝ) (G : ℕ → (𝔼 n) → (𝔼 n)),
      IsWeakTuple A a (ball y₀ ε) J u G →
      (∀ j ≤ J, MemLp (u j) 2 (volume.restrict (ball y₀ ε)) ∧
        MemLp (G j) 2 (volume.restrict (ball y₀ ε))) →
      ∃ f : (𝔼 n) → ℝ, ContDiff ℝ m f ∧ (∀ᵐ y, y ∈ ball y₀ ρ → f y = u 0 y) ∧
        ∀ i ≤ m, ∀ y ∈ closedBall y₀ ρ, ‖iteratedFDeriv ℝ i f y‖ ≤
          C * ∑ j ∈ Finset.range (J + 1),
            ((eLpNorm (u j) 2 (volume.restrict (ball y₀ ε))).toReal +
             (eLpNorm (G j) 2 (volume.restrict (ball y₀ ε))).toReal) := by
  have hs0 : 0 < (ρ + ε) / 2 := by linarith
  have hρs : ρ < (ρ + ε) / 2 := by linarith
  have hsε : (ρ + ε) / 2 < ε := by linarith
  have hsB : ball y₀ ((ρ + ε) / 2) ⊆ ball y₀ ε := ball_subset_ball hsε.le
  have : CompleteSpace (hmLTSub A a y₀ ε (n + 1 + m)) :=
    (hmLTSub_isClosed A a y₀ ε (n + 1 + m)).completeSpace_coe
  let uA : hmLTSub A a y₀ ε (n + 1 + m) → (𝔼 n) → ℝ :=
    fun x ↦ ⇑((x : hmLTProd n y₀ ε (n + 1 + m)).1 ⟨0, Nat.succ_pos _⟩)
  have hlin : ∀ (g h : hmLTSub A a y₀ ε (n + 1 + m)) (c : ℝ), ∀ᵐ y, y ∈ ball y₀ ((ρ + ε) / 2) →
      uA (g + c • h) y = uA g y + c * uA h y := by
    intro g h c
    have h1 : ∀ᵐ y ∂(volume.restrict (ball y₀ ε)), uA (g + c • h) y = uA g y + c * uA h y := by
      simp only [uA, Submodule.coe_add, Submodule.coe_smul, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply]
      filter_upwards [Lp.coeFn_add ((g : hmLTProd n y₀ ε (n + 1 + m)).1 ⟨0, Nat.succ_pos _⟩)
        (c • (h : hmLTProd n y₀ ε (n + 1 + m)).1 ⟨0, Nat.succ_pos _⟩),
        Lp.coeFn_smul c ((h : hmLTProd n y₀ ε (n + 1 + m)).1 ⟨0, Nat.succ_pos _⟩)] with y h1 h2
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 h1] with y hy hyB
    exact hy (hsB hyB)
  have hconv : ∀ (g : ℕ → hmLTSub A a y₀ ε (n + 1 + m)) (x : hmLTSub A a y₀ ε (n + 1 + m)),
      Tendsto g atTop (𝓝 x) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y, y ∈ ball y₀ ((ρ + ε) / 2) →
        Tendsto (fun k ↦ uA (g (φ k)) y) atTop (𝓝 (uA x y)) := by
    intro g x hg
    have h1 : Tendsto (fun k ↦ (g k : hmLTProd n y₀ ε (n + 1 + m)).1 ⟨0, Nat.succ_pos _⟩) atTop
        (𝓝 ((x : hmLTProd n y₀ ε (n + 1 + m)).1 ⟨0, Nat.succ_pos _⟩)) :=
      ((((continuous_apply _).comp (continuous_fst.comp continuous_subtype_val))).tendsto x).comp
        hg
    have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1
    have h3 : TendstoInMeasure (volume.restrict (ball y₀ ε))
        (fun k ↦ ⇑((g k : hmLTProd n y₀ ε (n + 1 + m)).1 ⟨0, Nat.succ_pos _⟩)) atTop
        ⇑((x : hmLTProd n y₀ ε (n + 1 + m)).1 ⟨0, Nat.succ_pos _⟩) :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h2
    obtain ⟨ns, hns, hae⟩ := h3.exists_seq_tendsto_ae
    refine ⟨ns, hns, ?_⟩
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hae] with y hy hyB
    exact hy (hsB hyB)
  have hrepX : ∀ x : hmLTSub A a y₀ ε (n + 1 + m), ∃ f, heatEigDRep uA y₀ ((ρ + ε) / 2) m x f := by
    intro x
    have ht := hmLT_isWeakTuple_of_mem hA.continuousOn ha.continuousOn x.2
    have hLx : ∀ j ≤ n + 1 + m,
        MemLpLoc (ball y₀ ε) 2 (hmLTU (x : hmLTProd n y₀ ε (n + 1 + m)) j) ∧
        MemLpLoc (ball y₀ ε) 2 (hmLTG (x : hmLTProd n y₀ ε (n + 1 + m)) j) := by
      intro j hj
      have hj' : j < n + 1 + m + 1 := by omega
      simp only [hmLTU, hmLTG, hj', ↓reduceDIte]
      exact ⟨hmLT_memLpLoc (Lp.memLp _), hmLT_memLpLoc (Lp.memLp _)⟩
    obtain ⟨f, hf, hae⟩ := hmLT_rep m hA hell ha ht hLx hs0 hsε
    refine ⟨f, hf, ?_⟩
    simpa only [hmLTU, Nat.succ_pos (n + 1 + m), ↓reduceDIte] using hae
  have hb : ∀ i ∈ Finset.range (m + 1), ∃ C : ℝ, 0 ≤ C ∧ ∀ g f,
      heatEigDRep uA y₀ ((ρ + ε) / 2) i g f → ∀ y ∈ closedBall y₀ ρ,
        ‖iteratedFDeriv ℝ i f y‖ ≤ C * ‖g‖ := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact heatEigD_abstract uA y₀ hρ hρs hlin hconv i fun g ↦
      (hrepX g).imp fun f hf ↦ hf.of_le hi'
  choose! Cf hCf0 hCf using hb
  refine ⟨n + 1 + m, ∑ i ∈ Finset.range (m + 1), Cf i, fun u G ht hL ↦ ?_⟩
  set S := ∑ j ∈ Finset.range (n + 1 + m + 1),
    ((eLpNorm (u j) 2 (volume.restrict (ball y₀ ε))).toReal +
     (eLpNorm (G j) 2 (volume.restrict (ball y₀ ε))).toReal) with hSdef
  have hterm : ∀ j, 0 ≤ (eLpNorm (u j) 2 (volume.restrict (ball y₀ ε))).toReal +
      (eLpNorm (G j) 2 (volume.restrict (ball y₀ ε))).toReal := fun j ↦
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hterm j
  have hLloc : ∀ j ≤ n + 1 + m, MemLpLoc (ball y₀ ε) 2 (u j) ∧ MemLpLoc (ball y₀ ε) 2 (G j) :=
    fun j hj ↦ ⟨hmLT_memLpLoc (hL j hj).1, hmLT_memLpLoc (hL j hj).2⟩
  obtain ⟨f, hf, hae⟩ := hmLT_rep m hA hell ha ht hLloc hs0 hsε
  let xu : hmLTSub A a y₀ ε (n + 1 + m) :=
    ⟨hmLTOf u G hL, hmLT_mem_of_isWeakTuple hA.continuousOn ha.continuousOn ht hL⟩
  have hrep : ∀ i ≤ m, heatEigDRep uA y₀ ((ρ + ε) / 2) i xu f := by
    intro i hi
    refine ⟨hf.of_le (by exact_mod_cast hi), ?_⟩
    have h0 := (ae_restrict_iff' measurableSet_ball).1 ((hL 0 (Nat.zero_le _)).1.coeFn_toLp)
    filter_upwards [hae, h0] with y h1 h2 hyB
    rw [h1 hyB]
    exact (h2 (hsB hyB)).symm
  have hxS : ‖xu‖ ≤ S := by
    show ‖hmLTOf u G hL‖ ≤ S
    have hmem : ∀ j : Fin (n + 1 + m + 1), j.1 ∈ Finset.range (n + 1 + m + 1) := fun j ↦
      Finset.mem_range.2 j.2
    refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hS0).2 fun j ↦ ?_,
      (pi_norm_le_iff_of_nonneg hS0).2 fun j ↦ ?_⟩
    · calc ‖(hmLTOf u G hL).1 j‖ = (eLpNorm (u j) 2 (volume.restrict (ball y₀ ε))).toReal :=
            Lp.norm_toLp (u j) (hL j.1 (Nat.lt_succ_iff.1 j.2)).1
        _ ≤ _ := le_add_of_nonneg_right ENNReal.toReal_nonneg
        _ ≤ S := Finset.single_le_sum (fun k _ ↦ hterm k) (hmem j)
    · calc ‖(hmLTOf u G hL).2 j‖ = (eLpNorm (G j) 2 (volume.restrict (ball y₀ ε))).toReal :=
            Lp.norm_toLp (G j) (hL j.1 (Nat.lt_succ_iff.1 j.2)).2
        _ ≤ _ := le_add_of_nonneg_left ENNReal.toReal_nonneg
        _ ≤ S := Finset.single_le_sum (fun k _ ↦ hterm k) (hmem j)
  refine ⟨f, hf, ?_, fun i hi y hy ↦ ?_⟩
  · filter_upwards [hae] with y h hy
    exact h (ball_subset_ball hρs.le hy)
  · have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
    have h2 : Cf i ≤ ∑ i ∈ Finset.range (m + 1), Cf i :=
      Finset.single_le_sum (fun k hk ↦ hCf0 k hk) hi'
    calc ‖iteratedFDeriv ℝ i f y‖ ≤ Cf i * ‖xu‖ := hCf i hi' xu f (hrep i hi) y hy
      _ ≤ Cf i * S := mul_le_mul_of_nonneg_left hxS (hCf0 i hi')
      _ ≤ (∑ i ∈ Finset.range (m + 1), Cf i) * S := mul_le_mul_of_nonneg_right h2 hS0

end RicciGeometry
