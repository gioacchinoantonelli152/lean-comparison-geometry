module

public import RicciGeometry.BV.Joining

/-!
# The joining lemma for `|Df|`

`tvOpen_union_le`: for `A' ⋐ A` and `B' ⋐ B` open, `|Df|(A' ∪ B') ≤ |Df|(A) + |Df|(B)` for `f ∈ L¹_loc`.
Proof: glue admissible sequences `u_k` on `A`, `v_k` on `B` by a Lipschitz cutoff `φ`, `φ = 1` near `closure A'`,
`tsupport φ ⊆ A`: `w_k = φ u_k + (1 - φ) v_k`.

Reading: `M` connected, `μ` a Riemannian volume (Rademacher).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Lip

/-- A bounded Lipschitz factor times a function Lipschitz on `t` is Lipschitz on `t ∩ B(x, 1)` for `x ∈ t`
(the function is bounded there by `‖g x‖ + Lip g`). -/
theorem exists_lipschitzOnWith_mul_ball {α : Type*} [PseudoEMetricSpace α] {φ g : α → ℝ} {Kφ Kg : ℝ≥0}
    {t : Set α} {x : α} (hφ : LipschitzWith Kφ φ) (hφb : ∀ y, |φ y| ≤ 1)
    (hg : LipschitzOnWith Kg g t) (hx : x ∈ t) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun y ↦ φ y * g y) (t ∩ Metric.eball x 1) := by
  have hb : ‖g x‖ₑ + Kg ≠ ⊤ := ENNReal.add_ne_top.2 ⟨enorm_ne_top, ENNReal.coe_ne_top⟩
  refine ⟨Kg + (‖g x‖ₑ + Kg).toNNReal * Kφ, fun y hy z hz ↦ ?_⟩
  have hφe : ∀ w, ‖φ w‖ₑ ≤ 1 := fun w ↦ by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.2 (hφb w)
  have hzb : ‖g z‖ₑ ≤ ‖g x‖ₑ + Kg := by
    have h1 : ‖g z - g x‖ₑ ≤ Kg * edist z x := by
      rw [← edist_eq_enorm_sub]; exact hg hz.1 hx
    have h2 : edist z x ≤ 1 := (Metric.mem_eball.1 hz.2).le
    calc ‖g z‖ₑ = ‖g x + (g z - g x)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖g x‖ₑ + ‖g z - g x‖ₑ := enorm_add_le _ _
      _ ≤ ‖g x‖ₑ + Kg * 1 := add_le_add le_rfl (h1.trans (mul_le_mul' le_rfl h2))
      _ = ‖g x‖ₑ + Kg := by rw [mul_one]
  have e1 : edist (φ y * g y) (φ y * g z) ≤ Kg * edist y z := by
    rw [edist_eq_enorm_sub, ← mul_sub, enorm_mul]
    have : ‖g y - g z‖ₑ ≤ Kg * edist y z := by rw [← edist_eq_enorm_sub]; exact hg hy.1 hz.1
    calc ‖φ y‖ₑ * ‖g y - g z‖ₑ ≤ 1 * (Kg * edist y z) := mul_le_mul' (hφe y) this
      _ = _ := one_mul _
  have e2 : edist (φ y * g z) (φ z * g z) ≤ (‖g x‖ₑ + Kg) * (Kφ * edist y z) := by
    rw [edist_eq_enorm_sub, ← sub_mul, enorm_mul, mul_comm]
    have : ‖φ y - φ z‖ₑ ≤ Kφ * edist y z := by rw [← edist_eq_enorm_sub]; exact hφ y z
    exact mul_le_mul' hzb this
  calc edist (φ y * g y) (φ z * g z)
      ≤ edist (φ y * g y) (φ y * g z) + edist (φ y * g z) (φ z * g z) := edist_triangle _ _ _
    _ ≤ Kg * edist y z + (‖g x‖ₑ + Kg) * (Kφ * edist y z) := add_le_add e1 e2
    _ = ((Kg + (‖g x‖ₑ + Kg).toNNReal * Kφ : ℝ≥0) : ℝ≥0∞) * edist y z := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_toNNReal hb]; ring

end Lip

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {μ : Measure M} {f : M → ℝ}

/-- Pointwise gradient estimate for the glued function `φ u + (1 - φ) v` at a point where `u`, `v`, `φ`
are differentiable. -/
theorem norm_rgrad_glue_le {φ u v : M → ℝ} {x : M} {L : ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) φ x)
    (hu : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) u x) (hv : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) v x)
    (hφI : φ x ∈ Icc (0 : ℝ) 1) (hL : ‖rgrad (E := 𝔼 n) φ x‖ ≤ L) :
    ‖rgrad (E := 𝔼 n) (fun y ↦ φ y * u y + (1 - φ y) * v y) x‖ ≤
      φ x * ‖rgrad (E := 𝔼 n) u x‖ + (1 - φ x) * ‖rgrad (E := 𝔼 n) v x‖ + |u x - v x| * L := by
  have hfun : (fun y ↦ φ y * u y + (1 - φ y) * v y) =
      (fun y ↦ φ y * (u y - v y)) + v := by
    funext y; simp only [Pi.add_apply]; ring
  have hsub : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (fun y ↦ u y - v y) x := hu.sub hv
  have hmul : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (fun y ↦ φ y * (u y - v y)) x := hφ.mul hsub
  rw [hfun, PDE.rgrad_add hmul hv, rgrad_mul hφ hsub]
  have h2 : rgrad (E := 𝔼 n) (fun y ↦ u y - v y) x = rgrad (E := 𝔼 n) u x - rgrad (E := 𝔼 n) v x :=
    PDE.rgrad_sub hu hv
  rw [h2]
  have h3 : φ x • (rgrad (E := 𝔼 n) u x - rgrad (E := 𝔼 n) v x) + (u x - v x) • rgrad (E := 𝔼 n) φ x +
      rgrad (E := 𝔼 n) v x = φ x • rgrad (E := 𝔼 n) u x + (1 - φ x) • rgrad (E := 𝔼 n) v x +
        (u x - v x) • rgrad (E := 𝔼 n) φ x := by
    module
  rw [h3]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hφI.1]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hφI.2)]
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)


/-- **Joining lemma**: for open `A' ⋐ A`, `B' ⋐ B` (relatively compact with closures inside) and
`f ∈ L¹_loc`, `|Df|(A' ∪ B') ≤ |Df|(A) + |Df|(B)`. -/
theorem tvOpen_union_le (hμ : IsRiemannianVolume n M μ) {A B A' B' : Set M}
    (hA : IsOpen A) (hB : IsOpen B) (hA' : IsOpen A') (hB' : IsOpen B')
    (hA'c : IsCompact (closure A')) (hA'A : closure A' ⊆ A)
    (hB'c : IsCompact (closure B')) (hB'B : closure B' ⊆ B)
    (hf : LocallyIntegrable f μ) :
    tvOpen n μ f (A' ∪ B') ≤ tvOpen n μ f A + tvOpen n μ f B := by
  by_cases hfin : tvOpen n μ f A = ⊤ ∨ tvOpen n μ f B = ⊤
  · rcases hfin with h | h <;> simp [h]
  rw [not_or] at hfin
  obtain ⟨φ, L, hφL, hφI, hφ1, hφc, hφA⟩ := exists_lipschitz_cutoff n hA'c hA hA'A
  have hDm : MeasurableSet (A' ∪ B') := (hA'.union hB').measurableSet
  set D := A' ∪ B' with hD
  set S := tsupport φ ∩ closure B' with hSdef
  have hS : IsCompact S := hφc.inter_right isClosed_closure
  have hSA : S ⊆ A := inter_subset_left.trans hφA
  have hSB : S ⊆ B := inter_subset_right.trans hB'B
  have hφ1' : ∀ x ∈ A', ∀ᶠ y in 𝓝 x, φ y = 1 := fun x hx ↦
    eventually_nhdsSet_iff_forall.1 hφ1 x (subset_closure hx)
  have hφcont : Continuous φ := hφL.continuous
  have htsA : ∀ x, φ x ≠ 0 → x ∈ A := fun x hx ↦ hφA (subset_tsupport φ hx)
  have hφb : ∀ y, |φ y| ≤ 1 := fun y ↦ abs_le.2 ⟨by linarith [(hφI y).1], (hφI y).2⟩
  have hcases : ∀ x ∈ D, ((∀ᶠ y in 𝓝 x, φ y = 1) ∧ x ∈ A) ∨ (x ∉ tsupport φ ∧ x ∈ B) ∨
      (x ∈ S ∧ x ∈ A ∧ x ∈ B) := by
    intro x hx
    by_cases h1 : ∀ᶠ y in 𝓝 x, φ y = 1
    · left
      refine ⟨h1, htsA x ?_⟩
      rw [h1.self_of_nhds]; exact one_ne_zero
    have hxB' : x ∈ B' := hx.resolve_left fun h ↦ h1 (hφ1' x h)
    by_cases h2 : x ∈ tsupport φ
    · exact Or.inr (Or.inr ⟨⟨h2, subset_closure hxB'⟩, hφA h2, hB'B (subset_closure hxB')⟩)
    · exact Or.inr (Or.inl ⟨h2, hB'B (subset_closure hxB')⟩)
  have hηpos : ∀ ε : ℝ≥0, 0 < ε → (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 3 := fun ε hε ↦
    ENNReal.div_pos (by simpa using hε.ne') (by norm_num)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hη := hηpos ε hε
  obtain ⟨u, hu, hut⟩ := exists_isLipApprox_lt (ENNReal.lt_add_right hfin.1 hη.ne')
  obtain ⟨v, hv, hvt⟩ := exists_isLipApprox_lt (ENNReal.lt_add_right hfin.2 hη.ne')
  obtain ⟨w, hw⟩ : ∃ w : ℕ → M → ℝ, ∀ k y, w k y = φ y * u k y + (1 - φ y) * v k y :=
    ⟨fun k y ↦ φ y * u k y + (1 - φ y) * v k y, fun _ _ ↦ rfl⟩
  have hwfun : ∀ k, w k = fun y ↦ φ y * u k y + (1 - φ y) * v k y := fun k ↦ funext (hw k)
  -- local Lipschitz continuity
  have hwL : ∀ k, LocallyLipschitzOn D (w k) := by
    intro k x hx
    rcases hcases x hx with ⟨h1, hxA⟩ | ⟨h2, hxB⟩ | ⟨-, hxA, hxB⟩
    · refine exists_lipschitzOnWith_of_eventuallyEq hA (hu.1 k) hxA ?_
      filter_upwards [h1] with y hy
      simp [hw, hy]
    · have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 h2
      refine exists_lipschitzOnWith_of_eventuallyEq hB (hv.1 k) hxB ?_
      filter_upwards [h0] with y hy
      simp [hw, hy]
    · obtain ⟨Ku, tu, htu, hlu⟩ := hu.1 k hxA
      obtain ⟨Kv, tv, htv, hlv⟩ := hv.1 k hxB
      rw [hA.nhdsWithin_eq hxA] at htu
      rw [hB.nhdsWithin_eq hxB] at htv
      have hxt : x ∈ tu ∩ tv := ⟨mem_of_mem_nhds htu, mem_of_mem_nhds htv⟩
      have hg : LipschitzOnWith (Ku + Kv) (fun y ↦ u k y - v k y) (tu ∩ tv) :=
        (hlu.mono inter_subset_left).sub (hlv.mono inter_subset_right)
      obtain ⟨K, hK⟩ := exists_lipschitzOnWith_mul_ball hφL hφb hg hxt
      refine ⟨K + Kv, tu ∩ tv ∩ Metric.eball x 1, mem_nhdsWithin_of_mem_nhds
        (inter_mem (inter_mem htu htv) (Metric.eball_mem_nhds x one_pos)), ?_⟩
      have : w k = (fun y ↦ φ y * (u k y - v k y)) + v k := by
        funext y; simp only [hw, Pi.add_apply]; ring
      rw [this]
      exact hK.add (hlv.mono (inter_subset_left.trans inter_subset_right))
  -- convergence in `L¹_loc(D)`
  have hone : ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 → ‖a‖ₑ ≤ 1 := fun a ha ↦ by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_one.2 (abs_le.2 ⟨by linarith [ha.1], ha.2⟩)
  have hconv : ∀ C ⊆ D, IsCompact C →
      Tendsto (fun k ↦ ∫⁻ x in C, ‖w k x - f x‖ₑ ∂μ) atTop (𝓝 0) := by
    intro C hCD hC
    have hCa : IsCompact (C ∩ closure A') := hC.inter_right isClosed_closure
    have hCb : IsCompact (C ∩ {y | φ y = 0}) := hC.inter_right (isClosed_eq hφcont continuous_const)
    have hCc : IsCompact (C ∩ S) := hC.inter_right hS.isClosed
    have hCaA : C ∩ closure A' ⊆ A := fun x hx ↦ hA'A hx.2
    have hCbB : C ∩ {y | φ y = 0} ⊆ B := by
      rintro x ⟨hxC, hx0⟩
      have hx0' : φ x = 0 := hx0
      rcases hCD hxC with hx | hx
      · exfalso
        have := (hφ1' x hx).self_of_nhds
        rw [hx0'] at this; exact zero_ne_one this
      · exact hB'B (subset_closure hx)
    have hCcA : C ∩ S ⊆ A := fun x hx ↦ hSA hx.2
    have hCcB : C ∩ S ⊆ B := fun x hx ↦ hSB hx.2
    have hcover : C ⊆ ((C ∩ closure A') ∪ (C ∩ {y | φ y = 0})) ∪ (C ∩ S) := by
      intro x hxC
      rcases hCD hxC with hx | hx
      · exact Or.inl (Or.inl ⟨hxC, subset_closure hx⟩)
      · by_cases h0 : φ x = 0
        · exact Or.inl (Or.inr ⟨hxC, h0⟩)
        · exact Or.inr ⟨hxC, subset_tsupport φ h0, subset_closure hx⟩
    have hbound : ∀ k, ∫⁻ x in C, ‖w k x - f x‖ₑ ∂μ ≤
        (∫⁻ x in C ∩ closure A', ‖u k x - f x‖ₑ ∂μ + ∫⁻ x in C ∩ {y | φ y = 0}, ‖v k x - f x‖ₑ ∂μ) +
          (∫⁻ x in C ∩ S, ‖u k x - f x‖ₑ ∂μ + ∫⁻ x in C ∩ S, ‖v k x - f x‖ₑ ∂μ) := by
      intro k
      calc ∫⁻ x in C, ‖w k x - f x‖ₑ ∂μ
          ≤ ∫⁻ x in ((C ∩ closure A') ∪ (C ∩ {y | φ y = 0})) ∪ (C ∩ S), ‖w k x - f x‖ₑ ∂μ :=
            lintegral_mono_set hcover
        _ ≤ ∫⁻ x in (C ∩ closure A') ∪ (C ∩ {y | φ y = 0}), ‖w k x - f x‖ₑ ∂μ +
              ∫⁻ x in C ∩ S, ‖w k x - f x‖ₑ ∂μ := lintegral_union_le _ _ _
        _ ≤ (∫⁻ x in C ∩ closure A', ‖w k x - f x‖ₑ ∂μ +
              ∫⁻ x in C ∩ {y | φ y = 0}, ‖w k x - f x‖ₑ ∂μ) +
              ∫⁻ x in C ∩ S, ‖w k x - f x‖ₑ ∂μ := add_le_add_left (lintegral_union_le _ _ _) _
        _ ≤ _ := by
          refine add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) ?_
          · refine setLIntegral_congr_fun hCa.measurableSet fun x hx ↦ ?_
            have h1 : φ x = 1 := hφ1.self_of_nhdsSet x hx.2
            simp [hw, h1]
          · refine setLIntegral_congr_fun hCb.measurableSet fun x hx ↦ ?_
            have h0 : φ x = 0 := hx.2
            simp [hw, h0]
          · have hum : AEMeasurable (fun x ↦ u k x - f x) (μ.restrict (C ∩ S)) :=
              (((hu.1 k).continuousOn.mono hCcA).aemeasurable hCc.measurableSet).sub
                (hf.integrableOn_isCompact hCc).aestronglyMeasurable.aemeasurable
            rw [← lintegral_add_left' hum.enorm]
            refine lintegral_mono fun x ↦ ?_
            have hx : w k x - f x = φ x * (u k x - f x) + (1 - φ x) * (v k x - f x) := by
              rw [hw]; ring
            have h1 : (1 - φ x) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 (hφI x).2, by linarith [(hφI x).1]⟩
            rw [hx]
            calc ‖φ x * (u k x - f x) + (1 - φ x) * (v k x - f x)‖ₑ
                ≤ ‖φ x * (u k x - f x)‖ₑ + ‖(1 - φ x) * (v k x - f x)‖ₑ := enorm_add_le _ _
              _ = ‖φ x‖ₑ * ‖u k x - f x‖ₑ + ‖1 - φ x‖ₑ * ‖v k x - f x‖ₑ := by rw [enorm_mul, enorm_mul]
              _ ≤ 1 * ‖u k x - f x‖ₑ + 1 * ‖v k x - f x‖ₑ :=
                  add_le_add (mul_le_mul' (hone _ (hφI x)) le_rfl) (mul_le_mul' (hone _ h1) le_rfl)
              _ = _ := by rw [one_mul, one_mul]
    have t1 := hu.2 _ hCaA hCa
    have t2 := hv.2 _ hCbB hCb
    have t3 := hu.2 _ hCcA hCc
    have t4 := hv.2 _ hCcB hCc
    have hsum := (t1.add t2).add (t3.add t4)
    simp only [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le) hbound
  have happrox : IsLipApprox μ f D w := ⟨hwL, hconv⟩
  -- pointwise estimate of the gradient
  have hpt : ∀ k, ∀ᵐ x ∂μ.restrict D, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (w k) x‖ ≤
      ENNReal.ofReal (φ x * ‖rgrad (E := 𝔼 n) (u k) x‖) +
        ENNReal.ofReal ((1 - φ x) * ‖rgrad (E := 𝔼 n) (v k) x‖) +
          S.indicator (fun y ↦ (L : ℝ≥0∞) * ‖u k y - v k y‖ₑ) x := by
    intro k
    have hdu := (ae_restrict_iff' hA.measurableSet).1
      (ae_mdifferentiableAt_of_locallyLipschitzOn hμ hA (hu.1 k))
    have hdv := (ae_restrict_iff' hB.measurableSet).1
      (ae_mdifferentiableAt_of_locallyLipschitzOn hμ hB (hv.1 k))
    have hdφ : ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) φ x := by
      have := ae_mdifferentiableAt_of_locallyLipschitzOn hμ isOpen_univ
        (hφL.locallyLipschitz.locallyLipschitzOn (s := univ))
      rwa [Measure.restrict_univ] at this
    filter_upwards [ae_restrict_of_ae (hdu.and (hdv.and hdφ)), ae_restrict_mem hDm]
      with x hx hxD
    obtain ⟨hxu, hxv, hxφ⟩ := hx
    rcases hcases x hxD with ⟨h1, hxA⟩ | ⟨h2, hxB⟩ | ⟨hxS, hxA, hxB⟩
    · have hφx : φ x = 1 := h1.self_of_nhds
      have hg : rgrad (E := 𝔼 n) (w k) x = rgrad (E := 𝔼 n) (u k) x :=
        rgrad_congr (by filter_upwards [h1] with y hy; simp [hw, hy])
      rw [hg, hφx]
      exact le_add_right (le_add_right (le_of_eq (by simp)))
    · have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 h2
      have hφx : φ x = 0 := h0.self_of_nhds
      have hg : rgrad (E := 𝔼 n) (w k) x = rgrad (E := 𝔼 n) (v k) x :=
        rgrad_congr (by filter_upwards [h0] with y hy; simp [hw, hy])
      rw [hg, hφx]
      exact le_add_right (le_add_left (le_of_eq (by simp)))
    · rw [indicator_of_mem hxS]
      have key := norm_rgrad_glue_le (L := (L : ℝ)) hxφ (hxu hxA) (hxv hxB) (hφI x)
        (norm_rgrad_le_of_lipschitzWith' (n := n) hφL x)
      rw [← hwfun k] at key
      have ha : 0 ≤ φ x * ‖rgrad (E := 𝔼 n) (u k) x‖ := mul_nonneg (hφI x).1 (norm_nonneg _)
      have hb : 0 ≤ (1 - φ x) * ‖rgrad (E := 𝔼 n) (v k) x‖ :=
        mul_nonneg (sub_nonneg.2 (hφI x).2) (norm_nonneg _)
      have hc : 0 ≤ |u k x - v k x| * (L : ℝ) := mul_nonneg (abs_nonneg _) L.coe_nonneg
      refine (ENNReal.ofReal_le_ofReal key).trans ?_
      rw [ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]
      refine add_le_add le_rfl (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_coe_nnreal, Real.enorm_eq_ofReal_abs, mul_comm]
  -- energy estimate
  have henergy : ∀ k, ∫⁻ x in D, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (w k) x‖ ∂μ ≤
      (∫⁻ x in A, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) x‖ ∂μ +
        ∫⁻ x in B, ENNReal.ofReal ‖rgrad (E := 𝔼 n) (v k) x‖ ∂μ) +
        (L : ℝ≥0∞) * ∫⁻ x in S, ‖u k x - v k x‖ₑ ∂μ := by
    intro k
    refine (lintegral_mono_ae (hpt k)).trans ?_
    have m1 : AEMeasurable (fun x ↦ ENNReal.ofReal (φ x * ‖rgrad (E := 𝔼 n) (u k) x‖))
        (μ.restrict D) :=
      (hφcont.measurable.aemeasurable.mul (aestronglyMeasurable_norm_rgrad (n := n) (u k)).aemeasurable).ennreal_ofReal
    have m2 : AEMeasurable (fun x ↦ ENNReal.ofReal ((1 - φ x) * ‖rgrad (E := 𝔼 n) (v k) x‖))
        (μ.restrict D) :=
      (((measurable_const.sub hφcont.measurable).aemeasurable).mul
        (aestronglyMeasurable_norm_rgrad (n := n) (v k)).aemeasurable).ennreal_ofReal
    rw [lintegral_add_left' (f := fun x ↦ ENNReal.ofReal (φ x * ‖rgrad (E := 𝔼 n) (u k) x‖) +
        ENNReal.ofReal ((1 - φ x) * ‖rgrad (E := 𝔼 n) (v k) x‖)) (m1.add m2),
      lintegral_add_left' m1]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · calc ∫⁻ x in D, ENNReal.ofReal (φ x * ‖rgrad (E := 𝔼 n) (u k) x‖) ∂μ
          ≤ ∫⁻ x in D, A.indicator (fun y ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) y‖) x ∂μ := by
            refine setLIntegral_mono' hDm fun x _ ↦ ?_
            by_cases hxA : x ∈ A
            · rw [indicator_of_mem hxA]
              exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (hφI x).2)
            · have : φ x = 0 := by
                by_contra h; exact hxA (htsA x h)
              rw [indicator_of_notMem hxA, this]; simp
        _ ≤ ∫⁻ x, A.indicator (fun y ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) (u k) y‖) x ∂μ :=
            setLIntegral_le_lintegral _ _
        _ = _ := lintegral_indicator hA.measurableSet _
    · calc ∫⁻ x in D, ENNReal.ofReal ((1 - φ x) * ‖rgrad (E := 𝔼 n) (v k) x‖) ∂μ
          ≤ ∫⁻ x in D, B.indicator (fun y ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) (v k) y‖) x ∂μ := by
            refine setLIntegral_mono' hDm fun x hxD ↦ ?_
            by_cases hxB : x ∈ B
            · rw [indicator_of_mem hxB]
              exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _)
                (by linarith [(hφI x).1]))
            · have hxA' : x ∈ A' := hxD.resolve_right fun h ↦ hxB (hB'B (subset_closure h))
              have : φ x = 1 := (hφ1' x hxA').self_of_nhds
              rw [indicator_of_notMem hxB, this]; simp
        _ ≤ ∫⁻ x, B.indicator (fun y ↦ ENNReal.ofReal ‖rgrad (E := 𝔼 n) (v k) y‖) x ∂μ :=
            setLIntegral_le_lintegral _ _
        _ = _ := lintegral_indicator hB.measurableSet _
    · calc ∫⁻ x in D, S.indicator (fun y ↦ (L : ℝ≥0∞) * ‖u k y - v k y‖ₑ) x ∂μ
          ≤ ∫⁻ x, S.indicator (fun y ↦ (L : ℝ≥0∞) * ‖u k y - v k y‖ₑ) x ∂μ :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ x in S, (L : ℝ≥0∞) * ‖u k x - v k x‖ₑ ∂μ := lintegral_indicator hS.measurableSet _
        _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
  -- the cutoff error tends to zero
  have hδ : Tendsto (fun k ↦ (L : ℝ≥0∞) * ∫⁻ x in S, ‖u k x - v k x‖ₑ ∂μ) atTop (𝓝 0) := by
    have hsum := (hu.2 S hSA hS).add (hv.2 S hSB hS)
    rw [add_zero] at hsum
    have hle : ∀ k, ∫⁻ x in S, ‖u k x - v k x‖ₑ ∂μ ≤
        ∫⁻ x in S, ‖u k x - f x‖ₑ ∂μ + ∫⁻ x in S, ‖v k x - f x‖ₑ ∂μ := by
      intro k
      have hum : AEMeasurable (u k) (μ.restrict S) :=
        ((hu.1 k).continuousOn.mono hSA).aemeasurable hS.measurableSet
      have hfm : AEMeasurable f (μ.restrict S) :=
        (hf.integrableOn_isCompact hS).aestronglyMeasurable.aemeasurable
      refine (lintegral_enorm_sub_le_add hum hfm).trans (le_of_eq ?_)
      congr 1
      exact lintegral_congr fun x ↦ by rw [enorm_sub_rev]
    have h0 : Tendsto (fun k ↦ ∫⁻ x in S, ‖u k x - v k x‖ₑ ∂μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le) hle
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.coe_ne_top)
  -- conclusion
  have hev : ∀ᶠ k in atTop, (L : ℝ≥0∞) * ∫⁻ x in S, ‖u k x - v k x‖ₑ ∂μ < (ε : ℝ≥0∞) / 3 :=
    hδ.eventually (gt_mem_nhds hη)
  refine (tvOpen_le_of_isLipApprox happrox).trans (liminf_le_of_frequently_le' ?_)
  refine (hev.mono fun k hk ↦ ?_).frequently
  refine (henergy k).trans ?_
  calc _ ≤ ((tvOpen n μ f A + (ε : ℝ≥0∞) / 3) + (tvOpen n μ f B + (ε : ℝ≥0∞) / 3)) +
        (ε : ℝ≥0∞) / 3 := add_le_add (add_le_add (hut k).le (hvt k).le) hk.le
    _ = tvOpen n μ f A + tvOpen n μ f B + ε := by
        have h3 := ENNReal.add_thirds (ε : ℝ≥0∞)
        calc _ = tvOpen n μ f A + tvOpen n μ f B + ((ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3) := by
              ring
          _ = _ := by rw [h3]

end RicciGeometry
