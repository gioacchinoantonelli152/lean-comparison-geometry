module

public import IntermediateCurvature.Analysis.Cutoff

/-!
# Smooth cutoff functions between two concentric balls

A two-radius version of `IntermediateCurvature.exists_smooth_cutoff` (whose proof is reproduced
with the radii `a < b` in place of `r < 2r`): on a connected, complete Riemannian manifold, for
`0 ≤ a < b` there is a `C^∞` function `f : M → [0,1]` with `f = 1` on `B̄_a(x)`,
`tsupport f ⊆ B_b(x)`, compact support and `‖∇f‖ ≤ 4/(b − a)`. Used for the cutoffs of the
Moser iteration (lecture notes, proof of Theorem 15.14, Step 3; the constant is
`4/(s − ρ)` instead of `1/(s − ρ)`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- **Smooth cutoff between two balls**: for `0 ≤ a < b` there is a smooth `f : M → [0,1]` with
`f = 1` on `B̄_a(x)`, `tsupport f ⊆ B_b(x)`, compact support and `‖∇f‖ ≤ 4/(b − a)`. -/
theorem exists_smooth_cutoff_between [ConnectedSpace M] [CompleteSpace M] (x : M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    ∃ f : M → ℝ, CMDiff ∞ f ∧ (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ closedEBall x (ENNReal.ofReal a), f y = 1) ∧
      tsupport f ⊆ eball x (ENNReal.ofReal b) ∧ HasCompactSupport f ∧
      ∀ y, ‖rgrad (E := E) f y‖ ≤ 4 / (b - a) := by
  set δ := b - a with hδd
  have hδ : 0 < δ := by rw [hδd]; linarith
  have hb0 : 0 ≤ b := by linarith
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  -- the distance from `x`
  set d : M → ℝ := fun y ↦ (edist x y).toReal with hd
  have hfin : ∀ y z : M, edist y z ≠ ⊤ := edist_ne_top_of_connectedSpace
  have hdc : Continuous d := ENNReal.continuousOn_toReal.comp_continuous
    (continuous_const.edist continuous_id) fun y ↦ hfin x y
  have htri : ∀ a b c : M, (edist a b).toReal ≤ (edist a c).toReal + (edist c b).toReal :=
    fun a b c ↦ by
      rw [← ENNReal.toReal_add (hfin a c) (hfin c b)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin a c, hfin c b⟩) (edist_triangle a c b)
  have hdlip : ∀ y z, |d y - d z| ≤ (edist y z).toReal := by
    intro y z
    have h1 := htri x y z
    have h2 := htri x z y
    rw [edist_comm z y] at h1
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hmemC : ∀ y (s : ℝ), 0 ≤ s → (y ∈ closedEBall x (ENNReal.ofReal s) ↔ d y ≤ s) :=
    fun y s hs ↦ by
      rw [mem_closedEBall, edist_comm, ENNReal.le_ofReal_iff_toReal_le (hfin x y) hs]
  have hmemB : ∀ y (s : ℝ), y ∈ eball x (ENNReal.ofReal s) ↔ d y < s := fun y s ↦ by
    rw [mem_eball, edist_comm, ENNReal.lt_ofReal_iff_toReal_lt (hfin x y)]
  -- the Lipschitz profile
  set L₀ : ℝ := 4 / (3 * δ) with hL₀def
  have hL₀ : 0 ≤ L₀ := by positivity
  set h : M → ℝ := fun y ↦ min 1 (max 0 ((8 * b - δ - 8 * d y) / (6 * δ))) with hhdef
  have hhc : Continuous h := continuous_const.min (continuous_const.max
    ((continuous_const.sub (continuous_const.mul hdc)).div_const _))
  have h01 : ∀ y, h y ∈ Icc (0 : ℝ) 1 := fun y ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hlip : ∀ y z, edist y z ≠ ⊤ → |h y - h z| ≤ L₀ * (edist y z).toReal := by
    intro y z _
    refine (abs_clamp_sub_le _ _).trans ?_
    have e : (8 * b - δ - 8 * d y) / (6 * δ) - (8 * b - δ - 8 * d z) / (6 * δ) =
        -(L₀ * (d y - d z)) := by rw [hL₀def]; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg hL₀]
    exact mul_le_mul_of_nonneg_left (hdlip y z) hL₀
  have hh1 : ∀ y, d y < a + δ / 8 → h y = 1 := fun y hy ↦ by
    refine min_eq_left ?_
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (by positivity)]; linarith
  have hh0 : ∀ y, b - δ / 8 < d y → h y = 0 := fun y hy ↦ by
    have : (8 * b - δ - 8 * d y) / (6 * δ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp only [hhdef, max_eq_left this, min_eq_right zero_le_one]
  -- the sets of the cover
  set UA : Set M := {y | d y < a + δ / 8}
  set Ui : Set M := {y | b - δ / 8 < d y}
  set Ann : Set M := {y | a < d y ∧ d y < b}
  set Kc : Set M := {y | a + δ / 8 ≤ d y ∧ d y ≤ b - δ / 8}
  have hUAo : IsOpen UA := isOpen_lt hdc continuous_const
  have hUio : IsOpen Ui := isOpen_lt continuous_const hdc
  have hAnno : IsOpen Ann := (isOpen_lt continuous_const hdc).inter (isOpen_lt hdc continuous_const)
  have hK2 : IsCompact (closedEBall x (ENNReal.ofReal b)) :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, E) x ENNReal.ofReal_ne_top
  have hsub2 : ∀ y, d y < b → y ∈ closedEBall x (ENNReal.ofReal b) := fun y hy ↦
    (hmemC y _ hb0).2 hy.le
  have hKc : IsCompact Kc := hK2.of_isClosed_subset
    ((isClosed_le continuous_const hdc).inter (isClosed_le hdc continuous_const))
    fun y hy ↦ hsub2 y (by linarith [hy.2])
  -- local pieces
  have hloc : ∀ p ∈ Kc, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ Ann ∧ W ⊆ (chartAt E p).source ∧
      ∀ ε > (0 : ℝ), ∃ g : M → ℝ, (∀ y ∈ W, CMDiffAt ∞ g y) ∧ ∀ y ∈ W,
        g y ∈ Icc (0 : ℝ) 1 ∧ |g y - h y| ≤ ε ∧
          ∀ w : TangentSpace 𝓘(ℝ, E) y, |mvfderiv 𝓘(ℝ, E) g y w| ≤ 2 * L₀ * ‖w‖ :=
    fun p hp ↦ exists_local_smoothing p (hAnno.mem_nhds ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      hL₀ hhc h01 hlip
  choose W hWo hpW hWA hWs hWg using hloc
  obtain ⟨t, ht⟩ := hKc.elim_nhds_subcover' W fun p hp ↦ (hWo p hp).mem_nhds (hpW p hp)
  -- the index set and the cover
  let U : Option (Option t) → Set M := fun j ↦ match j with
    | none => UA
    | some none => Ui
    | some (some i) => W i.1.1 i.1.2
  have hUo : ∀ j, IsOpen (U j) := by
    rintro (_ | _ | i)
    exacts [hUAo, hUio, hWo _ _]
  have hcover : univ ⊆ ⋃ j, U j := by
    intro y _
    by_cases h1 : d y < a + δ / 8
    · exact mem_iUnion.2 ⟨none, h1⟩
    by_cases h2 : b - δ / 8 < d y
    · exact mem_iUnion.2 ⟨some none, h2⟩
    have hyK : y ∈ Kc := ⟨not_lt.1 h1, not_lt.1 h2⟩
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (ht hyK)
    exact mem_iUnion.2 ⟨some (some ⟨q, hq⟩), hyq⟩
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, E)) isClosed_univ U hUo
    hcover
  -- bounds for the differentials of the partition functions of the chart pieces
  have hWsub : ∀ i : t, W i.1.1 i.1.2 ⊆ closedEBall x (ENNReal.ofReal b) := fun i y hy ↦
    hsub2 y (hWA _ _ hy).2
  have hBex : ∀ i : t, ∃ B ≥ (0 : ℝ), ∀ y (w : TangentSpace 𝓘(ℝ, E) y),
      |mvfderiv 𝓘(ℝ, E) (ψ (some (some i))) y w| ≤ B * ‖w‖ := fun i ↦
    exists_bound_mvfderiv ((ψ (some (some i))).contMDiff.of_le (by simp))
      (hK2.of_isClosed_subset (isClosed_tsupport _) ((hψ (some (some i))).trans (hWsub i)))
  choose B hB0 hB using hBex
  set N : ℝ := (Fintype.card t : ℝ) + 1 with hN
  have hNpos : 0 < N := by positivity
  set ε : t → ℝ := fun i ↦ 1 / (δ * N * (B i + 1)) with hεdef
  have hε : ∀ i, 0 < ε i := fun i ↦ by have := hB0 i; positivity
  have hgex := fun i : t ↦ hWg i.1.1 i.1.2 (ε i) (hε i)
  choose g hgs hgp using hgex
  let G : Option (Option t) → M → ℝ := fun j ↦ match j with
    | none => fun _ ↦ 1
    | some none => fun _ ↦ 0
    | some (some i) => g i
  let c : Option (Option t) → ℝ := fun j ↦ match j with
    | none => 0
    | some none => 0
    | some (some i) => ε i * B i
  have hc : ∀ j, 0 ≤ c j := by
    rintro (_ | _ | i)
    exacts [le_rfl, le_rfl, mul_nonneg (hε i).le (hB0 i)]
  have hGs : ∀ j, ∀ y ∈ U j, CMDiffAt ∞ (G j) y := by
    rintro (_ | _ | i) y hy
    exacts [contMDiffAt_const, contMDiffAt_const, hgs i y hy]
  have hGgrad : ∀ j, ∀ y ∈ U j, ∀ w : TangentSpace 𝓘(ℝ, E) y,
      |mvfderiv 𝓘(ℝ, E) (G j) y w| ≤ 2 * L₀ * ‖w‖ := by
    rintro (_ | _ | i) y hy w
    · simp only [G, mvfderiv_const, zero_apply, abs_zero]; positivity
    · simp only [G, mvfderiv_const, zero_apply, abs_zero]; positivity
    · exact ((hgp i y hy).2.2 w)
  have hcomb : ∀ j, ∀ y ∈ U j, ∀ w : TangentSpace 𝓘(ℝ, E) y,
      |G j y - h y| * |mvfderiv 𝓘(ℝ, E) (ψ j) y w| ≤ c j * ‖w‖ := by
    rintro (_ | _ | i) y hy w
    · simp only [G, c, hh1 y hy, sub_self, abs_zero, zero_mul, le_refl]
    · simp only [G, c, hh0 y hy, sub_self, abs_zero, zero_mul, le_refl]
    · simp only [G, c]
      rw [mul_assoc]
      exact mul_le_mul (hgp i y hy).2.1 (hB i y w) (abs_nonneg _) (hε i).le
  obtain ⟨hFs, hFd⟩ := glue_bound ψ hψ hGs (by positivity : (0 : ℝ) ≤ 2 * L₀) hc hGgrad hcomb
  set F : M → ℝ := fun y ↦ ∑ j, ψ j y * G j y with hF
  -- basic facts on the partition
  have hsum1 : ∀ y, ∑ j, ψ j y = 1 := fun y ↦ by
    have := ψ.sum_eq_one (mem_univ y)
    rwa [finsum_eq_sum_of_fintype] at this
  have hψ0 : ∀ j y, y ∉ U j → ψ j y = 0 := fun j y hy ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hψ j h')
  have hGU : ∀ j, ∀ y ∈ U j, G j y ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _ | i) y hy
    exacts [⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, (hgp i y hy).1]
  have htsupp : tsupport F ⊆ eball x (ENNReal.ofReal b) := by
    set T : Set M := tsupport (ψ none) ∪ ⋃ i : t, tsupport (ψ (some (some i))) with hT
    have hTc : IsClosed T := (isClosed_tsupport _).union (isClosed_iUnion_of_finite fun _ ↦ isClosed_tsupport _)
    have hsuppT : support F ⊆ T := by
      intro y hy
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      rcases j with _ | _ | i
      · exact Or.inl (subset_tsupport _ (left_ne_zero_of_mul hj))
      · simp [G] at hj
      · exact Or.inr (mem_iUnion.2 ⟨i, subset_tsupport _ (left_ne_zero_of_mul hj)⟩)
    refine (closure_minimal hsuppT hTc).trans fun y hy ↦ ?_
    rw [hmemB]
    rcases hy with hy | hy
    · have := hψ none hy
      simp only [U, UA, mem_ofPred_eq] at this
      linarith
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact (hWA _ _ (hψ _ hi)).2
  refine ⟨F, hFs, fun y ↦ ?_, fun y hy ↦ ?_, htsupp, ?_, fun y ↦ ?_⟩
  · -- values in `[0,1]`
    have hterm : ∀ j, 0 ≤ ψ j y * G j y ∧ ψ j y * G j y ≤ ψ j y := fun j ↦ by
      by_cases h0 : ψ j y = 0
      · simp [h0]
      have hyU : y ∈ U j := hψ j (subset_tsupport _ h0)
      have hG := hGU j y hyU
      exact ⟨mul_nonneg (ψ.nonneg j y) hG.1, mul_le_of_le_one_right (ψ.nonneg j y) hG.2⟩
    refine ⟨Finset.sum_nonneg fun j _ ↦ (hterm j).1, ?_⟩
    calc F y ≤ ∑ j, ψ j y := Finset.sum_le_sum fun j _ ↦ (hterm j).2
      _ = 1 := hsum1 y
  · -- `f = 1` on `B̄_r(x)`
    have hdy : d y ≤ a := (hmemC y a ha).1 hy
    have hz : ∀ j, j ≠ none → ψ j y = 0 := by
      rintro (_ | _ | i) hj
      · exact absurd rfl hj
      · exact hψ0 _ y fun h' ↦ by simp only [U, Ui, mem_ofPred_eq] at h'; linarith
      · exact hψ0 _ y fun h' ↦ by have := (hWA _ _ h').1; linarith
    have h1 := hsum1 y
    rw [Fintype.sum_option, Fintype.sum_option, hz (some none) (by simp),
      Finset.sum_eq_zero fun i _ ↦ hz (some (some i)) (by simp)] at h1
    simp only [add_zero] at h1
    have hsum0 : ∑ i : t, ψ (some (some i)) y * g i y = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hz (some (some i)) (by simp), zero_mul]
    simp only [hF, Fintype.sum_option, G, h1, hz (some none) (by simp), zero_mul, one_mul, hsum0,
      add_zero]
  · -- compact support
    exact hK2.of_isClosed_subset (isClosed_tsupport _) fun y hy ↦
      eball_subset_closedEBall (htsupp hy)
  · -- the gradient bound
    refine norm_rgrad_le_of_forall (by positivity) fun w ↦ (hFd y w).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hsumc : ∑ j, c j ≤ 1 / δ := by
      rw [Fintype.sum_option, Fintype.sum_option]
      simp only [c, zero_add]
      calc ∑ i : t, ε i * B i ≤ ∑ _i : t, 1 / (δ * N) := Finset.sum_le_sum fun i _ ↦ by
            simp only [hεdef]
            rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by have := hB0 i; positivity)
              (by positivity)]
            have := hB0 i
            nlinarith [mul_pos hδ hNpos]
        _ = Fintype.card t / (δ * N) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ 1 / δ := by
            rw [div_le_div_iff₀ (by positivity) hδ]
            nlinarith
    calc 2 * L₀ + ∑ j, c j ≤ 2 * L₀ + 1 / δ := by linarith
      _ ≤ 4 / δ := by
          rw [hL₀def]
          rw [show 2 * (4 / (3 * δ)) + 1 / δ = 11 / 3 / δ by field_simp; ring]
          exact div_le_div_of_nonneg_right (by norm_num) hδ.le

end RicciGeometry
