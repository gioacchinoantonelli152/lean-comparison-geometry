module

public import RicciGeometry.Comparison.HessianComparisonSturm

/-!
# Scalar inputs for the Hessian comparison, direction `sect ≥ k` (supporting Theorem 9.1)

Lecture notes, Theorem 9.1 (p. 50), upper bound `∇²r ≤ (sn_k′ / sn_k)(r) (g − dr ⊗ dr)`. The notes'
proof is a matrix Riccati comparison; here it is run as a first-touching argument on the quadratic
forms of the Jacobi Gram matrix (`HessianComparisonUpper.lean`), against a strict supersolution
`ν` of the model Riccati equation `ν′ = −ν² − k` that blows up at an interior time `c > 0`.

* `hasDerivAt_cs_div_sn`: `(cs_k / sn_k)′ = −(cs_k / sn_k)² − k` where `sn_k ≠ 0`;
* `exists_strict_supersolution`: for `0 < t₀ < T_k` and `φ₀ > (cs_k / sn_k)(t₀)` there are
  `c ∈ (0, t₀)` and `ν` on `(c, t₀]` with `ν′ + ν² + k > 0`, `ν(t₀) < φ₀`, `ν → +∞` at `c⁺`;
* `false_of_first_touch`: the first-touching principle on `[a, T] × K`, `K` compact.
-/

public section

noncomputable section

open Set Filter Topology Metric

namespace RicciGeometry

open IntermediateCurvature

/-- `(cs_k / sn_k)′ = −(cs_k / sn_k)² − k` where `sn_k ≠ 0`. -/
theorem hasDerivAt_cs_div_sn (k t : ℝ) (h : sn k t ≠ 0) :
    HasDerivAt (fun s ↦ cs k s / sn k s) (-(cs k t / sn k t) ^ 2 - k) t := by
  have hd := (hasDerivAt_cs k t).div (hasDerivAt_sn k t) h
  convert hd using 1
  field_simp
  ring

/-- `sn_k > 0` on `(0, T_k)`. -/
lemma sn_pos_of_modelRadius {k t : ℝ} (ht : 0 < t) (h : k ≤ 0 ∨ t < Real.pi / √k) :
    0 < sn k t := by
  rcases le_or_gt k 0 with hk | hk
  · exact sn_pos_of_nonpos hk ht
  · exact sn_pos_of_lt hk ht (h.resolve_left hk.not_ge)

/-- `cs_k > 0` for `k ≤ 0`. -/
lemma cs_pos_of_nonpos {k : ℝ} (hk : k ≤ 0) (t : ℝ) : 0 < cs k t := by
  rcases hk.lt_or_eq with hk | rfl
  · rw [cs_of_neg hk]; exact Real.cosh_pos _
  · rw [cs_zero_curv]; exact one_pos

/-- `sn_k(t) / cs_k(t) → 0` hence `cs_k / sn_k → +∞` as `t → 0⁺`. -/
lemma tendsto_cs_div_sn_atTop (k : ℝ) :
    Tendsto (fun t ↦ cs k t / sn k t) (𝓝[>] 0) atTop := by
  have hsn : Tendsto (sn k) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (continuous_sn k).tendsto 0
      rw [sn_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < sn k t := by
        rcases le_or_gt k 0 with hk | hk
        · filter_upwards [self_mem_nhdsWithin] with t ht using sn_pos_of_nonpos hk ht
        · filter_upwards [Ioo_mem_nhdsGT (div_pos Real.pi_pos (Real.sqrt_pos.2 hk))] with t ht
          exact sn_pos_of_lt hk ht.1 ht.2
      exact h1
  have hcs : Tendsto (cs k) (𝓝[>] 0) (𝓝 1) := by
    have := (continuous_cs k).tendsto 0
    rw [cs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine (Tendsto.pos_mul_atTop one_pos hcs (tendsto_inv_nhdsGT_zero.comp hsn)).congr fun t ↦ ?_
  simp [div_eq_mul_inv]

/-- **A strict supersolution of the model Riccati equation.** For `0 < t₀ < T_k` and
`φ₀ > (cs_k / sn_k)(t₀)` there are `c ∈ (0, t₀)` and `ν` differentiable on `(c, t₀]` with
`ν′ + ν² + k > 0` there, `ν(t₀) < φ₀`, `ν > 0` near `c` and `ν → +∞` at `c⁺`. -/
theorem exists_strict_supersolution {k t₀ φ₀ : ℝ} (ht₀ : 0 < t₀)
    (hT : k ≤ 0 ∨ t₀ < Real.pi / √k) (hφ : cs k t₀ / sn k t₀ < φ₀) :
    ∃ c ∈ Ioo 0 t₀, ∃ ν ν' : ℝ → ℝ, (∀ s ∈ Ioc c t₀, HasDerivAt ν (ν' s) s ∧
      0 < ν' s + ν s ^ 2 + k) ∧ ν t₀ < φ₀ ∧ Tendsto ν (𝓝[>] c) atTop := by
  have hsn₀ : 0 < sn k t₀ := sn_pos_of_modelRadius ht₀ hT
  -- `ν(s) = (1 + σ r) μ((1 − τ r)(s − r))`, `(σ, τ) = (1, 0)` (`k ≤ 0`) or `(−1, 1)` (`k > 0`)
  obtain ⟨σ, τ, hστ⟩ : ∃ σ τ : ℝ, (k ≤ 0 ∧ σ = 1 ∧ τ = 0) ∨ (0 < k ∧ σ = -1 ∧ τ = 1) := by
    rcases le_or_gt k 0 with hk | hk
    · exact ⟨1, 0, Or.inl ⟨hk, rfl, rfl⟩⟩
    · exact ⟨-1, 1, Or.inr ⟨hk, rfl, rfl⟩⟩
  have hτ0 : 0 ≤ τ := by rcases hστ with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> simp [h]
  have hτ1 : τ ≤ 1 := by rcases hστ with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> simp [h]
  have hσ1 : -1 ≤ σ := by rcases hστ with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp [h]
  set F : ℝ → ℝ := fun r ↦ (1 + σ * r) *
    (cs k ((1 - τ * r) * (t₀ - r)) / sn k ((1 - τ * r) * (t₀ - r))) with hF
  have hFc : ContinuousAt F 0 := by
    have harg : Continuous fun r : ℝ ↦ (1 - τ * r) * (t₀ - r) := by fun_prop
    refine (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.mul
      (((continuous_cs k).comp harg).continuousAt.div ((continuous_sn k).comp harg).continuousAt
        ?_)
    show sn k ((1 - τ * 0) * (t₀ - 0)) ≠ 0
    simpa using hsn₀.ne'
  have hF0 : F 0 = cs k t₀ / sn k t₀ := by simp [hF]
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), F r < φ₀ ∧ r < t₀ / 2 ∧ r < 1 / 2 := by
    have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), F r < φ₀ := hFc.eventually (gt_mem_nhds (hF0 ▸ hφ))
    have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), r < t₀ / 2 := gt_mem_nhds (by linarith)
    have h3 : ∀ᶠ r in 𝓝 (0 : ℝ), r < 1 / 2 := gt_mem_nhds (by norm_num)
    exact (h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨hFr, hr2, hr1⟩, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr0' : 0 < r := hr0
  have hβpos : 0 < 1 - τ * r := by nlinarith
  have hβle : 1 - τ * r ≤ 1 := by nlinarith
  have hαpos : 0 < 1 + σ * r := by nlinarith
  refine ⟨r, ⟨hr0', by linarith⟩,
    fun s ↦ (1 + σ * r) * (cs k ((1 - τ * r) * (s - r)) / sn k ((1 - τ * r) * (s - r))),
    fun s ↦ (1 + σ * r) * ((1 - τ * r) *
      (-(cs k ((1 - τ * r) * (s - r)) / sn k ((1 - τ * r) * (s - r))) ^ 2 - k)), ?_, hFr, ?_⟩
  · intro s hs
    have hpos : 0 < (1 - τ * r) * (s - r) := mul_pos hβpos (by linarith [hs.1])
    have hlt : k ≤ 0 ∨ (1 - τ * r) * (s - r) < Real.pi / √k := by
      rcases hT with h | h
      · exact Or.inl h
      · refine Or.inr (lt_of_le_of_lt ?_ h)
        calc (1 - τ * r) * (s - r) ≤ 1 * (s - r) :=
              mul_le_mul_of_nonneg_right hβle (by linarith [hs.1])
          _ ≤ t₀ := by linarith [hs.2]
    have hsn := sn_pos_of_modelRadius hpos hlt
    have hinner : HasDerivAt (fun s ↦ (1 - τ * r) * (s - r)) ((1 - τ * r) * 1) s :=
      ((hasDerivAt_id s).sub_const r).const_mul (1 - τ * r)
    have hd := ((hasDerivAt_cs_div_sn k _ hsn.ne').comp s hinner).const_mul (1 + σ * r)
    refine ⟨hd.congr_deriv (by ring), ?_⟩
    beta_reduce
    set μ := cs k ((1 - τ * r) * (s - r)) / sn k ((1 - τ * r) * (s - r)) with hμdef
    rcases hστ with ⟨hk, hσ, hτ⟩ | ⟨hk, hσ, hτ⟩
    · rw [hσ, hτ]
      have hμ : 0 < μ := div_pos (cs_pos_of_nonpos hk _) hsn
      nlinarith [mul_pos hr0' (mul_pos hμ hμ), mul_nonneg hr0'.le (neg_nonneg.2 hk),
        mul_nonneg (mul_nonneg hr0'.le hr0'.le) (mul_nonneg hμ.le hμ.le)]
    · rw [hσ, hτ]
      have h1 : 0 < 1 - (1 - r) ^ 2 := by nlinarith
      nlinarith [mul_pos hk h1]
  · -- blow-up at `c = r`
    have hlin : Tendsto (fun s ↦ (1 - τ * r) * (s - r)) (𝓝[>] r) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous fun s ↦ (1 - τ * r) * (s - r) := by fun_prop
        simpa using (this.tendsto r).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_pos hβpos (sub_pos.2 hs)
    exact ((tendsto_cs_div_sn_atTop k).comp hlin).const_mul_atTop hαpos

/-- **First-touching principle.** Let `Ψ` be continuous on `[a, T] × K` (`K` compact), negative on
`{a} × K`, and nonnegative at some `(T, ξ₀)`. If no `(t, ξ) ∈ (a, T] × K` with `Ψ(t, ξ) = 0` has
`Ψ < 0` on `[a, t) × K`, this is a contradiction. -/
theorem false_of_first_touch {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) {Ψ : ℝ → X → ℝ} {a T : ℝ} (haT : a ≤ T)
    (hc : ContinuousOn (fun q : ℝ × X ↦ Ψ q.1 q.2) (Icc a T ×ˢ K))
    (ha : ∀ ξ ∈ K, Ψ a ξ < 0) {ξ₀ : X} (hξ₀ : ξ₀ ∈ K) (hT : 0 ≤ Ψ T ξ₀)
    (htouch : ∀ t ∈ Ioc a T, ∀ ξ ∈ K, Ψ t ξ = 0 → (∀ s ∈ Ico a t, ∀ ζ ∈ K, Ψ s ζ < 0) →
      False) : False := by
  set Z := (Icc a T ×ˢ K) ∩ (fun q : ℝ × X ↦ Ψ q.1 q.2) ⁻¹' Ici 0 with hZ
  have hcomp : IsCompact (Icc a T ×ˢ K) := isCompact_Icc.prod hK
  have hZc : IsCompact Z :=
    hcomp.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hcomp.isClosed isClosed_Ici)
      inter_subset_left
  have hTZ : ((T, ξ₀) : ℝ × X) ∈ Z := ⟨⟨⟨haT, le_rfl⟩, hξ₀⟩, hT⟩
  obtain ⟨⟨t, ξ⟩, ⟨⟨htI, hξK⟩, htΨ⟩, hmin⟩ :=
    hZc.exists_isMinOn ⟨_, hTZ⟩ continuous_fst.continuousOn
  have htΨ' : 0 ≤ Ψ t ξ := htΨ
  have hta : a < t := by
    rcases htI.1.lt_or_eq with h | h
    · exact h
    · exfalso; subst h; exact absurd htΨ' (not_le.2 (ha ξ hξK))
  have hbefore : ∀ s ∈ Ico a t, ∀ ζ ∈ K, Ψ s ζ < 0 := by
    intro s hs ζ hζ
    by_contra hcon
    push Not at hcon
    have hsZ : ((s, ζ) : ℝ × X) ∈ Z := ⟨⟨⟨hs.1, hs.2.le.trans htI.2⟩, hζ⟩, hcon⟩
    have := hmin hsZ
    simp only at this
    exact absurd hs.2 (not_lt.2 this)
  have hle : Ψ t ξ ≤ 0 := by
    have hcw : ContinuousWithinAt (fun s ↦ Ψ s ξ) (Ioo a t) t := by
      have h1 := hc (t, ξ) ⟨htI, hξK⟩
      have h2 : ContinuousWithinAt (fun s : ℝ ↦ ((s, ξ) : ℝ × X)) (Ioo a t) t :=
        (continuous_id.prodMk continuous_const).continuousWithinAt
      exact ContinuousWithinAt.comp (f := fun s : ℝ ↦ ((s, ξ) : ℝ × X)) (x := t) h1 h2
        fun s hs ↦ ⟨⟨hs.1.le, hs.2.le.trans htI.2⟩, hξK⟩
    have hlim : Tendsto (fun s ↦ Ψ s ξ) (𝓝[<] t) (𝓝 (Ψ t ξ)) := by
      have := hcw.tendsto
      rwa [nhdsWithin_Ioo_eq_nhdsLT hta] at this
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hta] with s hs
    exact (hbefore s ⟨hs.1.le, hs.2⟩ ξ hξK).le
  exact htouch t ⟨hta, htI.2⟩ ξ hξK (le_antisymm hle htΨ') hbefore

/-- **The Riccati first-touching argument on quadratic forms.** Let `Q0, Q1 : ℝ → ℝᵐ → ℝ` be
continuous, `2`-homogeneous in the second variable, `Q0 > 0` on `[c, t₀] × (ℝᵐ ∖ 0)`, and `ν`
continuous on `(c, t₀]` with `ν → +∞` at `c⁺`. If `ν Q0 < ½ Q1` at some `(t₀, ξ₀)`, `ξ₀ ≠ 0`, and at
every zero `(t*, ξ*)` of `Ψ = ½ Q1 − ν Q0` with `t* ∈ (c, t₀]`, `ξ* ≠ 0`, the function
`s ↦ Ψ(s, ξ* + (s − t*) η)` has a negative derivative at `t*` for some `η`, this is a
contradiction. -/
theorem false_of_riccati_touch {m : ℕ} {Q0 Q1 : ℝ → (Fin m → ℝ) → ℝ} {ν : ℝ → ℝ} {c t₀ : ℝ}
    (hct : c < t₀) (hQ0c : Continuous fun q : ℝ × (Fin m → ℝ) ↦ Q0 q.1 q.2)
    (hQ1c : Continuous fun q : ℝ × (Fin m → ℝ) ↦ Q1 q.1 q.2)
    (hhom : ∀ s (ξ : Fin m → ℝ) (ρ : ℝ), Q0 s (ρ • ξ) = ρ ^ 2 * Q0 s ξ ∧
      Q1 s (ρ • ξ) = ρ ^ 2 * Q1 s ξ)
    (hpos : ∀ s ∈ Icc c t₀, ∀ ξ : Fin m → ℝ, ξ ≠ 0 → 0 < Q0 s ξ)
    (hνc : ContinuousOn ν (Ioc c t₀)) (hνlim : Tendsto ν (𝓝[>] c) atTop)
    {ξ₀ : Fin m → ℝ} (hξ₀ : ξ₀ ≠ 0) (h₀ : ν t₀ * Q0 t₀ ξ₀ < 1 / 2 * Q1 t₀ ξ₀)
    (htouch : ∀ ts ∈ Ioc c t₀, ∀ ξ : Fin m → ℝ, ξ ≠ 0 → 1 / 2 * Q1 ts ξ - ν ts * Q0 ts ξ = 0 →
      ∃ η : Fin m → ℝ, ∃ d < 0, HasDerivAt (fun s ↦ 1 / 2 * Q1 s (ξ + (s - ts) • η) -
        ν s * Q0 s (ξ + (s - ts) • η)) d ts) : False := by
  set Ψ : ℝ → (Fin m → ℝ) → ℝ := fun s ξ ↦ 1 / 2 * Q1 s ξ - ν s * Q0 s ξ with hΨdef
  have hΨhom : ∀ s ξ (ρ : ℝ), Ψ s (ρ • ξ) = ρ ^ 2 * Ψ s ξ := by
    intro s ξ ρ
    simp only [hΨdef, (hhom s ξ ρ).1, (hhom s ξ ρ).2]
    ring
  set K : Set (Fin m → ℝ) := sphere 0 1 with hK
  have hKc : IsCompact K := isCompact_sphere 0 1
  have hKne : ∀ ξ ∈ K, ξ ≠ 0 := by
    intro ξ hξ h0
    rw [h0, hK, mem_sphere_zero_iff_norm, norm_zero] at hξ
    exact zero_ne_one hξ
  have hnξ₀ : 0 < ‖ξ₀‖ := norm_pos_iff.2 hξ₀
  have hξ₁K : ‖ξ₀‖⁻¹ • ξ₀ ∈ K := by
    rw [hK, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnξ₀.ne']
  have hΨt₀ : 0 ≤ Ψ t₀ (‖ξ₀‖⁻¹ • ξ₀) := by
    rw [hΨhom]
    refine mul_nonneg (sq_nonneg _) ?_
    simp only [hΨdef]
    linarith
  -- bounds on `[c, t₀] × K`
  have hKne' : (Icc c t₀ ×ˢ K).Nonempty := ⟨(t₀, _), ⟨hct.le, le_rfl⟩, hξ₁K⟩
  have hcomp : IsCompact (Icc c t₀ ×ˢ K) := isCompact_Icc.prod hKc
  obtain ⟨q₁, hq₁, hmin⟩ := hcomp.exists_isMinOn hKne' hQ0c.continuousOn
  obtain ⟨q₂, hq₂, hmax⟩ := hcomp.exists_isMaxOn hKne' hQ1c.continuousOn
  have hm₀pos : 0 < Q0 q₁.1 q₁.2 := hpos _ hq₁.1 _ (hKne _ hq₁.2)
  -- the starting time `c'`
  have hev : ∀ᶠ s in 𝓝[>] c, |Q1 q₂.1 q₂.2| / Q0 q₁.1 q₁.2 + 1 < ν s ∧ s < t₀ :=
    (hνlim.eventually_gt_atTop _).and
      (Filter.Eventually.mono (Ioo_mem_nhdsGT hct) fun s hs ↦ hs.2)
  obtain ⟨c', ⟨hνc', hc't₀⟩, hcc'⟩ := (hev.and self_mem_nhdsWithin).exists
  have hcc' : c < c' := hcc'
  have hνc'pos : 0 < ν c' := lt_trans (by positivity) hνc'
  have hneg : ∀ ξ ∈ K, Ψ c' ξ < 0 := by
    intro ξ hξ
    have hmem : ((c', ξ) : ℝ × (Fin m → ℝ)) ∈ Icc c t₀ ×ˢ K := ⟨⟨hcc'.le, hc't₀.le⟩, hξ⟩
    have h1 : Q1 c' ξ ≤ Q1 q₂.1 q₂.2 := hmax hmem
    have h2 : Q0 q₁.1 q₁.2 ≤ Q0 c' ξ := hmin hmem
    have h3 : (|Q1 q₂.1 q₂.2| / Q0 q₁.1 q₁.2 + 1) * Q0 q₁.1 q₁.2 =
        |Q1 q₂.1 q₂.2| + Q0 q₁.1 q₁.2 := by field_simp
    have h4 := mul_lt_mul_of_pos_right hνc' hm₀pos
    have h5 : ν c' * Q0 q₁.1 q₁.2 ≤ ν c' * Q0 c' ξ := mul_le_mul_of_nonneg_left h2 hνc'pos.le
    have h6 : Q1 q₂.1 q₂.2 ≤ |Q1 q₂.1 q₂.2| := le_abs_self _
    have h7 : 0 ≤ |Q1 q₂.1 q₂.2| := abs_nonneg _
    simp only [hΨdef]
    linarith
  have hcont : ContinuousOn (fun q : ℝ × (Fin m → ℝ) ↦ Ψ q.1 q.2) (Icc c' t₀ ×ˢ K) := by
    have hν' : ContinuousOn (fun q : ℝ × (Fin m → ℝ) ↦ ν q.1) (Icc c' t₀ ×ˢ K) :=
      hνc.comp continuous_fst.continuousOn fun q hq ↦ ⟨hcc'.trans_le hq.1.1, hq.1.2⟩
    exact ((continuous_const.mul hQ1c).continuousOn).sub (hν'.mul hQ0c.continuousOn)
  refine false_of_first_touch hKc hc't₀.le hcont hneg hξ₁K hΨt₀ ?_
  intro ts hts ξs hξs hΨ0 hbefore
  obtain ⟨η, d, hd, hψ⟩ := htouch ts ⟨hcc'.trans hts.1, hts.2⟩ ξs (hKne ξs hξs) hΨ0
  have hξcont : Continuous fun s : ℝ ↦ ξs + (s - ts) • η := by fun_prop
  have hξne : ∀ᶠ s in 𝓝 ts, ξs + (s - ts) • η ≠ 0 := by
    have h0 : ξs + (ts - ts) • η ≠ 0 := by simpa using hKne ξs hξs
    exact hξcont.continuousAt.eventually_ne h0
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hψ).mono_left
    (nhdsWithin_mono ts (show Iio ts ⊆ {ts}ᶜ from fun s hs ↦ ne_of_lt hs))
  have hev2 := hslope.eventually (gt_mem_nhds hd)
  have hIoo : ∀ᶠ s in 𝓝[<] ts, s ∈ Ioo c' ts := Ioo_mem_nhdsLT hts.1
  obtain ⟨s, ⟨hs1, hs2⟩, hs3, hs4⟩ :=
    (hIoo.and ((hξne.filter_mono nhdsWithin_le_nhds).and hev2)).exists
  rw [slope_def_field] at hs4
  have hE0 : 1 / 2 * Q1 ts (ξs + (ts - ts) • η) - ν ts * Q0 ts (ξs + (ts - ts) • η) = 0 := by
    rw [sub_self, zero_smul, add_zero]
    exact hΨ0
  rw [hE0, sub_zero] at hs4
  have hEs : 0 < 1 / 2 * Q1 s (ξs + (s - ts) • η) - ν s * Q0 s (ξs + (s - ts) • η) := by
    rcases div_neg_iff.mp hs4 with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.2 (by linarith))
  have hEs' : Ψ s (ξs + (s - ts) • η) < 0 := by
    set ζ := ξs + (s - ts) • η
    have hnζ : 0 < ‖ζ‖ := norm_pos_iff.2 hs3
    have hζK : ‖ζ‖⁻¹ • ζ ∈ K := by
      rw [hK, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnζ.ne']
    have hneg' := hbefore s ⟨hs1.le, hs2⟩ _ hζK
    have hζ : ζ = ‖ζ‖ • (‖ζ‖⁻¹ • ζ) := by rw [smul_smul, mul_inv_cancel₀ hnζ.ne', one_smul]
    rw [hζ, hΨhom]
    exact mul_neg_of_pos_of_neg (by positivity) hneg'
  simp only [hΨdef] at hEs'
  linarith

end RicciGeometry
