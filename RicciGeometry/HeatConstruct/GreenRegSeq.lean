module

public import RicciGeometry.HeatConstruct.GreenOp
public import RicciGeometry.Poisson.ClosedPoisson

/-!
# A closed Poisson sequence for the Green operator on `L²₀`

For `f ∈ L²₀(M)` choose smooth mean-zero `s_k` with `‖s_k - f‖ ≤ 2^{-k}/(2K)`.  The functions
`φ_k = G s_k` form a *closed Poisson sequence* for
`Δu = -f` with the (measurable) right-hand side `-f`, and `lim φ_k = G f` almost everywhere.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- `G` is additive on differences of smooth mean-zero functions. -/
theorem heatGReg_Fn_sub (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {f g : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) (hf0 : ∫ x, f x ∂μ = 0)
    (hg : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ g) (hg0 : ∫ x, g x ∂μ = 0) :
    heatGreenFn hn hμ (f - g) = heatGreenFn hn hμ f - heatGreenFn hn hμ g := by
  have hg' : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ ((-1 : ℝ) • g) := by
    have h : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (fun x ↦ (-1 : ℝ) * g x) := contMDiff_const.mul hg
    exact h
  have hg0' : ∫ x, ((-1 : ℝ) • g) x ∂μ = 0 := by
    show ∫ x, (-1 : ℝ) * g x ∂μ = 0
    rw [integral_const_mul, hg0, mul_zero]
  have e : f - g = f + (-1 : ℝ) • g := by ext z; simp [sub_eq_add_neg]
  rw [e, heatGreenFn_add hn hμ hf hf0 hg' hg0', heatGreenFn_smul hn hμ (-1) hg hg0]
  ext z
  simp [sub_eq_add_neg]

/-- Squared `L²` distance of smooth mean-zero functions. -/
theorem heatGReg_sq_integral (hμ : IsRiemannianVolume n M μ) (a b : heatGreenSub hμ) :
    ∫ x, ((a : C(M, ℝ)) x - (b : C(M, ℝ)) x) ^ 2 ∂μ =
      ‖heatGreenEmb hμ a - heatGreenEmb hμ b‖ ^ 2 := by
  have h := heatGreen_norm_sq hμ ((a : C(M, ℝ)) - (b : C(M, ℝ)))
  have e : heatL2ToL2 hμ ((a : C(M, ℝ)) - (b : C(M, ℝ))) =
      ((heatGreenEmb hμ a - heatGreenEmb hμ b : heatL2Zero hμ) : Lp ℝ 2 μ) := by
    rw [map_sub, ← heatGreenEmb_coe, ← heatGreenEmb_coe]
    rfl
  rw [e] at h
  have e2 : ‖((heatGreenEmb hμ a - heatGreenEmb hμ b : heatL2Zero hμ) : Lp ℝ 2 μ)‖ =
      ‖heatGreenEmb hμ a - heatGreenEmb hμ b‖ := rfl
  rw [e2] at h
  simpa using h.symm

/-- **A closed Poisson sequence for `Δu = -f`, `f ∈ L²₀`, converging to `Gf`.** -/
theorem heatGReg_exists_seq (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (f : heatL2Zero hμ) :
    ∃ (φ : ℕ → M → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ Fm : M → ℝ, Fm =ᵐ[μ] ⇑(f : Lp ℝ 2 μ) →
        IsClosedPoissonSeq (n := n) μ (fun x ↦ -Fm x) C φ) ∧
      ∀ᵐ x ∂μ, limFn φ x = ((heatGreenOp hn hμ f : heatL2Zero hμ) : Lp ℝ 2 μ) x := by
  obtain ⟨C0, hC0, hb⟩ := heatGreen_bound hn hμ
  set K : ℝ := max C0 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKC : C0 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  set r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k / (2 * K) with hr
  have hr0 : ∀ k, 0 < r k := fun k ↦ by positivity
  choose s hs using fun k ↦
    Metric.denseRange_iff.1 (heatGreenEmb_denseRange hμ) f (r k) (hr0 k)
  set sf : ℕ → M → ℝ := fun k ↦ ((s k : C(M, ℝ)) : M → ℝ) with hsf
  have hsfs : ∀ k, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (sf k) := fun k ↦ heatGreenSub_smooth hμ (s k)
  have hsf0 : ∀ k, ∫ x, sf k x ∂μ = 0 := fun k ↦ heatGreenSub_mean hμ (s k)
  set φ : ℕ → M → ℝ := fun k ↦ heatGreenFn hn hμ (sf k) with hφ
  have hφs := fun k ↦ heatGreenFn_spec hn hμ (hsfs k) (hsf0 k)
  have hgs : ∀ k l, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (sf k - sf l) := fun k l ↦ (hsfs k).sub (hsfs l)
  have hg0 : ∀ k l, ∫ x, (sf k - sf l) x ∂μ = 0 := fun k l ↦ by
    show ∫ x, (sf k x - sf l x) ∂μ = 0
    rw [integral_sub (heatGreen_integrable hμ (hsfs k).continuous)
      (heatGreen_integrable hμ (hsfs l).continuous), hsf0, hsf0, sub_self]
  have hdiff : ∀ k l, φ k - φ l = heatGreenFn hn hμ (sf k - sf l) := fun k l ↦
    (heatGReg_Fn_sub hn hμ (hsfs k) (hsf0 k) (hsfs l) (hsf0 l)).symm
  have hA : ∀ N k l, N ≤ k → N ≤ l → ∫ x, (sf k x - sf l x) ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ N / K := by
    intro N k l hk hl
    have h1 := heatGReg_sq_integral hμ (s k) (s l)
    have rle : ∀ j, N ≤ j → r j ≤ r N := fun j hj ↦
      div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) (by positivity)
    have h2 : ‖heatGreenEmb hμ (s k) - heatGreenEmb hμ (s l)‖ ≤ (1 / 2 : ℝ) ^ N / K := by
      have d1 := hs k
      have d2 := hs l
      rw [dist_comm, dist_eq_norm] at d1 d2
      have e : heatGreenEmb hμ (s k) - heatGreenEmb hμ (s l) =
          (heatGreenEmb hμ (s k) - f) - (heatGreenEmb hμ (s l) - f) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := rle k hk
      have := rle l hl
      have e2 : (1 / 2 : ℝ) ^ N / K = 2 * r N := by rw [hr]; field_simp
      rw [e2]
      linarith
    calc ∫ x, (sf k x - sf l x) ^ 2 ∂μ
        = ‖heatGreenEmb hμ (s k) - heatGreenEmb hμ (s l)‖ ^ 2 := h1
      _ ≤ ((1 / 2 : ℝ) ^ N / K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = (1 / 4 : ℝ) ^ N / K ^ 2 := by
          rw [div_pow, ← pow_mul, mul_comm N 2, pow_mul]; norm_num
      _ ≤ (1 / 4 : ℝ) ^ N / K :=
          div_le_div_of_nonneg_left (by positivity) hK0 (by nlinarith)
  -- the embedded classes converge to `f`
  set e : ℕ → heatL2Zero hμ := fun k ↦ heatGreenEmb hμ (s k) with he
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).div_const (2 * K)
    rw [zero_div] at h
    exact h
  have he_tend : Tendsto e atTop (𝓝 f) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ((dist_comm _ _).trans_le (hs k).le)) hr_tend
  have hseq : ∀ Fm : M → ℝ, Fm =ᵐ[μ] ⇑(f : Lp ℝ 2 μ) →
      IsClosedPoissonSeq (n := n) μ (fun x ↦ -Fm x) (C0 ^ 2) φ := by
    intro Fm hFm
    refine ⟨fun k ↦ (hφs k).1, fun k ↦ (hφs k).2.2, fun N k l hk hl ↦ ?_,
      fun N k l hk hl ↦ ?_, fun ψ hψ ↦ ?_⟩
    · have hb' := (hb _ (hgs k l) (hg0 k l)).1
      have e1 : (fun x ↦ (φ k x - φ l x) ^ 2) =
          fun x ↦ (heatGreenFn hn hμ (sf k - sf l) x) ^ 2 := by
        funext x; rw [← hdiff k l]; rfl
      rw [e1]
      have h3 := hA N k l hk hl
      have h4 : (1 / 4 : ℝ) ^ N / K ≤ (1 / 4 : ℝ) ^ N := div_le_self (by positivity) hK1
      have h5 : ∫ x, (sf k - sf l) x ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ N := h3.trans h4
      calc _ ≤ C0 ^ 2 * ∫ x, (sf k - sf l) x ^ 2 ∂μ := hb'
        _ ≤ C0 ^ 2 * (1 / 4 : ℝ) ^ N := mul_le_mul_of_nonneg_left h5 (by positivity)
    · have hb' := (hb _ (hgs k l) (hg0 k l)).2
      rw [hdiff k l]
      have h3 := hA N k l hk hl
      have h6 : C0 * ((1 / 4 : ℝ) ^ N / K) ≤ (1 / 4 : ℝ) ^ N := by
        calc C0 * ((1 / 4 : ℝ) ^ N / K) ≤ K * ((1 / 4 : ℝ) ^ N / K) :=
              mul_le_mul_of_nonneg_right hKC (by positivity)
          _ = (1 / 4 : ℝ) ^ N := by field_simp
      calc _ ≤ C0 * ∫ x, (sf k - sf l) x ^ 2 ∂μ := hb'
        _ ≤ C0 * ((1 / 4 : ℝ) ^ N / K) := mul_le_mul_of_nonneg_left h3 hC0
        _ ≤ _ := h6
    · -- first variation
      set ψc : C(M, ℝ) := ⟨ψ, hψ.continuous⟩ with hψc
      have hkey : ∀ k, ∫ x, -Fm x * ψ x ∂μ + dirE (n := n) μ (φ k) ψ =
          ⟪heatL2ToL2 hμ ψc, ((e k : heatL2Zero hμ) : Lp ℝ 2 μ) - (f : Lp ℝ 2 μ)⟫ := by
        intro k
        have i1 : ⟪heatL2ToL2 hμ ψc, ((e k : heatL2Zero hμ) : Lp ℝ 2 μ)⟫ =
            ∫ x, ψ x * sf k x ∂μ := by
          rw [he]; simp only
          rw [heatGreenEmb_coe, heatL2_inner_toL2]
          rfl
        have i2 : ⟪heatL2ToL2 hμ ψc, (f : Lp ℝ 2 μ)⟫ = ∫ x, Fm x * ψ x ∂μ := by
          rw [MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hFm, heatL2ToL2_ae hμ ψc] with x h1 h2
          rw [h2, h1]
          simp only [RCLike.inner_apply, conj_trivial]
          rfl
        have i3 : dirE (n := n) μ (φ k) ψ = ∫ x, ψ x * sf k x ∂μ := by
          have h := integral_mul_rlap hμ (f := ψ) (h := φ k) (hψ.of_le (by simp))
            ((hφs k).1.of_le (by simp)) isCompact_univ (K := univ)
            (fun z hz ↦ absurd (mem_univ z) hz)
          have e3 : (fun z ↦ ψ z * rlap (𝔼 n) (φ k) z) = fun z ↦ -(ψ z * sf k z) :=
            funext fun z ↦ by rw [(hφs k).2.1 z]; ring
          rw [e3, integral_neg] at h
          unfold dirE
          have e4 : (fun x ↦ ⟪rgrad (E := 𝔼 n) (φ k) x, rgrad (E := 𝔼 n) ψ x⟫) =
              fun x ↦ ⟪rgrad (E := 𝔼 n) ψ x, rgrad (E := 𝔼 n) (φ k) x⟫ :=
            funext fun x ↦ real_inner_comm _ _
          rw [e4]
          linarith
        have e5 : (fun x ↦ -Fm x * ψ x) = fun x ↦ -(Fm x * ψ x) := funext fun x ↦ by ring
        rw [inner_sub_right, i1, i2, i3, e5, integral_neg]
        ring
      simp_rw [hkey]
      have ht : Tendsto (fun k ↦ ((e k : heatL2Zero hμ) : Lp ℝ 2 μ)) atTop (𝓝 (f : Lp ℝ 2 μ)) :=
        (continuous_subtype_val.tendsto f).comp he_tend
      have := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := heatL2ToL2 hμ ψc))
        (ht.sub (tendsto_const_nhds (x := (f : Lp ℝ 2 μ))))
      simpa using this
  refine ⟨φ, C0 ^ 2, by positivity, hseq, ?_⟩
  -- identification of the limit
  have hD0 := hseq _ Filter.EventuallyEq.rfl
  obtain ⟨hae, hL2⟩ := hD0.l2 hμ (by positivity)
  set L : Lp ℝ 2 μ := ((heatGreenOp hn hμ f : heatL2Zero hμ) : Lp ℝ 2 μ) with hL
  have hGt : Tendsto (fun k ↦ ((heatGreenOp hn hμ (e k) : heatL2Zero hμ) : Lp ℝ 2 μ)) atTop
      (𝓝 L) :=
    (continuous_subtype_val.tendsto _).comp (((heatGreenOp hn hμ).continuous.tendsto f).comp he_tend)
  have hGt' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ L).1 hGt
  have hGae : ∀ k, ⇑((heatGreenOp hn hμ (e k) : heatL2Zero hμ) : Lp ℝ 2 μ) =ᵐ[μ] φ k := fun k ↦ by
    rw [he]; simp only
    rw [heatGreenOp_toL2]
    exact heatL2ToL2_ae hμ _
  have hd : Tendsto (fun k ↦ eLpNorm (⇑L - φ k) 2 μ) atTop (𝓝 0) := by
    refine hGt'.congr fun k ↦ ?_
    rw [eLpNorm_sub_comm]
    exact eLpNorm_congr_ae (by
      filter_upwards [hGae k] with x hx
      simp [hx])
  have hmeas : AEStronglyMeasurable (limFn φ) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hφs k).1.continuous.aestronglyMeasurable) hae
  have hle : ∀ k, eLpNorm (⇑L - limFn φ) 2 μ ≤ eLpNorm (⇑L - φ k) 2 μ +
      eLpNorm (φ k - limFn φ) 2 μ := fun k ↦ by
    have := eLpNorm_add_le (f := ⇑L - φ k) (g := φ k - limFn φ) (p := 2) (μ := μ) (by norm_num)
    simpa using this
  have hzero : eLpNorm (⇑L - limFn φ) 2 μ = 0 := by
    refine le_antisymm ?_ bot_le
    have := hd.add hL2
    rw [add_zero] at this
    exact ge_of_tendsto' this hle
  rw [eLpNorm_eq_zero_iff (by norm_num)] at hzero
  filter_upwards [hzero] with x hx
  exact (sub_eq_zero.1 (by simpa using hx)).symm

end RicciGeometry
