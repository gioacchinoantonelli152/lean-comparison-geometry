module

public import RicciGeometry.HeatConstruct.GreenOp
public import RicciGeometry.HeatConstruct.SpectralRellich

/-!
# Compactness of the Green operator on `L²₀(M)` (heat-kernel construction)

* `heatSpec_green_subseq`: for smooth mean-zero `f_k` with `‖f_k‖ ≤ 2`, a subsequence of
  `G f_k` converges in `L²₀` (Rellich, via `heatSpec_rellich`, and completeness of `L²₀`);
* `heatSpec_green_seq`: the same for `G x_k` with `‖x_k‖ ≤ 1` in `L²₀` (density);
* `heatGreenOp_isCompactOperator`: `IsCompactOperator (heatGreenOp hn hμ)`.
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

/-- Distance in `L²₀` between the images `G f`, `G g` of smooth mean-zero functions, squared. -/
theorem heatSpec_norm_sq_green_sub (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (f g : heatGreenSub hμ) :
    ‖heatGreenZ hn hμ f - heatGreenZ hn hμ g‖ ^ 2 =
      ∫ x, (heatGreenFn hn hμ ((f : C(M, ℝ)) : M → ℝ) x -
        heatGreenFn hn hμ ((g : C(M, ℝ)) : M → ℝ) x) ^ 2 ∂μ := by
  have h : ((heatGreenZ hn hμ f - heatGreenZ hn hμ g : heatL2Zero hμ) : Lp ℝ 2 μ) =
      heatL2ToL2 hμ (heatGreenCM hn hμ f - heatGreenCM hn hμ g) := by
    rw [map_sub]; rfl
  have h2 : ‖heatGreenZ hn hμ f - heatGreenZ hn hμ g‖ =
      ‖heatL2ToL2 hμ (heatGreenCM hn hμ f - heatGreenCM hn hμ g)‖ := by
    rw [← h]; rfl
  rw [h2, heatGreen_norm_sq]
  rfl

/-- **Rellich for the Green operator**: for smooth mean-zero `f_k` with `‖f_k‖_{L²} ≤ 2`, a
subsequence of `G f_k` converges in `L²₀`. -/
theorem heatSpec_green_subseq (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (f : ℕ → heatGreenSub hμ) (hb : ∀ k, ‖heatGreenEmb hμ (f k)‖ ≤ 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : heatL2Zero hμ,
      Tendsto (fun k ↦ heatGreenZ hn hμ (f (φ k))) atTop (𝓝 z) := by
  have := heatGreen_completeZero hμ
  obtain ⟨C, hC0, hCb⟩ := heatGreen_bound hn hμ
  set u : ℕ → M → ℝ := fun k ↦ heatGreenFn hn hμ ((f k : C(M, ℝ)) : M → ℝ) with hu
  have hF : ∀ k, ∫ x, (f k : C(M, ℝ)) x ^ 2 ∂μ ≤ 4 := fun k ↦ by
    rw [← heatGreen_norm_sq hμ]
    have := hb k
    have h0 := norm_nonneg (heatGreenEmb hμ (f k))
    have e : ‖heatL2ToL2 hμ (f k : C(M, ℝ))‖ = ‖heatGreenEmb hμ (f k)‖ := rfl
    rw [e]; nlinarith
  have hFn : ∀ k, 0 ≤ ∫ x, (f k : C(M, ℝ)) x ^ 2 ∂μ := fun k ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨φ, hφ, hc⟩ := heatSpec_rellich hμ (B := 4 * C ^ 2 + 4 * C) u
    (fun k ↦ (heatGreenFn_spec hn hμ (heatGreenSub_smooth hμ (f k))
      (heatGreenSub_mean hμ (f k))).1)
    (fun k ↦ by
      have := (hCb _ (heatGreenSub_smooth hμ (f k)) (heatGreenSub_mean hμ (f k))).1
      have := hF k
      nlinarith [sq_nonneg C, mul_nonneg hC0 hC0, hFn k])
    (fun k ↦ by
      have := (hCb _ (heatGreenSub_smooth hμ (f k)) (heatGreenSub_mean hμ (f k))).2
      have := hF k
      nlinarith [sq_nonneg C, mul_nonneg hC0 hC0, hFn k, mul_nonneg hC0 (hFn k)])
  refine ⟨φ, hφ, ?_⟩
  have hcs : CauchySeq (fun k ↦ heatGreenZ hn hμ (f (φ k))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := heatSpec_norm_sq_green_sub hn hμ (f (φ k)) (f (φ l))
    have h2 := hN k hk l hl
    have h3 : ‖heatGreenZ hn hμ (f (φ k)) - heatGreenZ hn hμ (f (φ l))‖ ^ 2 < ε ^ 2 := by
      rw [h1]; exact h2
    by_contra hge
    push_neg at hge
    nlinarith [norm_nonneg (heatGreenZ hn hμ (f (φ k)) - heatGreenZ hn hμ (f (φ l)))]
  exact cauchySeq_tendsto_of_complete hcs

/-- Subsequence convergence of `G x_k` for a bounded sequence `x_k` in `L²₀`. -/
theorem heatSpec_green_seq (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (x : ℕ → heatL2Zero hμ) (hx : ∀ k, ‖x k‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : heatL2Zero hμ,
      Tendsto (fun k ↦ heatGreenOp hn hμ (x (φ k))) atTop (𝓝 z) := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  have hex : ∀ k, ∃ f : heatGreenSub hμ, dist (heatGreenEmb hμ f) (x k) < 1 / ((k : ℝ) + 1) :=
    fun k ↦ by
      obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 (heatGreenEmb_denseRange hμ) (x k) _ (hpos k)
      exact ⟨y, by rwa [dist_comm]⟩
  choose f hf using hex
  have hb : ∀ k, ‖heatGreenEmb hμ (f k)‖ ≤ 2 := fun k ↦ by
    have h1 := hf k
    rw [dist_eq_norm] at h1
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc ‖heatGreenEmb hμ (f k)‖ = ‖(heatGreenEmb hμ (f k) - x k) + x k‖ := by rw [sub_add_cancel]
      _ ≤ ‖heatGreenEmb hμ (f k) - x k‖ + ‖x k‖ := norm_add_le _ _
      _ ≤ 2 := by linarith [hx k]
  obtain ⟨φ, hφ, z, hz⟩ := heatSpec_green_subseq hn hμ f hb
  refine ⟨φ, hφ, z, ?_⟩
  set L := heatGreenOp hn hμ with hL
  have hw : Tendsto (fun k ↦ L (x (φ k) - heatGreenEmb hμ (f (φ k)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ ‖L‖ * (1 / ((φ k : ℝ) + 1))) (fun k ↦ ?_) ?_
    · refine (L.le_opNorm _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := hf (φ k)
      rw [dist_eq_norm, ← norm_neg, neg_sub] at this
      exact this.le
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa using h.const_mul ‖L‖
  have h := hz.add hw
  rw [add_zero] at h
  refine h.congr fun k ↦ ?_
  rw [map_sub, hL, heatGreenOp_embed]
  abel

/-- **Compactness of the Green operator on `L²₀(M)`.** -/
theorem heatGreenOp_isCompactOperator (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    IsCompactOperator (heatGreenOp hn hμ) := by
  set L := heatGreenOp hn hμ with hL
  set S : Set (heatL2Zero hμ) := L '' closedBall 0 1 with hS
  have hseq : IsSeqCompact (closure S) := by
    intro y hy
    have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
    have hex : ∀ k : ℕ, ∃ x : heatL2Zero hμ, ‖x‖ ≤ 1 ∧ dist (y k) (L x) < 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨b, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (hy k) _ (hpos k)
      exact ⟨x, mem_closedBall_zero_iff.1 hx, hd⟩
    choose x hx hd using hex
    obtain ⟨φ, hφ, z, hz⟩ := heatSpec_green_seq hn hμ x hx
    have hzS : z ∈ closure S :=
      mem_closure_of_tendsto hz (Eventually.of_forall fun k ↦
        ⟨x (φ k), mem_closedBall_zero_iff.2 (hx _), rfl⟩)
    refine ⟨z, hzS, φ, hφ, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 := (tendsto_iff_dist_tendsto_zero.1 hz)
    have h2 : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have h3 := h2.add h1
    rw [add_zero] at h3
    refine squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_) h3
    exact (dist_triangle _ (L (x (φ k))) _).trans (add_le_add (hd (φ k)).le le_rfl)
  refine ⟨closure S, hseq.isCompact, ?_⟩
  refine mem_of_superset (closedBall_mem_nhds (0 : heatL2Zero hμ) one_pos) fun v hv ↦ ?_
  exact subset_closure ⟨v, hv, rfl⟩

end RicciGeometry
