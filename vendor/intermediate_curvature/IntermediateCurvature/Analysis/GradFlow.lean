module

public import IntermediateCurvature.Geometry.FlowGlobal
public import IntermediateCurvature.Analysis.Prop31Fields
public import IntermediateCurvature.Metric.LengthSpaceRiemannian

/-!
# Gradient flows: existence, speed and escape bounds

For a flow `Φ` of a vector field `V` (`IsFlow V Φ`, `Geometry/FlowGlobal.lean`) on a Riemannian
manifold whose distance is the Riemannian one (`IsRiemannianManifold`):

* `IsFlow.edist_le_of_mapsTo`: if `‖V‖ ≤ K` on `U` and the trajectory of `x` stays in `U` for
  times in `[0, T]`, then `d(Φ_T x, x) ≤ K T` (the length of the trajectory);
* `IsFlow.edist_le`: with a global bound `‖V‖ ≤ K`, `d(Φ_s x, Φ_t x) ≤ K |s - t|`;
* `IsFlow.neg`: `t ↦ Φ_{-t}` is the flow of `-V`;
* `IsFlow.edist_le_add_of_speed` / **`IsFlow.mem_eball_of_speed`** (local escape
  lemma): if `‖V‖ ≤ K` on `B(q, ρ')` and `ρ + K T ≤ ρ'`, every trajectory starting in `B(q, ρ)`
  stays in `B(q, ρ + K T)` for `|t| ≤ T` (first-exit argument);
* `IsFlow.hasDerivAt_comp`: `d/ds f(Φ_s x) = ⟪∇f, V⟫(Φ_s x)`.

Gradient flows: `IsGradFlow w Φ := IsFlow (∇w) Φ`, and **`exists_isGradFlow`**: a smooth
compactly supported `w` has a global smooth gradient flow.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace IntermediateCurvature

section Speed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {V : Π x : M, TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem IsFlow.mfderiv_curve (hΦ : IsFlow V Φ) (t : ℝ) (x : M) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s ↦ Φ s x) t 1 = V (Φ t x) := by
  rw [(hΦ.hasMFDerivAt t x).mfderiv]
  exact one_smul ℝ (V (Φ t x))

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The reversed flow `t ↦ Φ (-t)` is the flow of `-V`. -/
theorem IsFlow.neg (hΦ : IsFlow V Φ) : IsFlow (fun y ↦ -V y) (fun t ↦ Φ (-t)) where
  zero x := by simp [hΦ.zero]
  add s t x := by simp only [neg_add]; exact hΦ.add _ _ x
  curve x := by
    have h := (hΦ.curve x).comp_mul (-1)
    have e1 : ((fun t ↦ Φ t x) ∘ (· * (-1 : ℝ))) = fun t ↦ Φ (-t) x := by
      funext t; simp
    have e2 : ((-1 : ℝ) • V) = fun y ↦ -V y := by
      funext y; simp
    rwa [e1, e2] at h
  smooth := hΦ.smooth.comp
    (((contDiff_neg.contMDiff).comp contMDiff_fst).prodMk contMDiff_snd)

variable [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- **Speed bound up to the exit time.** If `‖V‖ ≤ K` on `U` and the trajectory of `x` stays in
`U` for times in `[0, T]`, then `d(Φ_T x, x) ≤ K T`. -/
theorem IsFlow.edist_le_of_mapsTo (hΦ : IsFlow V Φ) {K : ℝ} {U : Set M}
    (hK : ∀ y ∈ U, ‖V y‖ ≤ K) {x : M} {T : ℝ} (hT : 0 ≤ T) (hU : ∀ s ∈ Icc 0 T, Φ s x ∈ U) :
    edist (Φ T x) x ≤ ENNReal.ofReal (K * T) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK _ (hU 0 ⟨le_rfl, hT⟩))
  have hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 (fun s ↦ Φ s x) (Icc 0 T) :=
    ((hΦ.contMDiff_curve x).of_le (by exact_mod_cast le_top)).contMDiffOn
  rw [edist_comm, IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  refine (riemannianEDist_le_pathELength hγ (hΦ.zero x) rfl hT).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc ∫⁻ t in Icc 0 T, ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s ↦ Φ s x) t 1‖ₑ
      ≤ ∫⁻ _ in Icc 0 T, ENNReal.ofReal K := setLIntegral_mono measurable_const fun t ht ↦ by
        rw [hΦ.mfderiv_curve, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hK _ (hU t ht))
    _ = ENNReal.ofReal (K * T) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hK0]

/-- **Global speed bound**: `d(Φ_s x, Φ_t x) ≤ K |s - t|` if `‖V‖ ≤ K` everywhere. -/
theorem IsFlow.edist_le (hΦ : IsFlow V Φ) {K : ℝ} (hK : ∀ y, ‖V y‖ ≤ K) (s t : ℝ) (x : M) :
    edist (Φ s x) (Φ t x) ≤ ENNReal.ofReal (K * |s - t|) := by
  wlog hts : t ≤ s generalizing s t
  · rw [edist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hts)
  have h := hΦ.edist_le_of_mapsTo (U := univ) (fun y _ ↦ hK y) (x := Φ t x)
    (sub_nonneg.2 hts) (fun _ _ ↦ mem_univ _)
  rwa [← hΦ.add, sub_add_cancel, ← abs_of_nonneg (sub_nonneg.2 hts)] at h

/-- **Local escape bound, forward time** (first-exit argument). If `‖V‖ ≤ K` on `B(q, ρ')` and
`d(x, q) + K T < ρ'`, then `d(Φ_s x, q) ≤ d(x, q) + K s` for `s ∈ [0, T]`. -/
theorem IsFlow.edist_le_add_of_speed (hΦ : IsFlow V Φ) {q x : M} {K ρ' T : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ Metric.eball q (ENNReal.ofReal ρ'), ‖V y‖ ≤ K)
    (hx : edist x q + ENNReal.ofReal (K * T) < ENNReal.ofReal ρ') :
    ∀ s ∈ Icc 0 T, edist (Φ s x) q ≤ edist x q + ENNReal.ofReal (K * s) := by
  set S : Set ℝ := {τ | edist (Φ τ x) q ≤ edist x q + ENNReal.ofReal (K * τ)} with hS
  have hcurve : Continuous fun τ ↦ Φ τ x := (hΦ.contMDiff_curve x).continuous
  have hSc : IsClosed S := isClosed_le (hcurve.edist continuous_const)
    (continuous_const.add (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hSc.inter isClosed_Icc)
    (by simp [hS, hΦ.zero]) ?_
  rintro τ ⟨hτS, hτ0, hτT⟩
  have hτU : Φ τ x ∈ Metric.eball q (ENNReal.ofReal ρ') := by
    refine lt_of_le_of_lt hτS (lt_of_le_of_lt ?_ hx)
    gcongr
  have hO : (fun σ ↦ Φ σ x) ⁻¹' Metric.eball q (ENNReal.ofReal ρ') ∈ 𝓝 τ :=
    hcurve.continuousAt.preimage_mem_nhds (Metric.isOpen_eball.mem_nhds hτU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hO
  refine mem_of_superset (Ioo_mem_nhdsGT (show τ < τ + δ by linarith)) fun σ hσ ↦ ?_
  have hmaps : ∀ u ∈ Icc 0 (σ - τ), Φ u (Φ τ x) ∈ Metric.eball q (ENNReal.ofReal ρ') := by
    intro u hu
    rw [← hΦ.add]
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, hσ.1, hσ.2]
  have h1 := hΦ.edist_le_of_mapsTo hK (sub_nonneg.2 hσ.1.le) hmaps
  rw [← hΦ.add, sub_add_cancel] at h1
  show edist (Φ σ x) q ≤ edist x q + ENNReal.ofReal (K * σ)
  calc edist (Φ σ x) q ≤ edist (Φ σ x) (Φ τ x) + edist (Φ τ x) q := edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (K * (σ - τ)) + (edist x q + ENNReal.ofReal (K * τ)) := add_le_add h1 hτS
    _ = edist x q + ENNReal.ofReal (K * σ) := by
      rw [add_left_comm, ← ENNReal.ofReal_add (mul_nonneg hK0 (sub_nonneg.2 hσ.1.le))
        (mul_nonneg hK0 hτ0)]
      congr 2; ring

/-- **Local escape lemma.** If `‖V‖ ≤ K` on `B(q, ρ')` and `ρ + K T ≤ ρ'`, every
trajectory starting in `B(q, ρ)` stays in `B(q, ρ + K T)` for times `|s| ≤ T`. -/
theorem IsFlow.mem_eball_of_speed (hΦ : IsFlow V Φ) {q x : M} {K ρ ρ' T : ℝ} (hK0 : 0 ≤ K)
    (hρ : ρ + K * T ≤ ρ') (hK : ∀ y ∈ Metric.eball q (ENNReal.ofReal ρ'), ‖V y‖ ≤ K)
    (hx : x ∈ Metric.eball q (ENNReal.ofReal ρ)) {s : ℝ} (hs : |s| ≤ T) :
    Φ s x ∈ Metric.eball q (ENNReal.ofReal (ρ + K * T)) := by
  have hT : 0 ≤ T := (abs_nonneg s).trans hs
  have hρ0 : 0 ≤ ρ := by
    by_contra h
    simp [ENNReal.ofReal_of_nonpos (le_of_not_ge h)] at hx
  have hsum : edist x q + ENNReal.ofReal (K * T) < ENNReal.ofReal (ρ + K * T) := by
    rw [ENNReal.ofReal_add hρ0 (mul_nonneg hK0 hT)]
    exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hx
  have hx' : edist x q + ENNReal.ofReal (K * T) < ENNReal.ofReal ρ' :=
    hsum.trans_le (ENNReal.ofReal_le_ofReal hρ)
  have key : ∀ {Ψ : ℝ → M → M} {W : Π x : M, TangentSpace 𝓘(ℝ, E) x}, IsFlow W Ψ →
      (∀ y ∈ Metric.eball q (ENNReal.ofReal ρ'), ‖W y‖ ≤ K) → ∀ σ ∈ Icc 0 T,
      Ψ σ x ∈ Metric.eball q (ENNReal.ofReal (ρ + K * T)) := by
    intro Ψ W hΨ hW σ hσ
    refine lt_of_le_of_lt (hΨ.edist_le_add_of_speed hK0 hW hx' σ hσ) (lt_of_le_of_lt ?_ hsum)
    gcongr
    exact hσ.2
  rcases le_total 0 s with h0 | h0
  · exact key hΦ hK s ⟨h0, (le_abs_self s).trans hs⟩
  · have := key hΦ.neg (fun y hy ↦ by rw [norm_neg]; exact hK y hy) (-s)
      ⟨neg_nonneg.2 h0, (neg_le_abs s).trans hs⟩
    simpa using this

end Speed

section Grad

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- `Φ` is the (global, smooth) **gradient flow** of `w`. -/
abbrev IsGradFlow (w : M → ℝ) (Φ : ℝ → M → M) : Prop := IsFlow (rgrad (E := 𝔼 n) w) Φ

/-- **Existence of the gradient flow** of a smooth compactly supported function. -/
theorem exists_isGradFlow {w : M → ℝ} (hw : CMDiff ∞ w) (hwc : HasCompactSupport w) :
    ∃ Φ : ℝ → M → M, IsGradFlow (n := n) w Φ :=
  exists_isFlow (contMDiff_infty.2 fun k ↦ contMDiff_rgrad_nat hw k) hwc
    fun y hy ↦ by rw [rgrad, mvfderiv_eq_zero_of_notMem_tsupport hy, map_zero]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
/-- **Derivative along the flow**: `d/ds f(Φ_s x) = ⟪∇f, V⟫(Φ_t x)` at `s = t`. -/
theorem IsFlow.hasDerivAt_comp {V : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {Φ : ℝ → M → M}
    (hΦ : IsFlow V Φ) {f : M → ℝ} {t : ℝ} {x : M} (hf : MDiffAt f (Φ t x)) :
    HasDerivAt (fun s ↦ f (Φ s x)) ⟪rgrad (E := 𝔼 n) f (Φ t x), V (Φ t x)⟫ t := by
  have h := hf.hasMFDerivAt.comp t (hΦ.hasMFDerivAt t x)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ f (Φ s x)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) f (Φ t x) (V (Φ t x)))) :=
    h.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) ↦ by
      change mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) f (Φ t x) (r • V (Φ t x)) =
        r • mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) f (Φ t x) (V (Φ t x))
      exact map_smul _ r _)
  rw [inner_rgrad]
  exact hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.mp h2)

end Grad

end IntermediateCurvature
