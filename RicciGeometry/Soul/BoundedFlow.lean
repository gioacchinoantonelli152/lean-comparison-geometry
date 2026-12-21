module

public import IntermediateCurvature.Analysis.Cutoff
public import IntermediateCurvature.Geometry.FlowGlobal
public import IntermediateCurvature.Geometry.HopfRinowRiemannianComplete

/-!
# Complete smooth flow of a bounded smooth vector field

* `edist_flow_le` -- a flow of a field of norm `≤ 1` moves points by at most `|t|`;
* `exists_isFlow_of_norm_le_one` -- a smooth field `X` with `‖X x‖ ≤ 1` on a complete connected
  Riemannian manifold has a global flow `Φ` (`IsFlow X Φ`: group law, integral curves, joint
  `C^∞` smoothness).

Proof: cut `X` off by the compactly supported `β_m` (equal to `1` on the ball of radius `m + 1`),
take the IC flow `Φ_m` of `β_m X`, glue by uniqueness of integral curves using `d(Φ_m t p, p) ≤ |t|`.
The connectedness hypothesis is needed by the IC cutoff.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- A flow of a vector field of norm `≤ 1` moves every point by at most `|t|` (R4). -/
theorem edist_flow_le {Y : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {Ψ : ℝ → M → M}
    (hΨ : IsFlow Y Ψ) (hY : ∀ x, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (Y x) ≤ 1)
    (t : ℝ) (p : M) : edist (Ψ t p) p ≤ ENNReal.ofReal |t| := by
  have key : ∀ a b : ℝ, a ≤ b → edist (Ψ a p) (Ψ b p) ≤ ENNReal.ofReal (b - a) := by
    intro a b hab
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) ∞ (fun s ↦ Ψ s p) (Icc a b) :=
      (hΨ.contMDiff_curve p).contMDiffOn
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, 𝔼 n))]
    refine (riemannianEDist_le_pathELength (a := a) (b := b) (γ := fun s ↦ Ψ s p)
      (hγ.of_le (by exact_mod_cast le_top)) rfl rfl hab).trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    have h1 : ∀ s, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n) (fun s ↦ Ψ s p) s 1‖ₑ ≤ 1 := by
      intro s
      rw [(hΨ.hasMFDerivAt s p).mfderiv]
      have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (Ψ s p))) (1 : ℝ) = Y (Ψ s p) := by simp
      refine (congrArg (fun z ↦ ‖z‖ₑ) e).trans_le ?_
      show ‖Y (Ψ s p)‖ₑ ≤ 1
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (hY _)
    refine (setLIntegral_mono' measurableSet_Icc fun s _ ↦ h1 s).trans ?_
    simp
  rcases le_total 0 t with ht | ht
  · have := key 0 t ht
    rw [hΨ.zero, sub_zero] at this
    rw [abs_of_nonneg ht, edist_comm]; exact this
  · have := key t 0 ht
    rw [hΨ.zero, zero_sub] at this
    rw [abs_of_nonpos ht]; exact this

section Bounded

variable [CompleteSpace M] [ConnectedSpace M]

/-- **Complete smooth flow of a bounded smooth field**. -/
theorem exists_isFlow_of_norm_le_one
    (X : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x)
    (hX : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)))
    (hb : ∀ x, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (X x) ≤ 1) :
    ∃ Φ : ℝ → M → M, IsFlow X Φ := by
  classical
  by_cases hM : Nonempty M
  swap
  · exact ⟨fun _ x ↦ x, ⟨fun x ↦ (hM ⟨x⟩).elim, fun _ _ x ↦ (hM ⟨x⟩).elim,
      fun x ↦ (hM ⟨x⟩).elim, fun q ↦ (hM ⟨q.2⟩).elim⟩⟩
  obtain ⟨o⟩ := hM
  -- the cutoffs
  have hcut : ∀ m : ℕ, ∃ f : M → ℝ, CMDiff ∞ f ∧ (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ closedEBall o (ENNReal.ofReal ((m : ℝ) + 1)), f y = 1) ∧ HasCompactSupport f :=
    fun m ↦ by
      obtain ⟨f, h1, h2, h3, -, h5, -⟩ := exists_smooth_cutoff (E := 𝔼 n) o
        (r := (m : ℝ) + 1) (by positivity)
      exact ⟨f, h1, h2, h3, h5⟩
  choose β hβs hβr hβ1 hβc using hcut
  set Y : ℕ → Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x := fun m x ↦ β m x • X x with hYdef
  have hYs : ∀ m, CMDiff ∞ (T% (Y m)) := fun m ↦ (hβs m).smul_section hX
  have hY0 : ∀ m, ∀ x ∉ tsupport (β m), Y m x = 0 := fun m x hx ↦ by
    simp [hYdef, image_eq_zero_of_notMem_tsupport hx]
  have hYb : ∀ m x, @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (Y m x) ≤ 1 := fun m x ↦ by
    show ‖β m x • X x‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβr m x).1]
    calc β m x * ‖X x‖ ≤ 1 * 1 :=
          mul_le_mul (hβr m x).2 (hb x) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  choose Φm hΦm using fun m ↦ exists_isFlow (hYs m) (hβc m).isCompact (hY0 m)
  -- distance from the base point
  set d : M → ℝ := fun p ↦ (edist o p).toReal with hd
  have hfin : ∀ a b : M, edist a b ≠ ⊤ := edist_ne_top_of_connectedSpace
  have hdmove : ∀ (m : ℕ) (s : ℝ) (p : M), d (Φm m s p) ≤ d p + |s| := fun m s p ↦ by
    have h1' : edist p (Φm m s p) ≤ ENNReal.ofReal |s| := by
      rw [edist_comm]; exact edist_flow_le (hΦm m) (hYb m) s p
    have h := (edist_triangle o p (Φm m s p)).trans (add_le_add le_rfl h1')
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _ _, ENNReal.ofReal_ne_top⟩) h
    rwa [ENNReal.toReal_add (hfin _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  have hβone : ∀ (m : ℕ) (q : M), d q ≤ (m : ℝ) + 1 → β m q = 1 := fun m q hq ↦ by
    refine hβ1 m q ?_
    rw [mem_closedEBall', ← ENNReal.ofReal_toReal (hfin o q)]
    exact ENNReal.ofReal_le_ofReal hq
  have hYeq : ∀ (m : ℕ) (q : M), d q ≤ (m : ℝ) + 1 → Y m q = X q := fun m q hq ↦ by
    simp [hYdef, hβone m q hq]
  have hX1 : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) :=
    hX.of_le (by exact_mod_cast le_top)
  -- agreement of two cutoff flows
  have hagree : ∀ (m m' : ℕ) (t : ℝ) (p : M), d p + |t| < (m : ℝ) + 1 →
      d p + |t| < (m' : ℝ) + 1 →
      Φm m t p = Φm m' t p := by
    intro m m' t p h1 h2
    set T : ℝ := min ((m : ℝ) + 1 - d p) ((m' : ℝ) + 1 - d p) with hT
    have hTt : |t| < T := lt_min (by linarith) (by linarith)
    have hT0 : 0 < T := lt_of_le_of_lt (abs_nonneg t) hTt
    have hcurve : ∀ k : ℕ, (k : ℝ) + 1 - d p ≥ T → IsMIntegralCurveOn (fun s ↦ Φm k s p) X
        (Ioo (-T) T) := by
      intro k hk s hs
      have hs' : |s| < T := abs_lt.2 ⟨hs.1, hs.2⟩
      have hdk : d (Φm k s p) ≤ k + 1 := by
        have := hdmove k s p; linarith
      have := ((hΦm k).curve p s).hasMFDerivWithinAt (s := Ioo (-T) T)
      rwa [hYeq k _ hdk] at this
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) (a := -T) (b := T)
      ⟨by linarith, hT0⟩ hX1 (hcurve m (min_le_left _ _)) (hcurve m' (min_le_right _ _))
      (by simp [(hΦm m).zero, (hΦm m').zero])
    exact heq ⟨by linarith [neg_abs_le t], lt_of_le_of_lt (le_abs_self t) hTt⟩
  -- the glued flow
  let N : ℝ → M → ℕ := fun t p ↦ ⌈d p + |t|⌉₊
  have hN : ∀ t p, d p + |t| < N t p + 1 := fun t p ↦ by
    have := Nat.le_ceil (d p + |t|)
    show d p + |t| < (⌈d p + |t|⌉₊ : ℝ) + 1
    linarith
  let Φ : ℝ → M → M := fun t p ↦ Φm (N t p) t p
  have hΦeq : ∀ (m : ℕ) (t : ℝ) (p : M), d p + |t| < (m : ℝ) + 1 → Φ t p = Φm m t p := fun m t p h ↦
    hagree _ _ t p (hN t p) h
  have hex : ∀ r : ℝ, ∃ m : ℕ, r < (m : ℝ) + 1 := fun r ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt r; exact ⟨m, by linarith⟩
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro p
    show Φm (N 0 p) 0 p = p
    exact (hΦm _).zero p
  · intro s t p
    obtain ⟨m, hm⟩ := hex (d p + |s| + |t|)
    have h1 : Φ t p = Φm m t p := hΦeq m t p (by linarith [abs_nonneg s])
    have h2 : Φ (s + t) p = Φm m (s + t) p :=
      hΦeq m _ p (by linarith [abs_add_le s t])
    have h3 : Φ s (Φ t p) = Φm m s (Φ t p) := by
      refine hΦeq m s _ ?_
      rw [h1]
      have := hdmove m t p
      linarith
    rw [h2, h3, h1, (hΦm m).add]
  · intro p t
    obtain ⟨m, hm⟩ := hex (d p + |t| + 1)
    have hev : (fun s ↦ Φ s p) =ᶠ[𝓝 t] (fun s ↦ Φm m s p) := by
      have hopen : Ioo (t - 1) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hopen] with s hs
      refine hΦeq m s p ?_
      have : |s| < |t| + 1 := by
        rw [abs_lt]; constructor <;> cases abs_cases t <;> linarith [hs.1, hs.2]
      linarith
    have hdt : d (Φm m t p) ≤ m + 1 := by
      have := hdmove m t p; linarith
    have h := ((hΦm m).curve p t).congr_of_eventuallyEq hev
    rwa [hYeq m _ hdt, ← hΦeq m t p (by linarith [abs_nonneg t])] at h
  · rintro ⟨t₀, p₀⟩
    obtain ⟨m, hm⟩ := hex (d p₀ + |t₀| + 2)
    set U : Set (ℝ × M) := {q | |q.1| < |t₀| + 1} ∩ {q | edist o q.2 < ENNReal.ofReal (d p₀ + 1)}
      with hU
    have hUo : IsOpen U := by
      refine IsOpen.inter ?_ ?_
      · exact isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      · exact isOpen_lt (continuous_const.edist continuous_snd) continuous_const
    have hU0 : (t₀, p₀) ∈ U := by
      refine ⟨by simp, ?_⟩
      show edist o p₀ < ENNReal.ofReal (d p₀ + 1)
      rw [← ENNReal.ofReal_toReal (hfin o p₀)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by simp [hd])
    have hev : (fun q : ℝ × M ↦ Φ q.1 q.2) =ᶠ[𝓝 (t₀, p₀)] (fun q ↦ Φm m q.1 q.2) := by
      filter_upwards [hUo.mem_nhds hU0] with q hq
      refine hΦeq m q.1 q.2 ?_
      have h1 : |q.1| < |t₀| + 1 := hq.1
      have h2 : d q.2 < d p₀ + 1 := by
        have := hq.2
        exact ENNReal.toReal_lt_of_lt_ofReal this
      linarith
    exact ((hΦm m).smooth (t₀, p₀)).congr_of_eventuallyEq hev

end Bounded

end RicciGeometry
