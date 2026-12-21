module

public import RicciGeometry.HodgeAnalysis.PrimitiveWeak

/-!
# Sobolev primitives along a direction: `H^k_loc` and the consumer form

* `memWLoc_primLine`: `h ∈ H^k_loc(ℝⁿ)` with bounded support ⇒ `primLine e h ∈ H^k_loc(ℝⁿ)`.
  (The primitive gains no regularity in every direction: `∂_v (primLine e h) = primLine e (∂_v h)`
  for `v ≠ e`, so `h ∈ L²` only gives `primLine e h ∈ L²`; the gain is in the direction `e`.)
* `memWLoc_mul_testFunction_two`: localization by a test function, exponent `2`.
* `primLine_inner_gradient`, `memWLoc_inner_primLine_smul`: `F = primLine e h • e` satisfies
  `div F = h` weakly, and its components are in `H^k_loc(Ω)` when `h ∈ H^k` (bounded support).
* `exists_div_field_of_cutoff`: the consumer form for `χ f` with `f ∈ H^k_loc(Ω)`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature.PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Almost-everywhere modifications and domains -/

theorem hasWeakLineDerivOn_congr_ae {Ω : Set V} {u u' g g' : V → ℝ} {v : V}
    (h : HasWeakLineDerivOn Ω u v g) (hu : u =ᵐ[volume] u') (hg : g =ᵐ[volume] g') :
    HasWeakLineDerivOn Ω u' v g' := by
  refine ⟨h.1.congr (ae_restrict_of_ae hu), h.2.1.congr (ae_restrict_of_ae hg), fun φ hφ ↦ ?_⟩
  have e1 : ∫ x, u' x * fderiv ℝ φ x v = ∫ x, u x * fderiv ℝ φ x v :=
    integral_congr_ae (by filter_upwards [hu] with x hx; rw [hx])
  have e2 : ∫ x, g' x * φ x = ∫ x, g x * φ x :=
    integral_congr_ae (by filter_upwards [hg] with x hx; rw [hx])
  rw [e1, e2]
  exact h.2.2 φ hφ

theorem memWLoc_congr_ae {Ω : Set V} {p : ℝ≥0∞} :
    ∀ {k : ℕ} {u u' : V → ℝ}, MemWLoc Ω p k u → u =ᵐ[volume] u' → MemWLoc Ω p k u'
  | 0, _, _, h, hu => fun K hKΩ hK ↦ (h K hKΩ hK).ae_eq (ae_restrict_of_ae hu)
  | _ + 1, _, _, h, hu => ⟨fun K hKΩ hK ↦ (h.1 K hKΩ hK).ae_eq (ae_restrict_of_ae hu), fun v ↦
      let ⟨g, hg, hgk⟩ := h.2 v
      ⟨g, hasWeakLineDerivOn_congr_ae hg hu (Filter.EventuallyEq.refl _ _), hgk⟩⟩

theorem memWLoc_mono_set {Ω Ω' : Set V} {p : ℝ≥0∞} (hΩ : Ω' ⊆ Ω) :
    ∀ {k : ℕ} {u : V → ℝ}, MemWLoc Ω p k u → MemWLoc Ω' p k u
  | 0, _, h => fun K hKΩ hK ↦ h K (hKΩ.trans hΩ) hK
  | _ + 1, _, h => ⟨fun K hKΩ hK ↦ h.1 K (hKΩ.trans hΩ) hK, fun v ↦
      let ⟨g, hg, hgk⟩ := h.2 v
      ⟨g, hg.mono hΩ, memWLoc_mono_set hΩ hgk⟩⟩

theorem memLp_of_memLpLoc_support {g : V → ℝ} {R : ℝ} (hg : MemLpLoc univ 2 g)
    (hR : ∀ x, R < ‖x‖ → g x = 0) : MemLp g 2 volume := by
  have h1 := hg (closedBall (0 : V) R) (subset_univ _) (isCompact_closedBall _ _)
  have hind : g = (closedBall (0 : V) R).indicator g := by
    funext x
    by_cases hx : x ∈ closedBall (0 : V) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hR x (by simpa using hx)]
  rw [hind]
  exact (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2 h1

/-! ### `H^k_loc` of the primitive -/

/-- **(d)** The primitive of a compactly supported `H^k_loc` function is in `H^k_loc`
(globally). -/
theorem memWLoc_primLine {e : V} (he : ‖e‖ = 1) :
    ∀ {k : ℕ} {h : V → ℝ} {R : ℝ}, MemWLoc univ 2 k h → (∀ x, R < ‖x‖ → h x = 0) →
      MemWLoc univ 2 k (primLine e h)
  | 0, _, _, hk, hR => memLpLoc_primLine he (memLp_of_memLpLoc_support hk hR) hR
  | k + 1, h, R, hk, hR => by
      have hh : MemLp h 2 volume := memLp_of_memLpLoc_support hk.1 hR
      refine ⟨memLpLoc_primLine he hh hR, fun v ↦ ?_⟩
      obtain ⟨g, hg, hgk⟩ := hk.2 v
      have hz : ∀ᵐ x, x ∈ (closedBall (0 : V) R)ᶜ → g x = 0 :=
        hg.ae_eq_zero_of_ae_eq_zero isClosed_closedBall.isOpen_compl (subset_univ _)
          (Eventually.of_forall fun x hx ↦ hR x (by simpa using hx))
      set g' : V → ℝ := (closedBall (0 : V) R).indicator g with hg'
      have hgg : g =ᵐ[volume] g' := by
        filter_upwards [hz] with x hx
        by_cases hxb : x ∈ closedBall (0 : V) R
        · rw [hg', indicator_of_mem hxb]
        · rw [hg', indicator_of_notMem hxb]; exact hx hxb
      have hg'R : ∀ x, R < ‖x‖ → g' x = 0 := fun x hx ↦ by
        rw [hg', indicator_of_notMem (by simpa using hx)]
      have hgk' : MemWLoc univ 2 k g' := memWLoc_congr_ae hgk hgg
      have hd : HasWeakLineDerivOn univ h v g' :=
        hasWeakLineDerivOn_congr_ae hg (Filter.EventuallyEq.refl _ _) hgg
      exact ⟨primLine e g',
        hasWeakLineDerivOn_primLine_of_deriv he hh (memLp_of_memLpLoc_support hgk'.memLpLoc hg'R)
          hR hg'R hd univ, memWLoc_primLine he hgk' hg'R⟩

/-! ### Localization with exponent `2` -/

theorem memLpLoc_mul_testFunction {Ω : Set V} {u χ : V → ℝ} (hu : MemLpLoc Ω 2 u)
    (hχ : IsTestFunctionOn Ω χ) : MemLp (fun x ↦ χ x * u x) 2 volume := by
  have h1 := (hu.mul_continuousOn hχ.continuous.continuousOn) (tsupport χ) hχ.tsupport_subset
    hχ.hasCompactSupport
  have hind : (fun x ↦ χ x * u x) = (tsupport χ).indicator (fun x ↦ χ x * u x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [hind]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport χ).measurableSet.nullMeasurableSet).2 h1

/-- Localization: `u ∈ H^k_loc(Ω)` and a test function `χ` on `Ω` give `χ u ∈ H^k_loc(ℝⁿ)`. -/
theorem memWLoc_mul_testFunction_two {Ω : Set V} :
    ∀ {k : ℕ} {u χ : V → ℝ}, MemWLoc Ω 2 k u → IsTestFunctionOn Ω χ →
      MemWLoc univ 2 k (fun x ↦ χ x * u x)
  | 0, _, _, h, hχ => fun _ _ _ ↦ (memLpLoc_mul_testFunction h hχ).restrict _
  | k + 1, u, χ, h, hχ => by
      refine ⟨fun _ _ _ ↦ (memLpLoc_mul_testFunction h.1 hχ).restrict _, fun v ↦ ?_⟩
      obtain ⟨g, hg, hgk⟩ := h.2 v
      exact ⟨_, hg.mul_testFunction hχ,
        (memWLoc_mul_testFunction_two h.of_succ (hχ.fderiv_apply v)).add
          (memWLoc_mul_testFunction_two hgk hχ)⟩

/-! ### The consumer form: a vector field `F` with `div F = h` -/

/-- `F = primLine e h • e` has weak divergence `h`: `∫ ⟪F, ∇φ⟫ = - ∫ h φ`. -/
theorem primLine_inner_gradient {e : V} (he : ‖e‖ = 1) {h : V → ℝ} {R : ℝ}
    (hh : MemLp h 2 volume) (hR : ∀ x, R < ‖x‖ → h x = 0) {Ω : Set V} {φ : V → ℝ}
    (hφ : IsTestFunctionOn Ω φ) :
    ∫ x, ⟪primLine e h x • e, gradient φ x⟫ = -∫ x, h x * φ x := by
  rw [← (hasWeakLineDerivOn_primLine he hh hR Ω).integral_eq hφ]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have : ⟪e, gradient φ x⟫ = fderiv ℝ φ x e := by
    rw [real_inner_comm]; exact inner_gradient_apply φ x e
  beta_reduce
  rw [real_inner_smul_left, this]

theorem memLpLoc_primLine_smul {e : V} (he : ‖e‖ = 1) {h : V → ℝ} {R : ℝ}
    (hh : MemLp h 2 volume) (hR : ∀ x, R < ‖x‖ → h x = 0) (Ω : Set V) :
    MemLpLoc Ω 2 (fun x ↦ primLine e h x • e) := fun K _ hK ↦ by
  have hP : MemLp (primLine e h) 2 (volume.restrict K) :=
    memLpLoc_primLine he hh hR K (subset_univ _) hK
  refine hP.of_le (hP.aestronglyMeasurable.smul aestronglyMeasurable_const) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, he, mul_one]

/-- The components of `primLine e h • e` are in `H^k_loc(Ω)` when `h ∈ H^k_loc(ℝⁿ)` has bounded
support. -/
theorem memWLoc_inner_primLine_smul {e : V} (he : ‖e‖ = 1) {k : ℕ} {h : V → ℝ} {R : ℝ}
    (hk : MemWLoc univ 2 k h) (hR : ∀ x, R < ‖x‖ → h x = 0) (Ω : Set V) (e' : V) :
    MemWLoc Ω 2 k (fun x ↦ ⟪primLine e h x • e, e'⟫) := by
  have : (fun x ↦ ⟪primLine e h x • e, e'⟫) = fun x ↦ ⟪e, e'⟫ * primLine e h x := by
    funext x; rw [real_inner_smul_left, mul_comm]
  rw [this]
  exact memWLoc_mono_set (subset_univ Ω)
    ((memWLoc_primLine he hk hR).const_mul isOpen_univ ⟪e, e'⟫)

/-- **Consumer form.** For `f ∈ H^k_loc(Ω)` and a test function `χ` on `Ω`, the field
`F = primLine e (χ f) • e` is in `L²_loc(Ω)`, satisfies `div F = χ f` weakly, and has components
in `H^k_loc(Ω)`. -/
theorem exists_div_field_of_cutoff {Ω : Set V} {k : ℕ} {f χ : V → ℝ} {e : V} (he : ‖e‖ = 1)
    (hf : MemWLoc Ω 2 k f) (hχ : IsTestFunctionOn Ω χ) :
    MemLpLoc Ω 2 (fun x ↦ primLine e (fun y ↦ χ y * f y) x • e) ∧
    (∀ φ : V → ℝ, IsTestFunctionOn Ω φ →
      ∫ x, ⟪primLine e (fun y ↦ χ y * f y) x • e, gradient φ x⟫ = -∫ x, χ x * f x * φ x) ∧
    ∀ e' : V, MemWLoc Ω 2 k (fun x ↦ ⟪primLine e (fun y ↦ χ y * f y) x • e, e'⟫) := by
  have hk := memWLoc_mul_testFunction_two hf hχ
  obtain ⟨R1, -, hR1⟩ := exists_radius_tsupport hχ.hasCompactSupport
  have hR : ∀ x, R1 < ‖x‖ → χ x * f x = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport (hR1 x hx), zero_mul]
  have hh : MemLp (fun y ↦ χ y * f y) 2 volume := memLp_of_memLpLoc_support hk.memLpLoc hR
  exact ⟨memLpLoc_primLine_smul he hh hR Ω, fun φ hφ ↦ primLine_inner_gradient he hh hR hφ,
    memWLoc_inner_primLine_smul he hk hR Ω⟩

end RicciGeometry
