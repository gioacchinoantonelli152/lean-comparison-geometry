module

public import RicciGeometry.Hodge.DeRham
public import RicciGeometry.Hodge.BochnerForms
public import RicciGeometry.Forms.HodgeLapBasic
public import RicciGeometry.Volume

/-!
# Harmonic forms and de Rham cohomology

Lecture notes, Sections 4 and 5 (harmonic forms `Δ_H ω = 0`, `ℋ^p ↪ H^p_dR`).

* `harmonicForms E M p`: smooth `p`-forms with `Δ_H ω = 0`.
* On a closed connected `M` (connectedness is used only to obtain the Riemannian volume):
  `hodgeLap_succ_eq_zero_iff` and `hodgeLap_zero_eq_zero_iff` (`Δ_H ω = 0 ⇔ dω = 0 ∧ δω = 0`),
  `harmonic_exact_eq_zero` (harmonic ∩ exact = 0), `harmonicToDeRham` (injective).
* `HodgeRepresentativeInput`: the classical Hodge theorem as a *named assumption*;
  under it `harmonicToDeRham` is bijective.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

open IntermediateCurvature (IsRiemannianVolume)

universe u

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {p : ℕ}

theorem codiff_smul (c : ℝ) {a : Form E M (p + 1)} (ha : IsSmoothForm a) :
    codiff (c • a) = c • codiff a := by
  funext x
  have hda := (ha.contDiffAt x (mem_extChartAt_target x)).differentiableAt (by simp)
  show -∑ i, interior (onb x i) (formCov (c • a) x (onb x i)) =
    c • (-∑ i, interior (onb x i) (formCov a x (onb x i)))
  simp only [formCov_smul_form x c hda, interior_smul, Finset.smul_sum, smul_neg]

theorem hodgeLap_zero_form : hodgeLap p (0 : Form E M p) = 0 := by
  cases p with
  | zero =>
    show codiff (formD (0 : Form E M 0)) = 0
    rw [formD_zero_form]; exact codiff_zero_form
  | succ q =>
    show formD (codiff (0 : Form E M (q + 1))) + codiff (formD (0 : Form E M (q + 1))) = 0
    rw [codiff_zero_form, formD_zero_form, formD_zero_form, codiff_zero_form, add_zero]

theorem hodgeLap_add {a b : Form E M p} (ha : IsSmoothForm a) (hb : IsSmoothForm b) :
    hodgeLap p (a + b) = hodgeLap p a + hodgeLap p b := by
  cases p with
  | zero =>
    show codiff (formD (a + b)) = codiff (formD a) + codiff (formD b)
    rw [formD_add ha hb, codiff_add (isSmoothForm_formD ha) (isSmoothForm_formD hb)]
  | succ q =>
    show formD (codiff (a + b)) + codiff (formD (a + b)) =
      (formD (codiff a) + codiff (formD a)) + (formD (codiff b) + codiff (formD b))
    rw [codiff_add ha hb, formD_add (isSmoothForm_codiff ha) (isSmoothForm_codiff hb),
      formD_add ha hb, codiff_add (isSmoothForm_formD ha) (isSmoothForm_formD hb)]
    abel

theorem hodgeLap_smul (c : ℝ) {a : Form E M p} (ha : IsSmoothForm a) :
    hodgeLap p (c • a) = c • hodgeLap p a := by
  cases p with
  | zero =>
    show codiff (formD (c • a)) = c • codiff (formD a)
    rw [formD_smul, codiff_smul c (isSmoothForm_formD ha)]
  | succ q =>
    show formD (codiff (c • a)) + codiff (formD (c • a)) =
      c • (formD (codiff a) + codiff (formD a))
    rw [codiff_smul c ha, formD_smul, formD_smul, codiff_smul c (isSmoothForm_formD ha), smul_add]

variable (E M p)

/-- `ℋ^p(M)`: the harmonic `p`-forms, i.e. the smooth `p`-forms `ω` with `Δ_H ω = 0`
(lecture notes, Sections 4–5), as a submodule of all rough `p`-forms. -/
def harmonicForms : Submodule ℝ (Form E M p) where
  carrier := {om | IsSmoothForm om ∧ hodgeLap p om = 0}
  add_mem' := fun {a b} ha hb ↦
    ⟨ha.1.add hb.1, by rw [hodgeLap_add ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨isSmoothForm_zero, hodgeLap_zero_form⟩
  smul_mem' := fun c a ha ↦ ⟨ha.1.smul c, by rw [hodgeLap_smul c ha.1, ha.2, smul_zero]⟩

variable {E M p}

theorem mem_harmonicForms {om : Form E M p} :
    om ∈ harmonicForms E M p ↔ IsSmoothForm om ∧ hodgeLap p om = 0 := Iff.rfl

end Generic

section Closed

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [CompactSpace M] [ConnectedSpace M]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [ConnectedSpace M] in
theorem hasCompactSupportForm_of_compactSpace {p : ℕ} (om : Form (𝔼 n) M p) :
    HasCompactSupportForm om := ⟨univ, isCompact_univ, fun _ hz ↦ absurd (mem_univ _) hz⟩

omit [ConnectedSpace M] in
/-- A continuous nonnegative function with zero integral against the Riemannian volume on a
compact manifold vanishes. -/
theorem eq_zero_of_integral_eq_zero_aux [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) {g : M → ℝ} (hc : Continuous g) (h0 : ∀ z, 0 ≤ g z)
    (hi : ∫ z, g z ∂μ = 0) : ∀ z, g z = 0 := by
  have := IntermediateCurvature.PDE.isOpenPosMeasure_of_isRiemannianVolume hμ
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have hint : Integrable g μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg h0 hint).1 hi
  exact fun z ↦ congrFun ((Continuous.ae_eq_iff_eq μ hc continuous_zero).1 hae) z

/-- On a closed (connected) manifold, a smooth `(p+1)`-form is harmonic iff it is closed and
coclosed (`Δ_H ω = 0 ⇔ dω = 0 ∧ δω = 0`; lecture notes, S7 (1)). Connectedness is used only to
produce the Riemannian volume. -/
theorem hodgeLap_succ_eq_zero_iff {p : ℕ} (om : Form (𝔼 n) M (p + 1)) (hs : IsSmoothForm om) :
    hodgeLap (p + 1) om = 0 ↔ formD om = 0 ∧ codiff om = 0 := by
  constructor
  · intro hh
    let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
    have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
    have h1 := integral_hodgeLap_inner hμ om hs (hasCompactSupportForm_of_compactSpace om)
    rw [hh] at h1
    have h0 : ∀ x, formInner ((0 : Form (𝔼 n) M (p + 1)) x) (om x) = 0 := fun x ↦
      formInner_zero_left' _
    simp only [h0, integral_zero] at h1
    have hd := isSmoothForm_formD hs
    have hc := isSmoothForm_codiff hs
    have hz := eq_zero_of_integral_eq_zero_aux hμ
      ((continuous_formInner hd hd).add (continuous_formInner hc hc))
      (fun z ↦ add_nonneg (formInner_self_nonneg _) (formInner_self_nonneg _)) h1.symm
    refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
    · exact formInner_self_eq_zero.1 (by
        have := hz x; rw [Pi.add_apply] at this; have a := formInner_self_nonneg (formD om x)
        have b := formInner_self_nonneg (codiff om x); linarith)
    · exact formInner_self_eq_zero.1 (by
        have := hz x; rw [Pi.add_apply] at this; have a := formInner_self_nonneg (formD om x)
        have b := formInner_self_nonneg (codiff om x); linarith)
  · rintro ⟨h1, h2⟩
    show formD (codiff om) + codiff (formD om) = 0
    rw [h1, h2, codiff_zero_form, formD_zero_form, add_zero]

/-- Degree `0`: a smooth function (`0`-form) is harmonic iff it is closed. -/
theorem hodgeLap_zero_eq_zero_iff (om : Form (𝔼 n) M 0) (hs : IsSmoothForm om) :
    hodgeLap 0 om = 0 ↔ formD om = 0 := by
  constructor
  · intro hh
    let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
    have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
    have h1 := integral_hodgeLap_inner_zero hμ om hs (hasCompactSupportForm_of_compactSpace om)
    rw [hh] at h1
    have h0 : ∀ x, formInner ((0 : Form (𝔼 n) M 0) x) (om x) = 0 := fun x ↦
      formInner_zero_left' _
    simp only [h0, integral_zero] at h1
    have hd := isSmoothForm_formD hs
    have hz := eq_zero_of_integral_eq_zero_aux hμ (continuous_formInner hd hd)
      (fun z ↦ formInner_self_nonneg _) h1.symm
    exact funext fun x ↦ formInner_self_eq_zero.1 (hz x)
  · intro h
    show codiff (formD om) = 0
    rw [h]; exact codiff_zero_form

/-- On a closed connected manifold, harmonic ∩ exact = 0. -/
theorem eq_zero_of_harmonic_of_exact {p : ℕ} {h : Form (𝔼 n) M (p + 1)} (hs : IsSmoothForm h)
    (hh : hodgeLap (p + 1) h = 0) {eta : Form (𝔼 n) M p} (heta : IsSmoothForm eta)
    (he : h = formD eta) : h = 0 := by
  have hcd := ((hodgeLap_succ_eq_zero_iff h hs).1 hh).2
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isRiemannianVolume (n := n) (M := M)
  have := IntermediateCurvature.isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  have h1 := integral_formInner_formD hμ h eta hs heta (hasCompactSupportForm_of_compactSpace eta)
  have h0 : ∀ x, formInner (eta x) (codiff h x) = 0 := fun x ↦ by
    rw [hcd]; exact formInner_zero_right_aux _
  simp only [h0, integral_zero] at h1
  have h2 : ∫ x, formInner (h x) (h x) ∂μ = 0 := by
    rw [← h1]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [← he])
  have hz := eq_zero_of_integral_eq_zero_aux hμ (continuous_formInner hs hs)
    (fun z ↦ formInner_self_nonneg _) h2
  exact funext fun x ↦ formInner_self_eq_zero.1 (hz x)

theorem harmonicForms_inf_exactForms (p : ℕ) :
    harmonicForms (𝔼 n) M (p + 1) ⊓ exactForms (𝔼 n) M p = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
  obtain ⟨eta, heta, he⟩ := mem_exactForms.1 hh.2
  exact eq_zero_of_harmonic_of_exact hh.1.1 hh.1.2 heta he.symm

theorem harmonicForms_le_closedForms (p : ℕ) :
    harmonicForms (𝔼 n) M (p + 1) ≤ closedForms (𝔼 n) M (p + 1) := fun h hh ↦
  mem_closedForms.2 ⟨hh.1, ((hodgeLap_succ_eq_zero_iff h hh.1).1 hh.2).1⟩

variable (n M)

/-- The map `ℋ^{p+1} → H^{p+1}_dR` sending a harmonic form to its de Rham class. -/
def harmonicToDeRham (p : ℕ) :
    harmonicForms (𝔼 n) M (p + 1) →ₗ[ℝ] deRhamSucc (𝔼 n) M p :=
  LinearMap.codRestrict (deRhamSucc (𝔼 n) M p)
    ((exactForms (𝔼 n) M p).mkQ ∘ₗ (harmonicForms (𝔼 n) M (p + 1)).subtype) fun h ↦
      ⟨h.1, harmonicForms_le_closedForms p h.2, rfl⟩

variable {n M}

@[simp] theorem harmonicToDeRham_coe (p : ℕ) (h : harmonicForms (𝔼 n) M (p + 1)) :
    ((harmonicToDeRham n M p h : deRhamSucc (𝔼 n) M p) :
      Form (𝔼 n) M (p + 1) ⧸ exactForms (𝔼 n) M p) = (exactForms (𝔼 n) M p).mkQ h.1 := rfl

/-- `ℋ^{p+1} → H^{p+1}_dR` is injective on a closed connected manifold. -/
theorem harmonicToDeRham_injective (p : ℕ) : Function.Injective (harmonicToDeRham n M p) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  have h1 : (exactForms (𝔼 n) M p).mkQ h.1 = 0 := congrArg Subtype.val hh
  have h2 : h.1 ∈ exactForms (𝔼 n) M p := (Submodule.Quotient.mk_eq_zero _).1 h1
  exact Subtype.ext ((Submodule.eq_bot_iff _).1 (harmonicForms_inf_exactForms (n := n) (M := M) p)
    h.1 ⟨h.2, h2⟩)

variable (n M)

omit [CompactSpace M] [ConnectedSpace M] in
/-- **Hodge representative input**: every closed smooth `(p+1)`-form on `M` is a harmonic
form plus an exact form.  This is the classical Hodge theorem, a *named assumption*; it is
not proved here. -/
def HodgeRepresentativeInput : Prop :=
  ∀ (p : ℕ) (om : Form (𝔼 n) M (p + 1)), IsSmoothForm om → formD om = 0 →
    ∃ (h : Form (𝔼 n) M (p + 1)) (eta : Form (𝔼 n) M p), IsSmoothForm h ∧ hodgeLap (p + 1) h = 0 ∧
      IsSmoothForm eta ∧ om = h + formD eta

variable {n M}

/-- Under the Hodge representative input, `ℋ^{p+1} → H^{p+1}_dR` is surjective. -/
theorem harmonicToDeRham_surjective (hH : HodgeRepresentativeInput n M) (p : ℕ) :
    Function.Surjective (harmonicToDeRham n M p) := by
  rintro ⟨c, hc⟩
  obtain ⟨om, hs, hd, rfl⟩ := (mem_deRhamSucc _ _).1 hc
  obtain ⟨h, eta, hhs, hhh, heta, rfl⟩ := hH p om hs hd
  refine ⟨⟨h, hhs, hhh⟩, Subtype.ext ?_⟩
  show (exactForms (𝔼 n) M p).mkQ h = (exactForms (𝔼 n) M p).mkQ (h + formD eta)
  have h0 : (exactForms (𝔼 n) M p).mkQ (formD eta) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (mem_exactForms.2 ⟨eta, heta, rfl⟩)
  rw [map_add, h0, add_zero]

/-- Under the Hodge representative input, `H^{p+1}_dR ≃ ℋ^{p+1}` (linear equivalence). -/
def deRhamEquivHarmonic (hH : HodgeRepresentativeInput n M) (p : ℕ) :
    harmonicForms (𝔼 n) M (p + 1) ≃ₗ[ℝ] deRhamSucc (𝔼 n) M p :=
  LinearEquiv.ofBijective (harmonicToDeRham n M p)
    ⟨harmonicToDeRham_injective p, harmonicToDeRham_surjective hH p⟩

theorem nonempty_linearEquiv_deRham_harmonic (hH : HodgeRepresentativeInput n M) (p : ℕ) :
    Nonempty (deRhamSucc (𝔼 n) M p ≃ₗ[ℝ] harmonicForms (𝔼 n) M (p + 1)) :=
  ⟨(deRhamEquivHarmonic hH p).symm⟩

end Closed

end RicciGeometry
