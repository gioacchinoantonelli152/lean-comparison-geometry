module

public import RicciGeometry.GromovHausdorff.Convergence
public import RicciGeometry.GromovHausdorff.FlatLimitAux
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Limits of almost isometric embeddings of Euclidean balls

`exists_isIsometryOn_of_pointedGHCloseConverges`: let `ι j : 𝔼 m → A j` be `η j`-isometric on
`closedBall 0 (R j)`, with `ι j 0` at distance `→ 0` from the base `a j`, `η j → 0`,
`R j → R∞ ∈ [0, ∞]` and `(A j, a j) → (C, c)` in the weak diagonal sense
(`PointedGHCloseConverges`, implied by Definition 9.6). Then there is `g : 𝔼 m → C` with `g 0 = c`
that is an isometric embedding of `{x | ‖x‖ ≤ R∞}` (all of `𝔼 m` when `R∞ = ∞`).

Proof: compose `ι j` with the radial retraction onto `closedBall 0 (min (R j) (T j - 1))` and the
approximation `f j : A j → C`, and apply `exists_isIsometryOn_of_tendsto_dist` (Arzelà–Ascoli, `C`
proper).
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology ENNReal NNReal

universe u v

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Retract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial retraction onto the closed ball `closedBall 0 ρ`. -/
def retract (ρ : ℝ) (x : E) : E := if ‖x‖ ≤ ρ then x else (ρ / ‖x‖) • x

theorem retract_of_le {ρ : ℝ} {x : E} (h : ‖x‖ ≤ ρ) : retract ρ x = x := if_pos h

theorem norm_retract_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) : ‖retract ρ x‖ ≤ ρ := by
  unfold retract
  split_ifs with h
  · exact h
  · have hx : 0 < ‖x‖ := lt_of_le_of_lt hρ (not_le.1 h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ hx.le), div_mul_cancel₀ _ hx.ne']

theorem norm_sub_retract_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    ‖x - retract ρ x‖ ≤ ((‖x‖₊ : ℝ≥0∞) - ENNReal.ofReal ρ).toReal := by
  unfold retract
  split_ifs with h
  · simp
  · have hx : 0 < ‖x‖ := lt_of_le_of_lt hρ (not_le.1 h)
    have hle : ENNReal.ofReal ρ ≤ (‖x‖₊ : ℝ≥0∞) := by
      exact ENNReal.ofReal_le_of_le_toReal (by
        rw [ENNReal.coe_toReal, coe_nnnorm]; exact (not_le.1 h).le)
    rw [ENNReal.toReal_sub_of_le hle ENNReal.coe_ne_top, ENNReal.toReal_ofReal hρ]
    have : x - (ρ / ‖x‖) • x = (1 - ρ / ‖x‖) • x := by rw [sub_smul, one_smul]
    have h2 : (1 - ρ / ‖x‖) * ‖x‖ = ‖x‖ - ρ := by field_simp
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg, h2, ENNReal.coe_toReal, coe_nnnorm]
    rw [sub_nonneg, div_le_one hx]; exact (not_le.1 h).le

end Retract

/-- **E1 (limits of almost isometric embeddings).** Let `ι j : 𝔼 m → A j` be `η j`-isometric on
`closedBall 0 (R j)`, with `d(ι j 0, a j) → 0`, `η j → 0`, `R j → R∞ ∈ [0, ∞]` (as extended
reals) and `(A j, a j) → (C, c)` (weak pointed GH convergence, `C` proper). Then there is
`g : 𝔼 m → C` with `g 0 = c` that is an isometric embedding of `{x | ‖x‖ ≤ R∞}`; for `R∞ = ∞`
this is all of `𝔼 m`. -/
theorem exists_isIsometryOn_of_pointedGHCloseConverges {A : ℕ → Type u}
    [∀ i, PseudoMetricSpace (A i)] {a : ∀ i, A i} {C : Type v} [MetricSpace C] [ProperSpace C]
    {c : C} (hconv : PointedGHCloseConverges a c) {m : ℕ} {R η : ℕ → ℝ} {R' : ℝ≥0∞}
    (ι : ∀ j, (𝔼 m) → A j) (hR0 : ∀ᶠ j in atTop, 0 ≤ R j)
    (hι : ∀ᶠ j in atTop, DistortionLE (ι j) (closedBall 0 (R j)) (η j))
    (hη : Tendsto η atTop (𝓝 0))
    (hR : Tendsto (fun j ↦ ENNReal.ofReal (R j)) atTop (𝓝 R'))
    (h0 : Tendsto (fun j ↦ dist (ι j 0) (a j)) atTop (𝓝 0)) :
    ∃ g : (𝔼 m) → C, g 0 = c ∧ IsIsometryOn g {x | (‖x‖₊ : ℝ≥0∞) ≤ R'} := by
  obtain ⟨T, ε, f, hT, hε, hev⟩ := hconv
  set ρ : ℕ → ℝ := fun j ↦ min (R j) (T j - 1) with hρ
  have hρR : Tendsto (fun j ↦ ENNReal.ofReal (ρ j)) atTop (𝓝 R') := by
    have h1 : Tendsto (fun j ↦ ENNReal.ofReal (T j - 1)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_right _ (-1) hT)
    have := hR.min h1
    simpa [hρ, ENNReal.ofReal_min] using this
  set δ : ℕ → ℝ := fun j ↦ dist (ι j 0) (a j) with hδ
  have hsmall : ∀ᶠ j in atTop, |η j| < 1 / 2 ∧ δ j < 1 / 2 ∧ 1 ≤ T j := by
    have a1 : ∀ᶠ j in atTop, |η j| < 1 / 2 := by
      have := (tendsto_zero_iff_abs_tendsto_zero _).1 hη
      exact this.eventually (gt_mem_nhds (by norm_num))
    have a2 : ∀ᶠ j in atTop, δ j < 1 / 2 := h0.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [a1, a2, hT.eventually_ge_atTop 1] with j h1 h2 h3 using ⟨h1, h2, h3⟩
  have hgood : ∀ᶠ j in atTop, 0 ≤ R j ∧ DistortionLE (ι j) (closedBall 0 (R j)) (η j) ∧
      (|η j| < 1 / 2 ∧ δ j < 1 / 2 ∧ 1 ≤ T j) ∧ dist (f j (a j)) c ≤ ε j ∧
      DistortionLE (f j) (closedBall (a j) (T j)) (ε j) := by
    filter_upwards [hR0, hι, hsmall, hev] with j h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4.1, h4.2.1⟩
  let g : ℕ → (𝔼 m) → C := fun j x ↦ f j (ι j (retract (ρ j) x))
  set e : ℕ → (𝔼 m) → ℝ := fun j x ↦ ((‖x‖₊ : ℝ≥0∞) - ENNReal.ofReal (ρ j)).toReal with he
  have key : ∀ᶠ j in atTop, ∀ x y : 𝔼 m,
      |dist (g j x) (g j y) - ‖x - y‖| ≤ ε j + η j + e j x + e j y := by
    filter_upwards [hgood] with j hj
    obtain ⟨hR0j, hdist, ⟨hη1, hδ1, hT1⟩, hfa, hf⟩ := hj
    have hρ0 : 0 ≤ ρ j := le_min hR0j (by linarith)
    have hρle : ρ j ≤ R j := min_le_left _ _
    have hρT : ρ j ≤ T j - 1 := min_le_right _ _
    have hmem : ∀ x : 𝔼 m, retract (ρ j) x ∈ closedBall (0 : 𝔼 m) (R j) := fun x ↦ by
      rw [mem_closedBall, dist_zero_right]; exact (norm_retract_le hρ0 x).trans hρle
    have h00 : (0 : 𝔼 m) ∈ closedBall (0 : 𝔼 m) (R j) := by simpa using hR0j
    have hball : ∀ x : 𝔼 m, ι j (retract (ρ j) x) ∈ closedBall (a j) (T j) := fun x ↦ by
      have h1 := hdist _ (hmem x) 0 h00
      rw [dist_zero_right] at h1
      have h2 := norm_retract_le hρ0 x
      have h3 := abs_le.1 h1
      have h4 := le_abs_self (η j)
      rw [mem_closedBall]
      have := dist_triangle (ι j (retract (ρ j) x)) (ι j 0) (a j)
      have h5 : dist (ι j 0) (a j) = δ j := rfl
      linarith [h3.2]
    intro x y
    have d1 := hf _ (hball x) _ (hball y)
    have d2 := hdist _ (hmem x) _ (hmem y)
    have d3 := abs_norm_sub_norm_le (x - y) (retract (ρ j) x - retract (ρ j) y)
    have d4 : ‖(x - y) - (retract (ρ j) x - retract (ρ j) y)‖ ≤
        ‖x - retract (ρ j) x‖ + ‖y - retract (ρ j) y‖ := by
      have : (x - y) - (retract (ρ j) x - retract (ρ j) y) =
          (x - retract (ρ j) x) - (y - retract (ρ j) y) := by abel
      rw [this]; exact norm_sub_le _ _
    have d5 := norm_sub_retract_le hρ0 x
    have d6 := norm_sub_retract_le hρ0 y
    rw [dist_eq_norm] at d2
    have d1' := abs_le.1 d1
    have d2' := abs_le.1 d2
    have d3' := abs_le.1 d3
    show |dist (f j _) (f j _) - ‖x - y‖| ≤ _
    rw [abs_le]
    constructor <;> linarith
  have hS : ∀ x : 𝔼 m, (‖x‖₊ : ℝ≥0∞) ≤ R' → Tendsto (fun j ↦ e j x) atTop (𝓝 0) := by
    intro x hx
    have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (‖x‖₊ : ℝ≥0∞))) hρR
      (Or.inl ENNReal.coe_ne_top)
    rw [tsub_eq_zero_of_le hx] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    exact h2
  have hg : ∀ x ∈ {x : 𝔼 m | (‖x‖₊ : ℝ≥0∞) ≤ R'}, ∀ y ∈ {x : 𝔼 m | (‖x‖₊ : ℝ≥0∞) ≤ R'},
      Tendsto (fun j ↦ dist (g j x) (g j y)) atTop (𝓝 (dist x y)) := by
    intro x hx y hy
    have herr : Tendsto (fun j ↦ ε j + η j + e j x + e j y) atTop (𝓝 0) := by
      have := (((hε.add hη).add (hS x hx)).add (hS y hy))
      simpa using this
    have hsq : Tendsto (fun j ↦ dist (g j x) (g j y) - ‖x - y‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr
      filter_upwards [key] with j hj
      rw [Real.norm_eq_abs]; exact hj x y
    rw [dist_eq_norm]
    simpa using (tendsto_sub_nhds_zero_iff.1 hsq)
  have hb : Tendsto (fun j ↦ g j 0) atTop (𝓝 c) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have herr : Tendsto (fun j ↦ δ j + ε j + ε j) atTop (𝓝 0) := by
      have := (h0.add hε).add hε
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun j ↦ dist_nonneg) ?_ herr
    filter_upwards [hgood] with j hj
    obtain ⟨hR0j, hdist, ⟨hη1, hδ1, hT1⟩, hfa, hf⟩ := hj
    have hρ0 : 0 ≤ ρ j := le_min hR0j (by linarith)
    have hr : retract (ρ j) (0 : 𝔼 m) = 0 := retract_of_le (by simpa using hρ0)
    have h1 := hf (ι j 0) (by rw [mem_closedBall]; linarith) (a j)
      (mem_closedBall_self (by linarith))
    have h2 := abs_le.1 h1
    have := dist_triangle (f j (ι j 0)) (f j (a j)) c
    show dist (f j (ι j (retract (ρ j) 0))) c ≤ _
    rw [hr]
    linarith
  obtain ⟨h, h0', hh⟩ := exists_isIsometryOn_of_tendsto_dist (S := {x : 𝔼 m | (‖x‖₊ : ℝ≥0∞) ≤ R'})
    (o := 0) (by simp) hb hg
  exact ⟨h, h0', hh⟩

/-- **E1, finite radius.** The conclusion of E1 for `R j → r` (real). -/
theorem exists_isIsometryOn_closedBall_of_pointedGHCloseConverges {A : ℕ → Type u}
    [∀ i, PseudoMetricSpace (A i)] {a : ∀ i, A i} {C : Type v} [MetricSpace C] [ProperSpace C]
    {c : C} (hconv : PointedGHCloseConverges a c) {m : ℕ} {R η : ℕ → ℝ} {r : ℝ}
    (ι : ∀ j, (𝔼 m) → A j) (hr : 0 ≤ r) (hR0 : ∀ᶠ j in atTop, 0 ≤ R j)
    (hι : ∀ᶠ j in atTop, DistortionLE (ι j) (closedBall 0 (R j)) (η j))
    (hη : Tendsto η atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 r))
    (h0 : Tendsto (fun j ↦ dist (ι j 0) (a j)) atTop (𝓝 0)) :
    ∃ g : (𝔼 m) → C, g 0 = c ∧ IsIsometryOn g (closedBall 0 r) := by
  obtain ⟨g, hg0, hg⟩ := exists_isIsometryOn_of_pointedGHCloseConverges hconv (R' := ENNReal.ofReal r)
    ι hR0 hι hη ((ENNReal.continuous_ofReal.tendsto r).comp hR) h0
  refine ⟨g, hg0, hg.mono fun x hx ↦ ?_⟩
  simp only [mem_closedBall, dist_zero_right] at hx
  show (‖x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r
  exact (ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top hr).2 (by simpa using hx)

/-- **E1, infinite radius.** The conclusion of E1 for `R j → ∞`: an isometric embedding of
`𝔼 m`. -/
theorem exists_isometry_of_pointedGHCloseConverges {A : ℕ → Type u}
    [∀ i, PseudoMetricSpace (A i)] {a : ∀ i, A i} {C : Type v} [MetricSpace C] [ProperSpace C]
    {c : C} (hconv : PointedGHCloseConverges a c) {m : ℕ} {R η : ℕ → ℝ}
    (ι : ∀ j, (𝔼 m) → A j) (hR0 : ∀ᶠ j in atTop, 0 ≤ R j)
    (hι : ∀ᶠ j in atTop, DistortionLE (ι j) (closedBall 0 (R j)) (η j))
    (hη : Tendsto η atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (h0 : Tendsto (fun j ↦ dist (ι j 0) (a j)) atTop (𝓝 0)) :
    ∃ g : (𝔼 m) → C, g 0 = c ∧ Isometry g := by
  obtain ⟨g, hg0, hg⟩ := exists_isIsometryOn_of_pointedGHCloseConverges hconv (R' := ∞)
    ι hR0 hι hη (ENNReal.tendsto_ofReal_atTop.comp hR) h0
  exact ⟨g, hg0, isometry_iff_isIsometryOn_univ.2 (hg.mono fun x _ ↦ show (‖x‖₊ : ℝ≥0∞) ≤ ∞ from le_top)⟩

end RicciGeometry
