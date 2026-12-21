module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Concavity from upper supports (lecture notes, Lemma 13.2 and Remark 13.3, pp. 70-71)

* `exists_touching_parabola` -- the touching parabola of the printed proof: if a continuous `u` lies
  strictly below a chord at an interior point, then for small `delta > 0` there is a parabola with
  leading coefficient `delta` below `u` on `[a, b]` and touching `u` at an interior point `s0`
  (the function `phi` of (*)).
* `concaveOn_of_forall_upper_support` -- **Lemma 13.2**.
* `concaveOn_of_locally_concaveOn` -- **Remark 13.3**.
-/

@[expose] public section

open Set Filter Topology

namespace RicciGeometry

/-- The touching parabola `phi` of the proof of Lemma 13.2 (p. 70): `u` continuous on `[a, b]`,
strictly below the chord at `t in (a, b)`.  For `delta` with
`delta (t - a)(b - t) < chord t - u t` there are `s0 in (a, b)` and a quadratic
`C + B s + delta s^2` lying below `u` on `[a, b]` and equal to `u` at `s0`. -/
theorem exists_touching_parabola {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (hchord : u t < u a + (u b - u a) / (b - a) * (t - a)) {δ : ℝ}
    (hδt : δ * ((t - a) * (b - t)) < u a + (u b - u a) / (b - a) * (t - a) - u t) :
    ∃ s₀ ∈ Ioo a b, ∃ B C : ℝ, (∀ s ∈ Icc a b, C + B * s + δ * s ^ 2 ≤ u s) ∧
      C + B * s₀ + δ * s₀ ^ 2 = u s₀ := by
  set c := (u b - u a) / (b - a) with hc
  set ψ : ℝ → ℝ := fun s ↦ u s - (u a + c * (s - a)) - δ * ((s - a) * (s - b)) with hψ
  have hψc : ContinuousOn ψ (Icc a b) := by
    have : Continuous fun s : ℝ ↦ (u a + c * (s - a)) + δ * ((s - a) * (s - b)) := by fun_prop
    exact hu.sub this.continuousOn |>.congr (fun s _ ↦ by simp only [hψ, Pi.sub_apply]; ring)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hψc
  have hψa : ψ a = 0 := by simp [hψ]
  have hψb : ψ b = 0 := by
    simp only [hψ, hc]
    have : b - a ≠ 0 := (sub_pos.2 hab).ne'
    field_simp
    ring
  have hψt : ψ t < 0 := by
    simp only [hψ]; nlinarith
  have hle : ψ s₀ ≤ ψ t := hmin (Ioo_subset_Icc_self ht)
  have hm : ψ s₀ < 0 := lt_of_le_of_lt hle hψt
  have hs₀' : s₀ ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hs₀.1 ?_, lt_of_le_of_ne hs₀.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  refine ⟨s₀, hs₀', c - δ * (a + b), u a - c * a + δ * (a * b) + ψ s₀, ?_, ?_⟩
  · intro s hs
    have : ψ s₀ ≤ ψ s := hmin hs
    simp only [hψ] at this ⊢
    nlinarith
  · simp only [hψ]
    ring

/-- Second-derivative inequality at a touching point: if the quadratic `C + B s + δ s²` lies below a
`C²` function `h` near `x₀` and touches it at `x₀`, then `2 δ ≤ h''(x₀)`. -/
theorem two_mul_le_deriv_deriv_of_touching {h : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ}
    (hx : x₀ ∈ U) (hh : ContDiffOn ℝ 2 h U) (B C δ : ℝ)
    (hloc : ∀ᶠ s in 𝓝 x₀, C + B * s + δ * s ^ 2 ≤ h s)
    (heq : C + B * x₀ + δ * x₀ ^ 2 = h x₀) : 2 * δ ≤ deriv (deriv h) x₀ := by
  have hdh : ∀ y ∈ U, HasDerivAt h (deriv h y) y := fun y hy =>
    (((hh.differentiableOn (by norm_num)) y hy).differentiableAt (hU.mem_nhds hy)).hasDerivAt
  have hdd : HasDerivAt (deriv h) (deriv (deriv h) x₀) x₀ := by
    have h1 : ContDiffOn ℝ 1 (deriv h) U := ContDiffOn.deriv_of_isOpen hh hU (by norm_num)
    exact (((h1.differentiableOn (by norm_num)) x₀ hx).differentiableAt
      (hU.mem_nhds hx)).hasDerivAt
  have hφ : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ C + B * s + δ * s ^ 2) (B + 2 * δ * y) y := by
    intro y
    have := ((hasDerivAt_id y).const_mul B).const_add C |>.add
      ((hasDerivAt_pow 2 y).const_mul δ)
    convert this using 1
    · funext s
      simp only [Pi.add_apply, id]
    · simp; ring
  set g : ℝ → ℝ := fun s ↦ h s - (C + B * s + δ * s ^ 2) with hg
  have hgd : deriv g =ᶠ[𝓝 x₀] fun y ↦ deriv h y - (B + 2 * δ * y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hdh y hy).sub (hφ y)).deriv
  have hgdd : deriv (deriv g) x₀ = deriv (deriv h) x₀ - 2 * δ := by
    rw [hgd.deriv_eq]
    have h2 : HasDerivAt (fun y ↦ deriv h y - (B + 2 * δ * y))
        (deriv (deriv h) x₀ - 2 * δ) x₀ := by
      refine (hdd.sub (((hasDerivAt_id x₀).const_mul (2 * δ)).const_add B)).congr_deriv ?_
      simp
    exact h2.deriv
  have hmin : IsLocalMin g x₀ := by
    filter_upwards [hloc] with s hs
    have : g x₀ = 0 := by simp only [hg]; linarith
    simp only [hg] at this ⊢
    linarith
  have hd0 : deriv g x₀ = 0 := hmin.deriv_eq_zero
  have hgc : ContinuousAt g x₀ :=
    (((hdh x₀ hx).sub (hφ x₀)).differentiableAt).continuousAt
  by_contra hlt
  have hneg : deriv (deriv g) x₀ < 0 := by rw [hgdd]; linarith
  have hmax : IsLocalMax g x₀ := isLocalMax_of_deriv_deriv_neg hneg hd0 hgc
  have hconst : g =ᶠ[𝓝 x₀] fun _ ↦ g x₀ := by
    filter_upwards [hmin, hmax] with y h1 h2
    exact le_antisymm h2 h1
  have hconst2 : deriv g =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hconst.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq]
    simp
  have := hconst2.deriv_eq
  simp at this
  linarith

/-- Extraction of a chord failure and of the touching parabolas of the proof of Lemma 13.2. -/
theorem exists_touching_of_not_concaveOn {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ}
    (hu : ContinuousOn u I) (hnc : ¬ ConcaveOn ℝ I u) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ I ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ s₀ ∈ Ioo a b, ∃ B C : ℝ, (∀ s ∈ Icc a b, C + B * s + δ * s ^ 2 ≤ u s) ∧
        C + B * s₀ + δ * s₀ ^ 2 = u s₀ := by
  have hconv : Convex ℝ I := hI.convex
  have hex : ∃ x y z : ℝ, x ∈ I ∧ z ∈ I ∧ x < y ∧ y < z ∧
      (u y - u x) / (y - x) < (u z - u y) / (z - y) := by
    by_contra hcon
    push Not at hcon
    exact hnc (concaveOn_of_slope_anti_adjacent hconv fun hx hz hxy hyz =>
      hcon _ _ _ hx hz hxy hyz)
  obtain ⟨x, y, z, hx, hz, hxy, hyz, hsl⟩ := hex
  have hp : 0 < y - x := sub_pos.2 hxy
  have hq : 0 < z - y := sub_pos.2 hyz
  have hxz : x < z := hxy.trans hyz
  have hIcc : Icc x z ⊆ I := hI.out hx hz
  rw [div_lt_div_iff₀ hp hq] at hsl
  have hchord : u y < u x + (u z - u x) / (z - x) * (y - x) := by
    have hzx : 0 < z - x := sub_pos.2 hxz
    rw [div_mul_eq_mul_div, ← sub_pos]
    have : u x + (u z - u x) * (y - x) / (z - x) - u y =
        ((u z - u y) * (y - x) - (u y - u x) * (z - y)) / (z - x) := by
      field_simp
      ring
    rw [this]
    apply div_pos _ hzx
    nlinarith
  set D := u x + (u z - u x) / (z - x) * (y - x) - u y with hD
  have hDpos : 0 < D := by simp only [hD]; linarith
  have hP : 0 < (y - x) * (z - y) := mul_pos hp hq
  refine ⟨x, z, hxz, hIcc, D / ((y - x) * (z - y)), div_pos hDpos hP, fun δ hδ hδ1 => ?_⟩
  refine exists_touching_parabola hxz (hu.mono hIcc) ⟨hxy, hyz⟩ hchord ?_
  have := (lt_div_iff₀ hP).1 hδ1
  linarith

/-- **Lemma 13.2** (lecture notes p. 70): a continuous function on an interval that has,
at each interior point and for every `η > 0`, a `C²` upper support `h` (`u ≤ h` near `t₀`,
`u t₀ = h t₀`) with `h''(t₀) ≤ η`, is concave. -/
theorem concaveOn_of_forall_upper_support {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ}
    (hu : ContinuousOn u I)
    (hsupp : ∀ t₀ ∈ interior I, ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ Ioo (t₀ - ε) (t₀ + ε) ⊆ I ∧
      ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Ioo (t₀ - ε) (t₀ + ε)) ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), u t ≤ h t) ∧ u t₀ = h t₀ ∧ deriv (deriv h) t₀ ≤ η) :
    ConcaveOn ℝ I u := by
  by_contra hnc
  obtain ⟨a, b, hab, hIcc, δ₀, hδ₀, H⟩ := exists_touching_of_not_concaveOn hI hu hnc
  obtain ⟨s₀, hs₀, B, C, hbel, htouch⟩ := H (δ₀ / 2) (half_pos hδ₀) (half_lt_self hδ₀)
  have hint : s₀ ∈ interior I :=
    interior_maximal ((Ioo_subset_Icc_self).trans hIcc) isOpen_Ioo hs₀
  obtain ⟨ε, hε, -, h, hcd, hle, heq, hd2⟩ := hsupp s₀ hint (δ₀ / 2) (half_pos hδ₀)
  have key := two_mul_le_deriv_deriv_of_touching (U := Ioo (s₀ - ε) (s₀ + ε)) (x₀ := s₀) isOpen_Ioo
    ⟨by linarith, by linarith⟩ hcd B C (δ₀ / 2) ?_ (by rw [htouch]; exact heq)
  · linarith
  · filter_upwards [isOpen_Ioo.mem_nhds hs₀, isOpen_Ioo.mem_nhds
      (show s₀ ∈ Ioo (s₀ - ε) (s₀ + ε) from ⟨by linarith, by linarith⟩)] with s h1 h2
    exact (hbel s (Ioo_subset_Icc_self h1)).trans (hle s h2)

/-- **Remark 13.3** (lecture notes p. 71): local concavity at interior points implies
concavity. -/
theorem concaveOn_of_locally_concaveOn {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ}
    (hu : ContinuousOn u I)
    (hloc : ∀ t₀ ∈ interior I, ∃ ε : ℝ, 0 < ε ∧ Ioo (t₀ - ε) (t₀ + ε) ⊆ I ∧
      ConcaveOn ℝ (Ioo (t₀ - ε) (t₀ + ε)) u) :
    ConcaveOn ℝ I u := by
  by_contra hnc
  obtain ⟨a, b, hab, hIcc, δ₀, hδ₀, H⟩ := exists_touching_of_not_concaveOn hI hu hnc
  obtain ⟨s₀, hs₀, B, C, hbel, htouch⟩ := H (δ₀ / 2) (half_pos hδ₀) (half_lt_self hδ₀)
  have hint : s₀ ∈ interior I :=
    interior_maximal ((Ioo_subset_Icc_self).trans hIcc) isOpen_Ioo hs₀
  obtain ⟨ε, hε, -, hconc⟩ := hloc s₀ hint
  set r := min ε (min (s₀ - a) (b - s₀)) / 2 with hr
  have hmpos : 0 < min ε (min (s₀ - a) (b - s₀)) :=
    lt_min hε (lt_min (sub_pos.2 hs₀.1) (sub_pos.2 hs₀.2))
  have hrpos : 0 < r := by simp only [hr]; linarith
  have hr1 : r < ε := by
    have := min_le_left ε (min (s₀ - a) (b - s₀)); simp only [hr]; linarith
  have hr2 : r < s₀ - a := by
    have := (min_le_right ε (min (s₀ - a) (b - s₀))).trans (min_le_left _ _)
    simp only [hr]; linarith
  have hr3 : r < b - s₀ := by
    have := (min_le_right ε (min (s₀ - a) (b - s₀))).trans (min_le_right _ _)
    simp only [hr]; linarith
  have hm1 : s₀ - r ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  have hm2 : s₀ + r ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  have hc := hconc.2 hm1 hm2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have e1 : (1 / 2 : ℝ) • (s₀ - r) + (1 / 2 : ℝ) • (s₀ + r) = s₀ := by simp only [smul_eq_mul]; ring
  rw [e1] at hc
  simp only [smul_eq_mul] at hc
  have b1 := hbel (s₀ - r) ⟨by linarith, by linarith⟩
  have b2 := hbel (s₀ + r) ⟨by linarith, by linarith⟩
  have hδr : 0 < (δ₀ / 2) * r ^ 2 := by positivity
  nlinarith

end RicciGeometry
