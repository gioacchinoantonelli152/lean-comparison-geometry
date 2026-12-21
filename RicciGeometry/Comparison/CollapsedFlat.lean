module

public import RicciGeometry.Comparison.CollapsedFlatAux
public import RicciGeometry.Comparison.CollapsedFlatSlab
public import RicciGeometry.Comparison.ExtensionNullAux

/-!
# Flat in the tangent cone

* `exists_flat_of_isApproxExtendable`: let `C ≃ᵢ ℝᵏ × W` be a proper geodesic space, `p₀ = e⁻¹(0, w₀)`
  and `y ∈ C` approximately extendable from `p₀` with `(e y).2 ≠ w₀`. Then every blow-up
  `(C, ρ_j⁻¹ d, y) → (C', o')` along radii `ρ_j → 0` receives an isometric copy of `ℝ^{k+1}`
  through `o'`.

The statement is purely metric (no curvature). Proof: diagonal choice of points `y_j` within
`ρ_j / (m_j + 1)` of `y` that are extendable by `ρ_j (m_j + 1)`; concatenated segments
`p₀ → y_j → v_j`; slabs of radius `≍ min (const, ρ_j m_j)`; the lemma on slabs varying with the scale.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **Flat in the tangent cone (CB-G).** -/
theorem exists_flat_of_isApproxExtendable {C : Type w} [MetricSpace C] [ProperSpace C]
    (hC : IsGeodesicSpace C) {k : ℕ} {W : Type*} [MetricSpace W]
    (e : C ≃ᵢ WithLp 2 ((𝔼 k) × W)) (w₀ : W) {y : C}
    (hy : IsApproxExtendable (e.symm (WithLp.toLp 2 (0, w₀))) y) (hyw : (e y).snd ≠ w₀)
    {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j) (hρ0 : Tendsto ρ atTop (𝓝 0))
    {C' : Type w} [MetricSpace C'] [ProperSpace C'] {o' : C'}
    (hconv : PointedGHConverges (fun j ↦ toRescaled (ρ j) y) o') :
    ∃ ι : (𝔼 (k + 1)) → C', Isometry ι ∧ ι 0 = o' := by
  classical
  set p₀ : C := e.symm (WithLp.toLp 2 (0, w₀)) with hp₀
  have hep : (e p₀).snd = w₀ := by simp [hp₀]
  have hyp : y ≠ p₀ := fun h ↦ hyw (by rw [h, hep])
  set Dy : ℝ := dist w₀ (e y).snd with hDy
  have hDy0 : 0 < Dy := dist_pos.2 (Ne.symm hyw)
  set ay : ℝ := dist p₀ y with hay
  have hay0 : 0 < ay := dist_pos.2 hyp.symm
  -- diagonal choice
  let P : ℕ → ℕ → Prop := fun m j ↦ ∃ y', dist y y' ≤ (1 / ((m : ℝ) + 1)) * ρ j ∧
    HasExtension p₀ y' (ρ j / (1 / ((m : ℝ) + 1)))
  have hP : ∀ m, ∀ᶠ j in atTop, P m j := by
    intro m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨r₀, hr₀, hr⟩ := hy _ _ hm hm
    filter_upwards [hρ0.eventually (gt_mem_nhds hr₀)] with j hj
    exact hr (ρ j) (hρ j) hj
  obtain ⟨m, hm, hPm⟩ := exists_tendsto_atTop_eventually hP
  have hy' : ∀ j, ∃ y', P (m j) j → (dist y y' ≤ (1 / ((m j : ℝ) + 1)) * ρ j ∧
      HasExtension p₀ y' (ρ j / (1 / ((m j : ℝ) + 1)))) := by
    intro j
    by_cases h : P (m j) j
    · obtain ⟨y', hy'⟩ := h; exact ⟨y', fun _ ↦ hy'⟩
    · exact ⟨y, fun h' ↦ absurd h' h⟩
  choose y' hy'P using hy'
  have hm1 : Tendsto (fun j ↦ (m j : ℝ) + 1) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hm).atTop_add tendsto_const_nhds)
  -- the radii
  set η : ℕ → ℝ := fun j ↦ ρ j / (1 / ((m j : ℝ) + 1)) with hη
  have hηeq : ∀ j, η j = ρ j * ((m j : ℝ) + 1) := fun j ↦ by simp [hη, div_eq_mul_inv]
  have hηpos : ∀ j, 0 < η j := fun j ↦ by have := hρ j; rw [hηeq]; positivity
  set R : ℕ → ℝ := fun j ↦ min (Dy / 2) (Dy * η j / (4 * ay)) with hR
  have hsmall : ∀ᶠ j in atTop, ρ j ≤ min (ay / 2) (Dy / 2) :=
    hρ0.eventually (ge_mem_nhds (lt_min (by linarith) (by linarith)))
  have hgood : ∀ᶠ j in atTop, P (m j) j ∧ ρ j ≤ min (ay / 2) (Dy / 2) :=
    hPm.and hsmall
  have hslab : ∀ j, ∃ F : WithLp 2 ((𝔼 k) × ℝ) → C,
      (P (m j) j ∧ ρ j ≤ min (ay / 2) (Dy / 2)) →
        F 0 = y' j ∧ ∀ p q, dist p 0 ≤ R j → dist q 0 ≤ R j → dist (F p) (F q) = dist p q := by
    intro j
    by_cases hg : P (m j) j ∧ ρ j ≤ min (ay / 2) (Dy / 2)
    · obtain ⟨hPj, hρj⟩ := hg
      obtain ⟨hd, hext⟩ := hy'P j hPj
      have hρj1 : ρ j ≤ ay / 2 := hρj.trans (min_le_left _ _)
      have hρj2 : ρ j ≤ Dy / 2 := hρj.trans (min_le_right _ _)
      have hd' : dist y (y' j) ≤ ρ j := by
        refine hd.trans ?_
        have : 1 / ((m j : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; have := (m j).cast_nonneg (α := ℝ); linarith
        nlinarith [hρ j]
      rw [hasExtension_iff_dist (hηpos j).le] at hext
      obtain ⟨v, hv1, hv2⟩ := hext
      have hηj := hηpos j
      have t1 := dist_triangle p₀ y (y' j)
      have t2 := dist_triangle p₀ (y' j) y
      rw [dist_comm (y' j) y] at t2
      have hsd : dist (e y).snd (e (y' j)).snd ≤ ρ j :=
        (WithLp.dist_snd_le (p := 2) (e y) (e (y' j))).trans (by rwa [e.dist_eq])
      have t3 := dist_triangle w₀ (e y).snd (e (y' j)).snd
      have t4 := dist_triangle w₀ (e (y' j)).snd (e y).snd
      rw [dist_comm (e (y' j)).snd (e y).snd] at t4
      have hsnd' : dist (e p₀).snd (e (y' j)).snd = dist w₀ (e (y' j)).snd := by rw [hep]
      have hDpos : 0 < dist (e p₀).snd (e (y' j)).snd := by rw [hsnd']; linarith
      have hRle : R j ≤ Dy * η j / (4 * ay) := min_le_right _ _
      have hRnn : 0 ≤ R j := le_min (by linarith) (by positivity)
      have haj : dist p₀ (y' j) ≤ 2 * ay := by linarith
      have hR1 : R j ≤ dist (e p₀).snd (e (y' j)).snd := by
        rw [hsnd']; exact (min_le_left _ _).trans (by linarith)
      have hR2 : R j * dist p₀ (y' j) ≤ dist (e p₀).snd (e (y' j)).snd * η j := by
        rw [hsnd']
        calc R j * dist p₀ (y' j) ≤ (Dy * η j / (4 * ay)) * (2 * ay) :=
              mul_le_mul hRle haj dist_nonneg (by positivity)
          _ = Dy * η j / 2 := by field_simp; ring
          _ ≤ dist w₀ (e (y' j)).snd * η j := by nlinarith [hηpos j]
      obtain ⟨F, hF0, hF⟩ := exists_slab hC e (p := p₀) (y := y' j) (v := v) (η := η j)
        (hηpos j) (by linarith) hDpos hv1 hv2 hR1 hR2
      exact ⟨F, fun _ ↦ ⟨hF0, hF⟩⟩
    · exact ⟨fun _ ↦ y, fun h ↦ absurd h hg⟩
  choose F hF using hslab
  refine exists_isometry_of_slabs (y := y) (s := ρ) hρ hconv F R
    (hgood.mono fun j hj ↦ (hF j hj).2) ?_ ?_
  · -- radii tend to infinity
    have hinv : Tendsto (fun j ↦ (ρ j)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hρ0, Eventually.of_forall hρ⟩)
    have h1 : Tendsto (fun j ↦ Dy / 2 / ρ j) atTop atTop :=
      (hinv.const_mul_atTop (by positivity : (0 : ℝ) < Dy / 2)).congr fun j ↦
        (div_eq_mul_inv _ _).symm
    have h2 : Tendsto (fun j ↦ Dy / (4 * ay) * ((m j : ℝ) + 1)) atTop atTop :=
      hm1.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop.2 fun B ↦ ((tendsto_atTop.1 h1 B).and (tendsto_atTop.1 h2 B)).mono
      fun j hj ↦ le_min hj.1 hj.2)
    refine Eventually.of_forall fun j ↦ ?_
    simp only [hR]
    rw [← min_div_div_right (hρ j).le]
    refine min_le_min le_rfl (le_of_eq ?_)
    have := (hρ j).ne'
    rw [hηeq]; field_simp
  · -- centres converge
    have hε : Tendsto (fun j ↦ 1 / ((m j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm1
    refine squeeze_zero' (Eventually.of_forall fun j ↦ by have := hρ j; positivity) ?_ hε
    filter_upwards [hgood] with j hj
    rw [(hF j hj).1]
    have hd := (hy'P j hj.1).1
    rw [dist_comm] at hd
    calc (ρ j)⁻¹ * dist (y' j) y ≤ (ρ j)⁻¹ * (1 / ((m j : ℝ) + 1) * ρ j) :=
          mul_le_mul_of_nonneg_left hd (inv_nonneg.2 (hρ j).le)
      _ = 1 / ((m j : ℝ) + 1) := by have := (hρ j).ne'; field_simp

end RicciGeometry
