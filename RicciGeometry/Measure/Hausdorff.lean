module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The normalized Hausdorff measure (lecture notes, Definition 6.1 and Exercise 6.2)

Lecture notes, Definition 6.1, p. 31: for a metric space `(X, d)`, `k > 0` and `A ⊂ X`, with
`ω_k := π^{k/2} / Γ(k/2 + 1)`,

`Hᵏ(A) = sup_{δ>0} Hᵏ_δ(A) = sup_{δ>0} inf { ω_k 2^{-k} Σᵢ diam(Eᵢ)^k : A ⊂ ⋃ᵢ Eᵢ, diam(Eᵢ) < δ }`,

and `δ ↦ Hᵏ_δ(A)` is non-increasing on `(0, ∞)`.

* `unitBallVolume k` is `ω_k`;
* `hausdorffContentNotes k δ A` is `Hᵏ_δ(A)` and `hausdorffOuterNotes k A` is `sup_{δ>0} Hᵏ_δ(A)`,
  both literally as printed (countable covers by arbitrary sets, strict `diam < δ`, `ediam`);
* `hausdorffMeasureNotes k := ω_k 2^{-k} • μH[k]` is the measure, for every real `k`; Mathlib's
  `μH[k]` is the unnormalized Hausdorff measure (`Σ diam^k`, Hausdorff.lean);
* `hausdorffMeasureNotes_apply` (`k > 0`): the measure is the printed formula;
* `antitoneOn_hausdorffContentNotes`: the monotonicity remark of Definition 6.1;
* `hausdorffMeasureNotes_zero` (convention): for `k = 0`, `ω_0 = 1` and the measure is
  `μH[0]` (the counting measure, `hausdorffMeasure_zero_singleton`);
* Exercise 6.2(2): `hausdorffMeasureNotes_image_le_of_lipschitzWith` (and the
  `LipschitzOnWith` version). Exercise 6.2(1) holds by construction (`hausdorffMeasureNotes k` is a `Measure` on the
  Borel σ-algebra).

The ambient space is an `EMetricSpace` (Definition 6.1 is used for `d_g`, which may take the value
`∞` on disconnected manifolds).
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

namespace RicciGeometry

/-- `ω_k := π^{k/2} / Γ(k/2 + 1)` (lecture notes, Definition 6.1, p. 31). -/
noncomputable def unitBallVolume (k : ℝ) : ℝ := Real.pi ^ (k / 2) / Real.Gamma (k / 2 + 1)

theorem unitBallVolume_pos {k : ℝ} (hk : 0 ≤ k) : 0 < unitBallVolume k := by
  unfold unitBallVolume
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))

/-- `ω_0 = 1` (convention). -/
@[simp] theorem unitBallVolume_zero : unitBallVolume 0 = 1 := by
  simp [unitBallVolume]

/-- The normalizing constant `ω_k 2^{-k}` of Definition 6.1. -/
noncomputable def hausdorffNormalization (k : ℝ) : ℝ := unitBallVolume k * (2 : ℝ) ^ (-k)

theorem hausdorffNormalization_pos {k : ℝ} (hk : 0 ≤ k) : 0 < hausdorffNormalization k :=
  mul_pos (unitBallVolume_pos hk) (Real.rpow_pos_of_pos two_pos _)

@[simp] theorem hausdorffNormalization_zero : hausdorffNormalization 0 = 1 := by
  simp [hausdorffNormalization]

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- `Hᵏ_δ(A)` of Definition 6.1 (p. 31), literally: the infimum of `ω_k 2^{-k} Σᵢ diam(Eᵢ)^k` over
countable covers `A ⊂ ⋃ᵢ Eᵢ` with `diam(Eᵢ) < δ`. -/
noncomputable def hausdorffContentNotes (k δ : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨅ (E : ℕ → Set X) (_ : A ⊆ ⋃ i, E i) (_ : ∀ i, ediam (E i) < ENNReal.ofReal δ),
    ENNReal.ofReal (hausdorffNormalization k) * ∑' i, ediam (E i) ^ k

/-- `Hᵏ(A) = sup_{δ>0} Hᵏ_δ(A)` of Definition 6.1 (p. 31), literally. -/
noncomputable def hausdorffOuterNotes (k : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), hausdorffContentNotes k δ A

/-- Definition 6.1 (p. 31): "the function `δ ↦ Hᵏ_δ(A)` is non-increasing on `(0, +∞)`". -/
theorem antitoneOn_hausdorffContentNotes (k : ℝ) (A : Set X) :
    AntitoneOn (fun δ ↦ hausdorffContentNotes k δ A) (Ioi 0) := by
  intro δ _ δ' _ hδ
  simp only [hausdorffContentNotes]
  refine iInf_mono fun E ↦ iInf_mono fun hA ↦ ?_
  refine le_iInf fun hE ↦ iInf_le_of_le (fun i ↦ (hE i).trans_le ?_) le_rfl
  exact ENNReal.ofReal_le_ofReal hδ

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- **The normalized Hausdorff measure** `Hᵏ` (lecture notes, Definition 6.1, p. 31):
`ω_k 2^{-k}` times Mathlib's (unnormalized) Hausdorff measure `μH[k]`. It equals the printed
cover formula for `k > 0` (`hausdorffMeasureNotes_apply`); for `k = 0` it is `μH[0]`. -/
noncomputable def hausdorffMeasureNotes (k : ℝ) : Measure X :=
  ENNReal.ofReal (hausdorffNormalization k) • μH[k]

theorem hausdorffMeasureNotes_apply_eq (k : ℝ) (A : Set X) :
    hausdorffMeasureNotes k A = ENNReal.ofReal (hausdorffNormalization k) * μH[k] A := by
  simp [hausdorffMeasureNotes, smul_eq_mul]

/-- Convention: `H⁰ = μH[0]` (the counting measure). -/
theorem hausdorffMeasureNotes_zero : (hausdorffMeasureNotes 0 : Measure X) = μH[0] := by
  simp [hausdorffMeasureNotes]

omit [MeasurableSpace X] [BorelSpace X] in
/-- For `k > 0`, Mathlib's cover sums `Σ ⨆ (_ : Eᵢ ≠ ∅), diam(Eᵢ)^k` agree with `Σ diam(Eᵢ)^k`. -/
theorem iSup_nonempty_ediam_rpow {k : ℝ} (hk : 0 < k) (E : Set X) :
    (⨆ _ : E.Nonempty, ediam E ^ k) = ediam E ^ k := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp [ENNReal.zero_rpow_of_pos hk]
  · simp [hE]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The supremum over `δ > 0` with strict `diam < δ` (Definition 6.1) equals Mathlib's supremum
over `r > 0` with `diam ≤ r`. -/
theorem iSup_iInf_lt_eq_iSup_iInf_le (k : ℝ) (A : Set X) :
    (⨆ (δ : ℝ) (_ : 0 < δ), ⨅ (E : ℕ → Set X) (_ : A ⊆ ⋃ i, E i)
        (_ : ∀ i, ediam (E i) < ENNReal.ofReal δ), ∑' i, ediam (E i) ^ k) =
      ⨆ (r : ℝ≥0∞) (_ : 0 < r), ⨅ (E : ℕ → Set X) (_ : A ⊆ ⋃ i, E i)
        (_ : ∀ i, ediam (E i) ≤ r), ∑' i, ediam (E i) ^ k := by
  apply le_antisymm
  · refine iSup₂_le fun δ hδ ↦ ?_
    have hr : (0 : ℝ≥0∞) < ENNReal.ofReal δ / 2 :=
      ENNReal.half_pos (ENNReal.ofReal_pos.2 hδ).ne'
    refine le_iSup₂_of_le (ENNReal.ofReal δ / 2) hr ?_
    refine iInf_mono fun E ↦ iInf_mono fun hA ↦ le_iInf fun hE ↦ iInf_le_of_le (fun i ↦ ?_) le_rfl
    exact (hE i).trans_lt (ENNReal.half_lt_self (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top)
  · refine iSup₂_le fun r hr ↦ ?_
    obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ r := by
      by_cases htop : r = ⊤
      · exact ⟨1, one_pos, htop ▸ le_top⟩
      · exact ⟨r.toReal, ENNReal.toReal_pos hr.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    refine le_iSup₂_of_le δ hδ ?_
    refine iInf_mono fun E ↦ iInf_mono fun hA ↦ le_iInf fun hE ↦ iInf_le_of_le (fun i ↦ ?_) le_rfl
    exact (hE i).le.trans hδr

/-- **Definition 6.1 (p. 31), cover formula.** For `k > 0`, `hausdorffMeasureNotes k A` is the
printed `sup_{δ>0} inf { ω_k 2^{-k} Σᵢ diam(Eᵢ)^k : A ⊂ ⋃ᵢ Eᵢ, diam(Eᵢ) < δ }`. -/
theorem hausdorffMeasureNotes_apply {k : ℝ} (hk : 0 < k) (A : Set X) :
    hausdorffMeasureNotes k A = hausdorffOuterNotes k A := by
  have hc0 : ENNReal.ofReal (hausdorffNormalization k) ≠ 0 := (ENNReal.ofReal_pos.2 (hausdorffNormalization_pos hk.le)).ne'
  have hct : ENNReal.ofReal (hausdorffNormalization k) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hausdorffMeasureNotes_apply_eq, hausdorffMeasure_apply]
  simp_rw [iSup_nonempty_ediam_rpow hk]
  rw [← iSup_iInf_lt_eq_iSup_iInf_le]
  simp only [hausdorffOuterNotes, hausdorffContentNotes, ENNReal.mul_iSup,
    ENNReal.mul_iInf_of_ne hc0 hct]

/-- **Exercise 6.2(2)** (p. 31), on a set: if `f` is `L`-Lipschitz on `A`, then
`Hᵏ(f(A)) ≤ Lᵏ Hᵏ(A)` (`k ≥ 0`). -/
theorem hausdorffMeasureNotes_image_le_of_lipschitzOnWith {L : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : LipschitzOnWith L f A) {k : ℝ} (hk : 0 ≤ k) :
    hausdorffMeasureNotes k (f '' A) ≤ (L : ℝ≥0∞) ^ k * hausdorffMeasureNotes k A := by
  rw [hausdorffMeasureNotes_apply_eq, hausdorffMeasureNotes_apply_eq, mul_left_comm]
  gcongr
  exact hf.hausdorffMeasure_image_le hk

/-- **Exercise 6.2(2)** (p. 31): if `f : X → Y` is `L`-Lipschitz, then `Hᵏ(f(A)) ≤ Lᵏ Hᵏ(A)`
(`k ≥ 0`). -/
theorem hausdorffMeasureNotes_image_le_of_lipschitzWith {L : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith L f) {k : ℝ} (hk : 0 ≤ k) (A : Set X) :
    hausdorffMeasureNotes k (f '' A) ≤ (L : ℝ≥0∞) ^ k * hausdorffMeasureNotes k A :=
  hausdorffMeasureNotes_image_le_of_lipschitzOnWith hf.lipschitzOnWith hk

end RicciGeometry
