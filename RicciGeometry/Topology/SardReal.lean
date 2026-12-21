module

public import RicciGeometry.Topology.SardRealFlat
public import RicciGeometry.Topology.SardStraighten

/-!
# Morse–Sard for real-valued functions

For `f : ℝⁿ → ℝ` of class `C^∞` on an open set `S`, the set of critical values
`f '' {x ∈ S | Df x = 0}` is Lebesgue-null (`volume_image_critical_real_euclid`).
Induction on `n` along Milnor's strata `C_k = realFlatSet f S k`: the critical set is contained in
`C_{n+1}` (null image, `volume_image_realFlatSet_eq_zero`) and the countable union of the
differences `C_{p} \ C_{p+1}`, `p ≥ 1`; near a point of such a difference some `p`-fold
directional derivative `w` of `f` vanishes with nonzero differential, so the critical points of
`f` in the zero set of `w` are, in a straightening chart, critical points of `f` restricted to a
hypersurface `ℝⁿ⁻¹` (`exists_nhds_null_image_critical_zero`), and the induction hypothesis applies.
-/

@[expose] public section

noncomputable section

namespace RicciGeometry

open Set Filter MeasureTheory Module
open scoped Topology ContDiff

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Hypersurface step: if the critical values of every smooth function on an open subset of `ℝⁿ` are
null, `f, w` are smooth on `S ⊆ ℝⁿ⁺¹` open and `Dw(x) ≠ 0`, then near `x` the image under `f` of the
critical points of `f` lying in `{w = 0}` is null. -/
theorem exists_nhds_null_image_critical_zero {d : ℕ}
    (ih : ∀ (S : Set (𝔼 d)) (g : (𝔼 d) → ℝ), IsOpen S → ContDiffOn ℝ ∞ g S →
      volume (g '' {x ∈ S | fderiv ℝ g x = 0}) = 0)
    {f w : (𝔼 (d + 1)) → ℝ} {S : Set (𝔼 (d + 1))} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) (hw : ContDiffOn ℝ ∞ w S) {x : 𝔼 (d + 1)} (hx : x ∈ S)
    (hwx : fderiv ℝ w x ≠ 0) :
    ∃ V ∈ 𝓝 x, volume (f '' {y ∈ S ∩ V | fderiv ℝ f y = 0 ∧ w y = 0}) = 0 := by
  have hdim : finrank ℝ (𝔼 (d + 1)) = finrank ℝ (𝔼 d) + 1 := by
    simp
  obtain ⟨V, W, H, G, hV, hxV, hVS, hW, hG, hHV, hGW⟩ := exists_straightening hdim hS hw hx hwx
  refine ⟨V, hV.mem_nhds hxV, ?_⟩
  set ι : (𝔼 d) → ℝ × 𝔼 d := fun s => (0, s) with hι
  have hιc : Continuous ι := continuous_const.prodMk continuous_id
  set W0 : Set (𝔼 d) := ι ⁻¹' W
  have hW0 : IsOpen W0 := hW.preimage hιc
  set g : (𝔼 d) → ℝ := fun s => f (G (ι s))
  have hιd : ContDiff ℝ ∞ ι := contDiff_const.prodMk contDiff_id
  have hGι : ContDiffOn ℝ ∞ (G ∘ ι) W0 := hG.comp hιd.contDiffOn (fun s hs => hs)
  have hg : ContDiffOn ℝ ∞ g W0 := hf.comp hGι (fun s hs => hVS (hGW _ hs).1)
  refine measure_mono_null ?_ (ih W0 g hW0 hg)
  rintro _ ⟨y, ⟨⟨hyS, hyV⟩, hcrit, hwy⟩, rfl⟩
  obtain ⟨h1, hyW, hGy⟩ := hHV y hyV
  set s := (H y).2 with hs
  have hHy : H y = ι s := Prod.ext (by simp [ι, h1, hwy]) rfl
  have hsW : s ∈ W0 := by
    show ι s ∈ W
    rw [← hHy]; exact hyW
  have hGs : G (ι s) = y := by rw [← hHy]; exact hGy
  refine ⟨s, ⟨hsW, ?_⟩, by simp [g, hGs]⟩
  have hfd : DifferentiableAt ℝ f (G (ι s)) := by
    rw [hGs]; exact (hf.contDiffAt (hS.mem_nhds hyS)).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ (G ∘ ι) s :=
    (hGι.contDiffAt (hW0.mem_nhds hsW)).differentiableAt (by simp)
  have hc : fderiv ℝ g s = (fderiv ℝ f (G (ι s))).comp (fderiv ℝ (G ∘ ι) s) :=
    fderiv_comp s hfd hGd
  rw [hc, hGs, hcrit]
  simp

/-- `x ∈ C_1(f)` iff `x ∈ S` and `Df x = 0`. -/
theorem mem_realFlatSet_one_iff {n : ℕ} {f : (𝔼 n) → ℝ} {S : Set (𝔼 n)} {x : 𝔼 n} :
    x ∈ realFlatSet f S 1 ↔ x ∈ S ∧ fderiv ℝ f x = 0 := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have := h 1 le_rfl le_rfl
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_one (𝕜 := ℝ), this, norm_zero]
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i hi1 hi2 => ?_⟩
    obtain rfl : i = 1 := le_antisymm hi2 hi1
    ext m
    simp [h]

/-- A point of `C_{p}(f) \ C_{p+1}(f)` (`p ≥ 1`) has a `p`-fold directional derivative of `f`
vanishing at it with nonzero differential. -/
theorem exists_directional_of_mem_diff {n : ℕ} {f : (𝔼 n) → ℝ} {S : Set (𝔼 n)} {p : ℕ}
    {x : 𝔼 n} (hx : x ∈ realFlatSet f S p) (hx' : x ∉ realFlatSet f S (p + 1))
    (hf : ContDiffOn ℝ ∞ f S) (hS : IsOpen S) :
    ∃ m : Fin p → 𝔼 n, ContDiffOn ℝ ∞ (fun y => iteratedFDeriv ℝ p f y m) S ∧
      fderiv ℝ (fun y => iteratedFDeriv ℝ p f y m) x ≠ 0 := by
  have hne : iteratedFDeriv ℝ (p + 1) f x ≠ 0 := by
    intro h0
    apply hx'
    refine ⟨hx.1, fun i hi1 hi2 => ?_⟩
    rcases Nat.lt_or_ge i (p + 1) with h | h
    · exact hx.2 i hi1 (by omega)
    · obtain rfl : i = p + 1 := le_antisymm hi2 h
      exact h0
  obtain ⟨m', hm'⟩ : ∃ m' : Fin (p + 1) → 𝔼 n, iteratedFDeriv ℝ (p + 1) f x m' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (ContinuousMultilinearMap.ext hcon)
  refine ⟨Fin.tail m', ?_, ?_⟩
  · intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ p f) y :=
      (hf.contDiffAt (hS.mem_nhds hy)).iteratedFDeriv_right (by simp)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => 𝔼 n) ℝ (Fin.tail m')).contDiff.comp_contDiffAt
      y h1
  · intro h0
    apply hm'
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ p f) x :=
      (hf.contDiffAt (hS.mem_nhds hx.1)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top p)))
    have h2 := fderiv_continuousMultilinear_apply_const hd (Fin.tail m')
    rw [h0] at h2
    have h3 := congrArg (fun L => L (m' 0)) h2
    simp only [zero_apply] at h3
    rw [iteratedFDeriv_succ_apply_left]
    exact h3.symm

/-- **Morse–Sard for real-valued functions on `ℝⁿ`.** If `f` is `C^∞` on an open set `S ⊆ ℝⁿ`, the
set of critical values `f '' {x ∈ S | Df x = 0}` is Lebesgue-null. -/
theorem volume_image_critical_real_euclid : ∀ (d : ℕ) {S : Set (𝔼 d)} {f : (𝔼 d) → ℝ},
    IsOpen S → ContDiffOn ℝ ∞ f S → volume (f '' {x ∈ S | fderiv ℝ f x = 0}) = 0 := by
  intro d
  induction d with
  | zero =>
    intro S f hS hf
    refine measure_mono_null ?_ (volume_image_realFlatSet_eq_zero hS hf (k := 0) (by simp))
    exact image_mono fun x hx => ⟨hx.1, fun i hi1 hi2 => absurd hi2 (by omega)⟩
  | succ d ih =>
    intro S f hS hf
    set C := realFlatSet f S
    set T : ℕ → Set (𝔼 (d + 1)) := fun j => C (j + 1) \ C (j + 2) with hT
    have hsub : {x ∈ S | fderiv ℝ f x = 0} ⊆ C (d + 1) ∪ ⋃ j, T j := by
      intro x hx
      by_contra hcon
      have hc1 : x ∉ C (d + 1) := fun h => hcon (Or.inl h)
      have hc2 : ∀ j, x ∈ C (j + 1) → x ∈ C (j + 2) := fun j h => by
        by_contra h'
        exact hcon (Or.inr (mem_iUnion.2 ⟨j, h, h'⟩))
      have hall : ∀ j, x ∈ C (j + 1) := by
        intro j
        induction j with
        | zero => exact mem_realFlatSet_one_iff.2 hx
        | succ j ihj => exact hc2 j ihj
      exact hc1 (hall d)
    have hnull1 : volume (f '' C (d + 1)) = 0 :=
      volume_image_realFlatSet_eq_zero hS hf (by simp)
    have hnull2 : ∀ j, volume (f '' T j) = 0 := by
      intro j
      refine measure_image_eq_zero_of_locally volume f (T j) fun x hxT => ?_
      obtain ⟨m, hmd, hmx⟩ := exists_directional_of_mem_diff hxT.1 hxT.2 hf hS
      obtain ⟨V, hV, hVn⟩ := exists_nhds_null_image_critical_zero (fun _ _ hS' hg' => ih hS' hg') hS hf hmd
        hxT.1.1 hmx
      refine ⟨V, hV, measure_mono_null (image_mono ?_) hVn⟩
      rintro y ⟨hyT, hyV⟩
      refine ⟨⟨hyT.1.1, hyV⟩, ((mem_realFlatSet_one_iff (S := S) (f := f)).1 ?_).2, ?_⟩
      · exact ⟨hyT.1.1, fun i hi1 hi2 => hyT.1.2 i hi1 (by omega)⟩
      · rw [hyT.1.2 (j + 1) (by omega) le_rfl]
        simp
    refine measure_mono_null (t := f '' C (d + 1) ∪ ⋃ j, f '' T j)
      ((image_mono hsub).trans ?_) (measure_union_null hnull1 (measure_iUnion_null hnull2))
    rw [image_union, image_iUnion]

end RicciGeometry
