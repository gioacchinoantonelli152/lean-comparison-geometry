module

public import RicciGeometry.Topology.SardEqual
public import RicciGeometry.Topology.SardFlat
public import RicciGeometry.Topology.SardStraighten
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Sard's theorem in codimension one

**`volume_image_critical_eq_zero_succ`**: for `S ⊆ ℝⁿ⁺¹` open and `f : ℝⁿ⁺¹ → ℝⁿ` of class `C^∞`
on `S`, the image of the critical set `{x ∈ S | Df(x) is not surjective}` is Lebesgue-null.

Proof (induction on `n`; `n = 0` is vacuous since every map to `ℝ⁰` is surjective). The critical
set splits into three strata:

* `Df(x) ≠ 0` (positive rank, not surjective): straighten a nonzero scalar component `ℓ ∘ f` by the
  inverse function theorem, so that in a chart `f` reads `(s, w) ↦ (s, g(s, w))`; critical points
  of `f` are critical points of the slices `g(s, ·) : ℝⁿ → ℝⁿ⁻¹`, whose critical images are null by
  induction; Fubini on the compact image of `crit ∩ closedBall` concludes
  (`measure_image_posRank_eq_zero`);
* `Df(x) = 0`, `D²f(x) ≠ 0`: a scalar component `φ = ℓ(Df(·)v)` vanishes on `{Df = 0}` and has
  `Dφ(x) ≠ 0`; on its zero level (straightened, an `n`-dimensional chart) `f` has zero derivative,
  so equal-dimensional Sard applies (`measure_image_bend_eq_zero`);
* `Df(x) = 0`, `D²f(x) = 0`: `f` is locally `3`-Hölder there, the image has Hausdorff dimension
  `≤ (n+1)/3 < n` (`measure_image_flat_eq_zero`, file `SardFlat`).

Only `C³` regularity is used quantitatively, but the induction is run in the `C^∞` class.
-/

@[expose] public section

namespace RicciGeometry

open Set MeasureTheory Filter Metric Module
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace F] [BorelSpace F] in
/-- The set of points of an open set where a `C¹` map has surjective derivative is open. -/
theorem isOpen_setOf_surjective_fderiv {f : E → F} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 1 f S) : IsOpen {x ∈ S | Function.Surjective (fderiv ℝ f x)} :=
  (hf.continuousOn_fderiv_of_isOpen hS le_rfl).isOpen_inter_preimage hS isOpen_setOf_surjective

/-- Linear-algebra core of the slicing step: if `f̃ : ℝ × E' → ℝ × F'` preserves the first
coordinate near `p` and the slice `w ↦ (f̃ (p.1, w)).2` has surjective derivative at `p.2`, then the
derivative of `f̃` at `p` is surjective. -/
theorem surjective_of_slice {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : ℝ × E' → ℝ × F'} {p : ℝ × E'}
    {D : ℝ × E' →L[ℝ] ℝ × F'} (hD : HasFDerivAt f D p) (hev : ∀ᶠ q in 𝓝 p, (f q).1 = q.1)
    (hs : Function.Surjective (fderiv ℝ (fun w => (f (p.1, w)).2) p.2)) :
    Function.Surjective D := by
  have hfst : (ContinuousLinearMap.fst ℝ ℝ F').comp D = ContinuousLinearMap.fst ℝ ℝ E' :=
    hD.fst.unique (hasFDerivAt_fst.congr_of_eventuallyEq hev)
  have hι : HasFDerivAt (fun w : E' => (p.1, w)) (ContinuousLinearMap.inr ℝ ℝ E') p.2 :=
    (ContinuousLinearMap.inr ℝ ℝ E').hasFDerivAt.const_add (p.1, 0) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp)
  have hD' : HasFDerivAt f D (p.1, p.2) := hD
  have hslice : HasFDerivAt (fun w => (f (p.1, w)).2)
      ((ContinuousLinearMap.snd ℝ ℝ F').comp (D.comp (ContinuousLinearMap.inr ℝ ℝ E'))) p.2 :=
    (hD'.comp p.2 hι).snd
  rw [hslice.fderiv] at hs
  have h1 : ∀ q, (D q).1 = q.1 := fun q => by
    simpa using congrArg (fun L => L q) hfst
  rintro ⟨a, b⟩
  obtain ⟨om, hom⟩ := hs (b - (D (a, 0)).2)
  refine ⟨(a, 0) + (0, om), Prod.ext ?_ ?_⟩
  · rw [h1]; simp
  · rw [map_add]
    simp only [Prod.snd_add]
    have : (D (0, om)).2 = b - (D (a, 0)).2 := by simpa using hom
    rw [this]; simp

/-- Sard, rank-zero non-flat stratum `{Df = 0, D²f ≠ 0}`. -/
theorem measure_image_bend_eq_zero (μ : Measure F) [μ.IsAddHaarMeasure] {n : ℕ}
    (hE : finrank ℝ E = n + 1) (hF : finrank ℝ F = n) (hn : 1 ≤ n) {f : E → F} {S : Set E}
    (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) :
    μ (f '' {x ∈ S | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}) = 0 := by
  set A := {x ∈ S | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}
  apply measure_image_eq_zero_of_locally μ f A
  rintro x ⟨hxS, -, hx2⟩
  obtain ⟨w, hw⟩ := ContinuousLinearMap.exists_ne_zero hx2
  obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hw
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv
  let ev : (E →L[ℝ] F) →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.apply ℝ F v)
  let φ : E → ℝ := fun z => ev (fderiv ℝ f z)
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) S :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hS).1 hf).2
  have hφ : ContDiffOn ℝ ∞ φ S := ev.contDiff.comp_contDiffOn h1
  have hφx : fderiv ℝ φ x ≠ 0 := by
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
      ((h1.contDiffAt (hS.mem_nhds hxS)).differentiableAt (by simp)).hasFDerivAt
    have hφd : HasFDerivAt φ (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x := ev.hasFDerivAt.comp x hd
    rw [hφd.fderiv]
    intro h0
    apply hℓ
    simpa [ev] using congrArg (fun L => L w) h0
  obtain ⟨V, W, H, G, hVo, hxV, hVS, hWo, hG, hHV, -⟩ :=
    exists_straightening (E' := EuclideanSpace ℝ (Fin n)) (by simp [hE]) hS hφ hxS hφx
  refine ⟨V, hVo.mem_nhds hxV, ?_⟩
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.inr ℝ ℝ _
  let h : EuclideanSpace ℝ (Fin n) → F := fun w => f (G (ι w))
  have hι : ∀ z ∈ A ∩ V, ι (H z).2 = H z := by
    intro z hz
    have hφz : φ z = 0 := by simp [φ, hz.1.2.1]
    refine Prod.ext ?_ rfl
    simp [ι, (hHV z hz.2).1, hφz]
  refine measure_mono_null (t := h '' ((fun z => (H z).2) '' (A ∩ V))) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(H z).2, ⟨z, hz, rfl⟩, ?_⟩
    simp only [h, hι z hz, (hHV z hz.2).2.2]
  refine addHaar_image_eq_zero_of_not_surjective μ (by simp [hF]) (f' := fun _ => 0) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hW : ι (H z).2 ∈ W := (hι z hz).symm ▸ (hHV z hz.2).2.1
    have hGd : DifferentiableAt ℝ G (ι (H z).2) :=
      (hG.contDiffAt (hWo.mem_nhds hW)).differentiableAt (by simp)
    have hfd : HasFDerivAt f (0 : E →L[ℝ] F) (G (ι (H z).2)) := by
      rw [hι z hz, (hHV z hz.2).2.2]
      have := ((hf.contDiffAt (hS.mem_nhds (hVS hz.2))).differentiableAt (by simp)).hasFDerivAt
      rwa [hz.1.2.1] at this
    have := hfd.comp ((H z).2) (hGd.hasFDerivAt.comp ((H z).2) ι.hasFDerivAt)
    simp only [ContinuousLinearMap.zero_comp] at this
    exact this.hasFDerivWithinAt
  · intro _ _ hs
    have : Nontrivial F := (Module.finrank_pos_iff (R := ℝ)).1 (by omega)
    obtain ⟨y, hy⟩ := exists_ne (0 : F)
    obtain ⟨_, hz⟩ := hs y
    exact hy (by simpa using hz.symm)

end RicciGeometry
