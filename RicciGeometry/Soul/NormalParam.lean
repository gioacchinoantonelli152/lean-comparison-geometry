module

public import RicciGeometry.Soul.NormalProjGeom
public import IntermediateCurvature.Geometry.ExpMap

/-!
# Local parametrization of the normal bundle `νS`

Fix `x₀ = φ w₀` and a local parametrization `φ` of `S` (`IsLocalParam`). Write `ψ = coordParam x₀ φ`
and `P⊥ = normalProj x₀ φ`. The tangent bundle chart at `⟨x₀, 0⟩` reads
`v ↦ (extChartAt x₀ v.proj, tangentCoordChange v.proj x₀ v.proj v.2)`, and on the chart domain it
is inverted by `(y, ξ) ↦ ⟨(extChartAt x₀).symm y, chartFrame x₀ _ ξ⟩`.

* `normalBundleParam x₀ φ w a = ⟨φ w, chartFrame x₀ (φ w) (P⊥(w) a)⟩`;
* `normalBundleParam_mem` -- it lies in `νS`;
* `extChartAt_tangent_normalBundleParam` -- in the `TM` chart at `⟨x₀, 0⟩` it is `(ψ w, P⊥(w) a)`;
* `contMDiffAt_normalBundleParam`, `contMDiffAt_normalBundleParamL` -- smoothness on `𝔼 k × 𝔼 n`, resp.
  `𝔼 k × L` with `L = normalSpaceCoord x₀ φ w₀` (the fibre of `νS` at `x₀` in chart coordinates);
* `hasFDerivAt_normalBundleParamChart` -- the derivative of the coordinate map `(ψ w, P⊥(w) a)` at the
  zero section `(w₀, 0)` is `(η, b) ↦ (J η, P⊥(w₀) b)`, and `(η, b) ↦ (J η, b)` on `𝔼 k × L`;
* `exists_normalBundleParam_eq` -- local surjectivity onto `νS` near `0_{x₀}`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

variable {k : ℕ} {x₀ : M} {φ : (𝔼 k) → M} {w : 𝔼 k}

/-- The parametrization of `νS` near `0_{x₀}`: `(w, a) ↦ ⟨φ w, chartFrame x₀ (φ w) (P⊥(w) a)⟩`. -/
def normalBundleParam (x₀ : M) (φ : (𝔼 k) → M) (w : 𝔼 k) (a : 𝔼 n) : TangentBundle 𝓘(ℝ, 𝔼 n) M :=
  ⟨φ w, (chartFrame (E := 𝔼 n) x₀ (φ w) (normalProj (n := n) x₀ φ w a) :
    TangentSpace 𝓘(ℝ, 𝔼 n) (φ w))⟩

@[simp] theorem normalBundleParam_proj (a : 𝔼 n) : (normalBundleParam (n := n) x₀ φ w a).proj = φ w := rfl

/-- The Jacobian of a local parametrization is injective (in the chart at `x₀`). -/
theorem coordJac_injective_of_localParam {S : Set M} {U : Set M} {W : Set (𝔼 k)}
    (hl : IsLocalParam (n := n) k S U W φ) (hw : w ∈ W) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source) :
    Injective (coordJac (n := n) x₀ φ w) := by
  obtain ⟨-, hW, hφm, hinjm, -, -⟩ := id hl
  have hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w := hφm.contMDiffAt (hW.mem_nhds hw)
  have hmf := mfderiv_eq_chartFrame_comp_coordJac (n := n) hφ hx
  intro a b hab
  have h0 : Injective (mfderiv 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) φ w : (𝔼 k) →L[ℝ] (𝔼 n)) := hinjm w hw
  rw [hmf] at h0
  exact Function.Injective.of_comp (f := chartFrame (E := 𝔼 n) x₀ (φ w)) h0 hab

/-- `P⊥ ∘ P⊥ = P⊥`. -/
theorem normalProj_idem (hx : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) (a : 𝔼 n) :
    normalProj (n := n) x₀ φ w (normalProj (n := n) x₀ φ w a) = normalProj (n := n) x₀ φ w a :=
  (normalProj_eq_self_iff hx hinj _).2 (coordMetricJ_normalProj hx hinj a)

/-- **The parametrization lands in `νS`.** -/
theorem normalBundleParam_mem {S : Set M} {U : Set M} {W : Set (𝔼 k)}
    (hl : IsLocalParam (n := n) k S U W φ) (hw : w ∈ W) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (a : 𝔼 n) : normalBundleParam (n := n) x₀ φ w a ∈ normalBundleSet (n := n) k S :=
  (mem_normalBundleSet_iff_normalProj_eq hl hw hx _).2
    (normalProj_idem hx (coordJac_injective_of_localParam hl hw hx) a)

/-- **The `TM` chart at `⟨x₀, 0⟩` of the parametrization**: `(ψ w, P⊥(w) a)`. -/
theorem extChartAt_tangent_normalBundleParam (hx : φ w ∈ (chartAt (𝔼 n) x₀).source) (a : 𝔼 n) :
    extChartAt 𝓘(ℝ, 𝔼 n).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)
        (normalBundleParam (n := n) x₀ φ w a) =
      (coordParam (n := n) x₀ φ w, normalProj (n := n) x₀ φ w a) := by
  rw [extChartAt_tangent_apply]
  exact Prod.ext rfl (tangentCoordChange_chartFrame hx _)

/-- Inversely, the parametrization is the inverse `TM` chart applied to `(ψ w, P⊥(w) a)`. -/
theorem normalBundleParam_eq_symm (hx : φ w ∈ (chartAt (𝔼 n) x₀).source) (a : 𝔼 n) :
    normalBundleParam (n := n) x₀ φ w a =
      (extChartAt 𝓘(ℝ, 𝔼 n).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).symm
        (coordParam (n := n) x₀ φ w, normalProj (n := n) x₀ φ w a) := by
  rw [← extChartAt_tangent_normalBundleParam hx a]
  exact ((extChartAt 𝓘(ℝ, 𝔼 n).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).left_inv
    ((mem_extChartAt_tangent_source_iff _ _).2 hx)).symm

/-- **Smoothness of the parametrization of `νS`** (as a map into `TM`), on `𝔼 k × 𝔼 n`. -/
theorem contMDiffAt_normalBundleParam {a : 𝔼 n}
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) :
    ContMDiffAt 𝓘(ℝ, (𝔼 k) × (𝔼 n)) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun p : (𝔼 k) × (𝔼 n) ↦ normalBundleParam (n := n) x₀ φ p.1 p.2) (w, a) := by
  have hP := contDiffAt_normalProj hφ hx hinj
  have hψ := contDiffAt_coordParam hφ hx
  have h1 : ContDiffAt ℝ ∞ (fun p : (𝔼 k) × (𝔼 n) ↦
      ((coordParam (n := n) x₀ φ p.1, normalProj (n := n) x₀ φ p.1 p.2) : (𝔼 n) × (𝔼 n))) (w, a) :=
    (hψ.comp (w, a) contDiffAt_fst).prodMk
      ((hP.comp (w, a) contDiffAt_fst).clm_apply contDiffAt_snd)
  have h2 : ContMDiffAt 𝓘(ℝ, (𝔼 k) × (𝔼 n)) 𝓘(ℝ, 𝔼 n).tangent ∞
      ((extChartAt 𝓘(ℝ, 𝔼 n).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).symm ∘
        fun p : (𝔼 k) × (𝔼 n) ↦
          ((coordParam (n := n) x₀ φ p.1, normalProj (n := n) x₀ φ p.1 p.2) : (𝔼 n) × (𝔼 n)))
      (w, a) := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, (𝔼 n) × (𝔼 n))) (w, a) ?_ h1.contMDiffAt
    have hmem : (coordParam (n := n) x₀ φ w, normalProj (n := n) x₀ φ w a) ∈
        (extChartAt 𝓘(ℝ, 𝔼 n).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).target := by
      rw [extChartAt_tangent_target]
      exact ⟨coordParam_mem_target hx, mem_univ _⟩
    exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼 n).tangent) (n := ∞)
      (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼 n).tangent) _).mem_nhds hmem)
  refine h2.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p : (𝔼 k) × (𝔼 n) in 𝓝 (w, a), φ p.1 ∈ (chartAt (𝔼 n) x₀).source :=
    (hφ.continuousAt.comp continuousAt_fst).eventually_mem
      ((chartAt (𝔼 n) x₀).open_source.mem_nhds hx)
  filter_upwards [hev] with p hp
  exact normalBundleParam_eq_symm hp p.2

/-- Smoothness on `𝔼 k × L`, where `L = normalSpaceCoord x₀ φ w₀` is the fibre of `νS` at `x₀`
in the chart at `x₀`. -/
theorem contMDiffAt_normalBundleParamL {w₀ : 𝔼 k}
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) (a : normalSpaceCoord (n := n) x₀ φ w₀) :
    ContMDiffAt 𝓘(ℝ, (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀)) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun p : (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀) ↦
        normalBundleParam (n := n) x₀ φ p.1 (p.2 : 𝔼 n)) (w, a) := by
  have h := contMDiffAt_normalBundleParam (a := (a : 𝔼 n)) hφ hx hinj
  have hl : ContDiffAt ℝ ∞ (fun p : (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀) ↦
      ((p.1, (p.2 : 𝔼 n)) : (𝔼 k) × (𝔼 n))) (w, a) :=
    contDiffAt_fst.prodMk ((normalSpaceCoord (n := n) x₀ φ w₀).subtypeL.contDiff.contDiffAt.comp
      (w, a) contDiffAt_snd)
  exact h.comp (I' := 𝓘(ℝ, (𝔼 k) × (𝔼 n))) (w, a) hl.contMDiffAt

/-- **The derivative at the zero section.** The coordinate map `(w, a) ↦ (ψ w, P⊥(w) a)` has, at
`(w, 0)`, the derivative `(η, b) ↦ (J(w) η, P⊥(w) b)`. -/
theorem hasFDerivAt_normalBundleParamChart
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) :
    HasFDerivAt (fun p : (𝔼 k) × (𝔼 n) ↦
        ((coordParam (n := n) x₀ φ p.1, normalProj (n := n) x₀ φ p.1 p.2) : (𝔼 n) × (𝔼 n)))
      (((coordJac (n := n) x₀ φ w).comp (ContinuousLinearMap.fst ℝ (𝔼 k) (𝔼 n))).prod
        ((normalProj (n := n) x₀ φ w).comp (ContinuousLinearMap.snd ℝ (𝔼 k) (𝔼 n))))
      (w, 0) := by
  have hψ : HasFDerivAt (coordParam (n := n) x₀ φ) (coordJac (n := n) x₀ φ w) w :=
    ((contDiffAt_coordParam hφ hx).differentiableAt (by simp)).hasFDerivAt
  have hP := ((contDiffAt_normalProj hφ hx hinj).differentiableAt (by simp)).hasFDerivAt
  have h1 := hψ.comp (w, (0 : 𝔼 n)) (hasFDerivAt_fst (𝕜 := ℝ) (E := 𝔼 k) (F := 𝔼 n))
  have hPf := hP.comp (w, (0 : 𝔼 n)) (hasFDerivAt_fst (𝕜 := ℝ) (E := 𝔼 k) (F := 𝔼 n))
  have h2 := hPf.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (E := 𝔼 k) (F := 𝔼 n))
  refine (h1.prodMk h2).congr_fderiv ?_
  ext <;> simp

/-- The same derivative on `𝔼 k × L`, `L = normalSpaceCoord x₀ φ w`: `(η, b) ↦ (J(w) η, b)`,
because `P⊥(w)` is the identity on `L`. -/
theorem hasFDerivAt_normalBundleParamChartL
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w)) :
    HasFDerivAt (fun p : (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w) ↦
        ((coordParam (n := n) x₀ φ p.1,
          normalProj (n := n) x₀ φ p.1 (p.2 : 𝔼 n)) : (𝔼 n) × (𝔼 n)))
      (((coordJac (n := n) x₀ φ w).comp
          (ContinuousLinearMap.fst ℝ (𝔼 k) (normalSpaceCoord (n := n) x₀ φ w))).prod
        ((normalSpaceCoord (n := n) x₀ φ w).subtypeL.comp
          (ContinuousLinearMap.snd ℝ (𝔼 k) (normalSpaceCoord (n := n) x₀ φ w))))
      (w, 0) := by
  have h := hasFDerivAt_normalBundleParamChart hφ hx hinj
  let L := normalSpaceCoord (n := n) x₀ φ w
  let T : (𝔼 k) × L →L[ℝ] (𝔼 k) × (𝔼 n) :=
    (ContinuousLinearMap.fst ℝ (𝔼 k) L).prod (L.subtypeL.comp (ContinuousLinearMap.snd ℝ (𝔼 k) L))
  have hT : HasFDerivAt (fun p : (𝔼 k) × L ↦ ((p.1, (p.2 : 𝔼 n)) : (𝔼 k) × (𝔼 n))) T (w, 0) :=
    T.hasFDerivAt
  have hc := HasFDerivAt.comp (w, (0 : L)) (by simpa using h) hT
  refine hc.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨η, b⟩ ↦ Prod.ext (by simp [T]) ?_
  have hb := (mem_normalSpaceCoord_iff hx hinj _).1 b.2
  simpa [T] using (normalProj_eq_self_iff hx hinj _).2 hb

/-- **Linear algebra of the parametrization.** If `‖P⊥(w) - P⊥(w₀)‖ ≤ 1/2`, then every `ξ` fixed by
`P⊥(w)` is `P⊥(w) a` for some `a ∈ L = normalSpaceCoord x₀ φ w₀` with `‖a‖ ≤ 2 ‖ξ‖`. -/
theorem exists_normalProj_preimage {S : Set M} {U : Set M} {W : Set (𝔼 k)} {w₀ : 𝔼 k}
    (hl : IsLocalParam (n := n) k S U W φ) (hw₀ : w₀ ∈ W) (hw : w ∈ W)
    (hx₀ : φ w₀ ∈ (chartAt (𝔼 n) x₀).source) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hclose : ‖normalProj (n := n) x₀ φ w - normalProj (n := n) x₀ φ w₀‖ ≤ 1 / 2)
    (ξ : 𝔼 n) (hξ : normalProj (n := n) x₀ φ w ξ = ξ) :
    ∃ a : normalSpaceCoord (n := n) x₀ φ w₀,
      normalProj (n := n) x₀ φ w (a : 𝔼 n) = ξ ∧ ‖(a : 𝔼 n)‖ ≤ 2 * ‖ξ‖ := by
  have hinj₀ := coordJac_injective_of_localParam hl hw₀ hx₀
  have hinj := coordJac_injective_of_localParam hl hw hx
  have hPL : ∀ a : normalSpaceCoord (n := n) x₀ φ w₀,
      normalProj (n := n) x₀ φ w₀ (a : 𝔼 n) = a := fun a ↦
    (normalProj_eq_self_iff hx₀ hinj₀ _).2 ((mem_normalSpaceCoord_iff hx₀ hinj₀ _).1 a.2)
  have hmem : ∀ a : 𝔼 n, normalProj (n := n) x₀ φ w a ∈ normalSpaceCoord (n := n) x₀ φ w :=
    fun a ↦ (mem_normalSpaceCoord_iff hx hinj _).2 (coordMetricJ_normalProj hx hinj a)
  have hnorm : ∀ a : normalSpaceCoord (n := n) x₀ φ w₀,
      ‖(a : 𝔼 n)‖ ≤ 2 * ‖normalProj (n := n) x₀ φ w (a : 𝔼 n)‖ := by
    intro a
    have h1 : (a : 𝔼 n) - normalProj (n := n) x₀ φ w (a : 𝔼 n) =
        (normalProj (n := n) x₀ φ w₀ - normalProj (n := n) x₀ φ w) (a : 𝔼 n) := by
      simp [hPL a]
    have h2 : ‖(a : 𝔼 n) - normalProj (n := n) x₀ φ w (a : 𝔼 n)‖ ≤ 1 / 2 * ‖(a : 𝔼 n)‖ := by
      rw [h1]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right hclose (norm_nonneg _)
    have h3 := norm_le_insert' (a : 𝔼 n) (normalProj (n := n) x₀ φ w (a : 𝔼 n))
    rw [norm_sub_rev] at h2
    linarith [norm_sub_norm_le (a : 𝔼 n) (normalProj (n := n) x₀ φ w (a : 𝔼 n)),
      norm_sub_rev (a : 𝔼 n) (normalProj (n := n) x₀ φ w (a : 𝔼 n))]
  let T : normalSpaceCoord (n := n) x₀ φ w₀ →ₗ[ℝ] normalSpaceCoord (n := n) x₀ φ w :=
    LinearMap.codRestrict _
      ((normalProj (n := n) x₀ φ w : (𝔼 n) →ₗ[ℝ] (𝔼 n)).comp
        (normalSpaceCoord (n := n) x₀ φ w₀).subtype) (fun a ↦ hmem a)
  have hTinj : Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h0 : normalProj (n := n) x₀ φ w (a : 𝔼 n) = 0 := congrArg Subtype.val ha
    have := hnorm a
    rw [h0, norm_zero] at this
    exact Subtype.ext (norm_le_zero_iff.1 (by linarith))
  have hrank : Module.finrank ℝ (normalSpaceCoord (n := n) x₀ φ w₀) =
      Module.finrank ℝ (normalSpaceCoord (n := n) x₀ φ w) := by
    have h1 := finrank_normalSpaceCoord hx₀ hinj₀
    have h2 := finrank_normalSpaceCoord hx hinj
    omega
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hTinj
  obtain ⟨a, ha⟩ := hsurj ⟨ξ, (mem_normalSpaceCoord_iff hx hinj _).2
    (coordMetricJ_normalProj hx hinj ξ ▸ by rw [hξ])⟩
  have hPa : normalProj (n := n) x₀ φ w (a : 𝔼 n) = ξ := congrArg Subtype.val ha
  exact ⟨a, hPa, by simpa [hPa] using hnorm a⟩

/-- **Local surjectivity of the parametrization onto `νS`.** Let `φ` be a local parametrization of
`S` with `φ w₀ = x₀`. For every neighbourhood `N` of `(w₀, 0)` in `𝔼 k × L`
(`L = normalSpaceCoord x₀ φ w₀`) there is a neighbourhood `O` of the zero vector `0_{x₀}` in `TM`
such that every `v ∈ νS ∩ O` equals `normalBundleParam x₀ φ w a` for some `w ∈ W` and `a ∈ L` with
`(w, a) ∈ N`. -/
theorem exists_normalBundleParam_eq {S : Set M} {U : Set M} {W : Set (𝔼 k)} {w₀ : 𝔼 k}
    (hl : IsLocalParam (n := n) k S U W φ) (hw₀ : w₀ ∈ W) (hx₀ : φ w₀ = x₀)
    {N : Set ((𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀))} (hN : N ∈ 𝓝 (w₀, 0)) :
    ∃ O ∈ 𝓝 (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M),
      ∀ v ∈ normalBundleSet (n := n) k S, v ∈ O →
        ∃ (w : 𝔼 k) (a : normalSpaceCoord (n := n) x₀ φ w₀), w ∈ W ∧ (w, a) ∈ N ∧
          normalBundleParam (n := n) x₀ φ w (a : 𝔼 n) = v := by
  have hxc : φ w₀ ∈ (chartAt (𝔼 n) x₀).source := hx₀ ▸ mem_chart_source _ _
  have hinj₀ := coordJac_injective_of_localParam hl hw₀ hxc
  obtain ⟨hU, hW, hφm, hinjm, himg, hemb⟩ := id hl
  have hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w₀ := hφm.contMDiffAt (hW.mem_nhds hw₀)
  have hPc : ContinuousAt (normalProj (n := n) x₀ φ) w₀ :=
    (contDiffAt_normalProj hφ hxc hinj₀).continuousAt
  obtain ⟨u, hu, t, ht, hut⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hGev : ∀ᶠ w in 𝓝 w₀, w ∈ u ∧ w ∈ W ∧ φ w ∈ (chartAt (𝔼 n) x₀).source ∧
      ‖normalProj (n := n) x₀ φ w - normalProj (n := n) x₀ φ w₀‖ ≤ 1 / 2 := by
    have h1 : ∀ᶠ w in 𝓝 w₀, φ w ∈ (chartAt (𝔼 n) x₀).source :=
      hφ.continuousAt.eventually_mem ((chartAt (𝔼 n) x₀).open_source.mem_nhds hxc)
    have h2 : ∀ᶠ w in 𝓝 w₀, normalProj (n := n) x₀ φ w ∈
        Metric.closedBall (normalProj (n := n) x₀ φ w₀) (1 / 2) :=
      hPc.eventually (Metric.closedBall_mem_nhds _ (by norm_num))
    filter_upwards [hu, hW.mem_nhds hw₀, h1, h2] with w h1 h2 h3 h4
    exact ⟨h1, h2, h3, by simpa [dist_eq_norm] using h4⟩
  obtain ⟨G, hGsub, hGo, hw₀G⟩ := _root_.mem_nhds_iff.1 hGev
  have hTo : IsOpen ((fun w : W ↦ (w : 𝔼 k)) ⁻¹' G) := hGo.preimage continuous_subtype_val
  obtain ⟨O', hO'o, hO'⟩ := hemb.isInducing.isOpen_iff.1 hTo
  have hφw₀O' : φ w₀ ∈ O' := by
    have : (⟨w₀, hw₀⟩ : W) ∈ (W.domRestrict φ) ⁻¹' O' := by rw [hO']; exact hw₀G
    exact this
  set Φ := extChartAt 𝓘(ℝ, 𝔼 n).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) with hΦ
  set O : Set (TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
    {v | v.proj ∈ O' ∩ U ∩ (chartAt (𝔼 n) x₀).source ∧ ‖(Φ v).2‖ < ρ / 2} with hOdef
  have hx₀U : x₀ ∈ U := by
    have : φ w₀ ∈ φ '' W := mem_image_of_mem φ hw₀
    rw [himg] at this
    exact hx₀ ▸ this.2
  refine ⟨O, ?_, ?_⟩
  · have hv₀ : (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ O := by
      refine ⟨⟨⟨hx₀ ▸ hφw₀O', hx₀U⟩, mem_chart_source _ _⟩, ?_⟩
      have : (Φ (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).2 = 0 := by
        rw [hΦ, extChartAt_tangent_apply]
        exact map_zero _
      rw [this, norm_zero]; positivity
    have hc : ContinuousAt Φ (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼 n).tangent) _).continuousAt
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼 n).tangent) _).mem_nhds (mem_extChartAt_source _))
    have h1 : ∀ᶠ v in 𝓝 (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M),
        v.proj ∈ O' ∩ U ∩ (chartAt (𝔼 n) x₀).source :=
      (FiberBundle.continuous_proj (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n) : M → Type _)).continuousAt.eventually_mem
        ((hO'o.inter hU |>.inter (chartAt (𝔼 n) x₀).open_source).mem_nhds hv₀.1)
    have h2 : ∀ᶠ v in 𝓝 (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M), ‖(Φ v).2‖ < ρ / 2 :=
      (continuous_norm.continuousAt.comp (continuous_snd.continuousAt.comp hc)).eventually_lt
        continuousAt_const (by simpa using hv₀.2)
    filter_upwards [h1, h2] with v hv1 hv2 using ⟨hv1, hv2⟩
  · rintro ⟨y, v2⟩ hv ⟨⟨⟨hyO', hyU⟩, hyx⟩, hvn⟩
    have hyS : y ∈ S := hv.1
    have hyimg : y ∈ φ '' W := by rw [himg]; exact ⟨hyS, hyU⟩
    obtain ⟨w, hwW, rfl⟩ := hyimg
    have hwG : w ∈ G := by
      have : (⟨w, hwW⟩ : W) ∈ (W.domRestrict φ) ⁻¹' O' := hyO'
      rw [hO'] at this
      exact this
    obtain ⟨hwu, -, hxw, hclose⟩ := hGsub hwG
    set ξ : 𝔼 n := tangentCoordChange 𝓘(ℝ, 𝔼 n) (φ w) x₀ (φ w) v2 with hξ
    have hv2 : (chartFrame (E := 𝔼 n) x₀ (φ w) ξ : TangentSpace 𝓘(ℝ, 𝔼 n) (φ w)) = v2 :=
      chartFrame_tangentCoordChange hxw v2
    have hvξ : (⟨φ w, (chartFrame (E := 𝔼 n) x₀ (φ w) ξ : TangentSpace 𝓘(ℝ, 𝔼 n) (φ w))⟩ :
        TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ normalBundleSet (n := n) k S := by rw [hv2]; exact hv
    have hPξ := (mem_normalBundleSet_iff_normalProj_eq hl hwW hxw ξ).1 hvξ
    obtain ⟨a, haP, han⟩ := exists_normalProj_preimage hl hw₀ hwW hxc hxw hclose ξ hPξ
    have hξn : ‖ξ‖ < ρ / 2 := by
      have : (Φ (⟨φ w, v2⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)).2 = ξ := by
        rw [hΦ, extChartAt_tangent_apply]
      rwa [this] at hvn
    have ha0 : a ∈ Metric.ball (0 : normalSpaceCoord (n := n) x₀ φ w₀) ρ := by
      rw [mem_ball_zero_iff]
      change ‖(a : 𝔼 n)‖ < ρ
      linarith
    refine ⟨w, a, hwW, hut ⟨hwu, hball ha0⟩, ?_⟩
    simp only [normalBundleParam, haP]
    exact congrArg (fun z : TangentSpace 𝓘(ℝ, 𝔼 n) (φ w) ↦
      (⟨φ w, z⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) hv2

end RicciGeometry
