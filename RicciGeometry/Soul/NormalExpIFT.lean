module

public import RicciGeometry.Soul.NormalParam

/-!
# The exponential map on `νS`: derivative at the zero section

Let `φ` be a local parametrization of `S` with `φ w₀ = x₀` and `L = normalSpaceCoord x₀ φ w₀`.
Put `normalExp w a = exp (normalBundleParam w a)`.

* `normalExp_zero` -- `normalExp w 0 = φ w`;
* `contMDiffAt_normalExp` -- smoothness at points where the parametrization lies in the domain of `exp`;
* `hasFDerivAt_chartNormalExpL` -- the derivative of `(w, a) ↦ extChartAt x₀ (normalExp w a)` at
  `(w₀, 0)` on `𝔼 k × L` is `(η, b) ↦ J η + b`. It is computed along the two curves `w ↦ (w, 0)`
  and `b ↦ (w₀, b)`, using `D(exp_{x₀})(0) = id`;
* `chartNormalExpDerivEquiv` -- this derivative is a continuous linear equivalence
  `𝔼 k × L ≃L 𝔼 n` (`range J ∩ L = 0` and `k + (n - k) = n`).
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

/-- `exp` of the parametrization of `νS`: `(w, a) ↦ exp_{φ w}(chartFrame (P⊥(w) a))`. -/
def normalExp (x₀ : M) (φ : (𝔼 k) → M) (w : 𝔼 k) (a : 𝔼 n) : M :=
  expMap (E := 𝔼 n) (normalBundleParam (n := n) x₀ φ w a).proj
    (normalBundleParam (n := n) x₀ φ w a).2

/-- On the zero section, `exp` is the identity: `normalExp w 0 = φ w`. -/
theorem normalExp_zero (w : 𝔼 k) : normalExp (n := n) x₀ φ w 0 = φ w := by
  unfold normalExp normalBundleParam
  simp only [map_zero]
  exact expMap_zero (E := 𝔼 n) (φ w)

/-- Smoothness of `(w, a) ↦ normalExp w a` at points where `exp` is defined. -/
theorem contMDiffAt_normalExp {a : 𝔼 n}
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w))
    (hd : normalBundleParam (n := n) x₀ φ w a ∈ expDomain (𝔼 n) M) :
    ContMDiffAt 𝓘(ℝ, (𝔼 k) × (𝔼 n)) 𝓘(ℝ, 𝔼 n) ∞
      (fun p : (𝔼 k) × (𝔼 n) ↦ normalExp (n := n) x₀ φ p.1 p.2) (w, a) := by
  have h1 := contMDiffAt_normalBundleParam (a := a) hφ hx hinj
  have h2 : ContMDiffAt 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n) ∞
      (fun q : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ expMap (E := 𝔼 n) q.1 q.2)
      (normalBundleParam (n := n) x₀ φ w a) :=
    (contMDiffOn_expMap (E := 𝔼 n) (M := M)).contMDiffAt
      ((isOpen_expDomain (E := 𝔼 n) (M := M)).mem_nhds hd)
  exact h2.comp (I' := 𝓘(ℝ, 𝔼 n).tangent) (w, a) h1

/-- `D(extChartAt x₀ ∘ exp_{p})(0) = id`, as a Fréchet derivative (`p = x₀`). -/
theorem hasFDerivAt_extChartAt_expMap_zero (p : M) :
    HasFDerivAt (fun v : 𝔼 n ↦ extChartAt 𝓘(ℝ, 𝔼 n) p (expMap (E := 𝔼 n) p v))
      (ContinuousLinearMap.id ℝ (𝔼 n)) 0 := by
  have h := (hasMFDerivAt_expMap_zero (E := 𝔼 n) (M := M) p).2
  have h' : HasFDerivWithinAt
      (writtenInExtChartAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (0 : 𝔼 n) (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v))
      (ContinuousLinearMap.id ℝ (𝔼 n)) (range 𝓘(ℝ, 𝔼 n))
      ((extChartAt 𝓘(ℝ, 𝔼 n) (0 : 𝔼 n)) 0) := h
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h'
  have hp : expMap (E := 𝔼 n) p (0 : 𝔼 n) = p := expMap_zero (E := 𝔼 n) p
  have hfun : writtenInExtChartAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (0 : 𝔼 n)
      (fun v : 𝔼 n ↦ expMap (E := 𝔼 n) p v) =
      fun v : 𝔼 n ↦ extChartAt 𝓘(ℝ, 𝔼 n) p (expMap (E := 𝔼 n) p v) := by
    funext v
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq, Function.comp]
    rw [hp]
  rw [hfun] at h'
  exact h'

/-- The parametrization at the zero vector is the zero section. -/
theorem normalBundleParam_zero (w : 𝔼 k) :
    normalBundleParam (n := n) x₀ φ w 0 = (⟨φ w, 0⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) := by
  simp [normalBundleParam]
  rfl

/-- Smoothness of `normalExp` on `𝔼 k × L`, where `L` is the normal space at an arbitrary
parameter `w₀`. -/
theorem contMDiffAt_normalExpL {w₀ : 𝔼 k} {b : normalSpaceCoord (n := n) x₀ φ w₀}
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w))
    (hd : normalBundleParam (n := n) x₀ φ w (b : 𝔼 n) ∈ expDomain (𝔼 n) M) :
    ContMDiffAt 𝓘(ℝ, (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀)) 𝓘(ℝ, 𝔼 n) ∞
      (fun p : (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀) ↦
        normalExp (n := n) x₀ φ p.1 (p.2 : 𝔼 n)) (w, b) := by
  have h1 := contMDiffAt_normalExp (a := (b : 𝔼 n)) hφ hx hinj hd
  have hl : ContDiffAt ℝ ∞ (fun p : (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀) ↦
      ((p.1, (p.2 : 𝔼 n)) : (𝔼 k) × (𝔼 n))) (w, b) :=
    contDiffAt_fst.prodMk ((normalSpaceCoord (n := n) x₀ φ w₀).subtypeL.contDiff.contDiffAt.comp
      (w, b) contDiffAt_snd)
  exact h1.comp (I' := 𝓘(ℝ, (𝔼 k) × (𝔼 n))) (w, b) hl.contMDiffAt

/-- Smoothness of the chart expression of `normalExp` on `𝔼 k × L`. -/
theorem contDiffAt_chartNormalExpL {w₀ : 𝔼 k} {b : normalSpaceCoord (n := n) x₀ φ w₀}
    (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w) (hx : φ w ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w))
    (hd : normalBundleParam (n := n) x₀ φ w (b : 𝔼 n) ∈ expDomain (𝔼 n) M)
    (hxe : normalExp (n := n) x₀ φ w (b : 𝔼 n) ∈ (chartAt (𝔼 n) x₀).source) :
    ContDiffAt ℝ ∞ (fun p : (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀) ↦
      extChartAt 𝓘(ℝ, 𝔼 n) x₀ (normalExp (n := n) x₀ φ p.1 (p.2 : 𝔼 n))) (w, b) :=
  ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) hxe).comp
    (I' := 𝓘(ℝ, 𝔼 n)) (w, b) (contMDiffAt_normalExpL hφ hx hinj hd)).contDiffAt

/-- The candidate derivative `(η, b) ↦ J η + b` of `normalExp` in chart coordinates at `(w₀, 0)`. -/
def chartNormalExpDeriv (x₀ : M) (φ : (𝔼 k) → M) (w₀ : 𝔼 k) :
    ((𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀)) →L[ℝ] (𝔼 n) :=
  (coordJac (n := n) x₀ φ w₀).coprod (normalSpaceCoord (n := n) x₀ φ w₀).subtypeL

/-- **R1: the derivative of `exp` at the zero section.** In the chart at `x₀`, the map
`(w, a) ↦ extChartAt x₀ (exp (normalBundleParam w a))` on `𝔼 k × L` has derivative
`(η, b) ↦ J(w₀) η + b` at `(w₀, 0)`. -/
theorem hasFDerivAt_chartNormalExpL {S : Set M} {U : Set M} {W : Set (𝔼 k)} {w₀ : 𝔼 k}
    (hl : IsLocalParam (n := n) k S U W φ) (hw₀ : w₀ ∈ W) (hx₀ : φ w₀ = x₀) :
    HasFDerivAt (fun p : (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀) ↦
        extChartAt 𝓘(ℝ, 𝔼 n) x₀ (normalExp (n := n) x₀ φ p.1 (p.2 : 𝔼 n)))
      (chartNormalExpDeriv (n := n) x₀ φ w₀) (w₀, 0) := by
  subst hx₀
  have hxc : φ w₀ ∈ (chartAt (𝔼 n) (φ w₀)).source := mem_chart_source _ _
  have hinj₀ := coordJac_injective_of_localParam hl hw₀ hxc
  obtain ⟨-, hW, hφm, -, -, -⟩ := id hl
  have hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w₀ := hφm.contMDiffAt (hW.mem_nhds hw₀)
  have hd : normalBundleParam (n := n) (φ w₀) φ w₀ (((0 : normalSpaceCoord (n := n) (φ w₀) φ w₀)) : 𝔼 n)
      ∈ expDomain (𝔼 n) M := by
    show normalBundleParam (n := n) (φ w₀) φ w₀ (0 : 𝔼 n) ∈ _
    rw [normalBundleParam_zero]
    exact zero_mem_expDomain (E := 𝔼 n) (φ w₀)
  have hxe : normalExp (n := n) (φ w₀) φ w₀ (((0 : normalSpaceCoord (n := n) (φ w₀) φ w₀)) : 𝔼 n)
      ∈ (chartAt (𝔼 n) (φ w₀)).source := by
    show normalExp (n := n) (φ w₀) φ w₀ (0 : 𝔼 n) ∈ _
    rw [normalExp_zero]
    exact hxc
  have hC := contDiffAt_chartNormalExpL (b := 0) hφ hxc hinj₀ hd hxe
  have hD := (hC.differentiableAt (by simp)).hasFDerivAt
  -- the curve `w ↦ (w, 0)`
  have hc1 : HasFDerivAt
      (fun w : 𝔼 k ↦ ((w, 0) : (𝔼 k) × (normalSpaceCoord (n := n) (φ w₀) φ w₀)))
      (ContinuousLinearMap.inl ℝ (𝔼 k) (normalSpaceCoord (n := n) (φ w₀) φ w₀)) w₀ :=
    by
      have h := ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.inl ℝ (𝔼 k) (normalSpaceCoord (n := n) (φ w₀) φ w₀)) (x := w₀)
      exact h
  have h1 := hD.comp w₀ hc1
  have hψ : HasFDerivAt (coordParam (n := n) (φ w₀) φ) (coordJac (n := n) (φ w₀) φ w₀) w₀ :=
    ((contDiffAt_coordParam hφ hxc).differentiableAt (by simp)).hasFDerivAt
  have heq1 : ((fun p : (𝔼 k) × (normalSpaceCoord (n := n) (φ w₀) φ w₀) ↦
      extChartAt 𝓘(ℝ, 𝔼 n) (φ w₀) (normalExp (n := n) (φ w₀) φ p.1 (p.2 : 𝔼 n))) ∘
        fun w : 𝔼 k ↦ ((w, 0) : (𝔼 k) × (normalSpaceCoord (n := n) (φ w₀) φ w₀))) =
      coordParam (n := n) (φ w₀) φ := by
    funext w
    show extChartAt 𝓘(ℝ, 𝔼 n) (φ w₀) (normalExp (n := n) (φ w₀) φ w (0 : 𝔼 n)) = _
    rw [normalExp_zero]
    rfl
  rw [heq1] at h1
  have e1 := h1.unique hψ
  -- the curve `b ↦ (w₀, b)`
  have hc2 : HasFDerivAt
      (fun b : normalSpaceCoord (n := n) (φ w₀) φ w₀ ↦
        ((w₀, b) : (𝔼 k) × (normalSpaceCoord (n := n) (φ w₀) φ w₀)))
      (ContinuousLinearMap.inr ℝ (𝔼 k) (normalSpaceCoord (n := n) (φ w₀) φ w₀)) 0 :=
    by
      have h := (hasFDerivAt_const (𝕜 := ℝ) w₀ (0 : normalSpaceCoord (n := n) (φ w₀) φ w₀)).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) (0 : normalSpaceCoord (n := n) (φ w₀) φ w₀))
      exact h
  have h2 := hD.comp (0 : normalSpaceCoord (n := n) (φ w₀) φ w₀) hc2
  have hcf : ∀ v : 𝔼 n, (chartFrame (E := 𝔼 n) (φ w₀) (φ w₀) v : 𝔼 n) = v := fun v ↦
    tangentCoordChange_self (I := 𝓘(ℝ, 𝔼 n)) (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) (φ w₀))
  have hexp := (hasFDerivAt_extChartAt_expMap_zero (n := n) (φ w₀)).comp
    (0 : normalSpaceCoord (n := n) (φ w₀) φ w₀)
    (normalSpaceCoord (n := n) (φ w₀) φ w₀).subtypeL.hasFDerivAt
  have heq2 : ((fun p : (𝔼 k) × (normalSpaceCoord (n := n) (φ w₀) φ w₀) ↦
      extChartAt 𝓘(ℝ, 𝔼 n) (φ w₀) (normalExp (n := n) (φ w₀) φ p.1 (p.2 : 𝔼 n))) ∘
        fun b : normalSpaceCoord (n := n) (φ w₀) φ w₀ ↦
          ((w₀, b) : (𝔼 k) × (normalSpaceCoord (n := n) (φ w₀) φ w₀))) =
      (fun v : 𝔼 n ↦ extChartAt 𝓘(ℝ, 𝔼 n) (φ w₀) (expMap (E := 𝔼 n) (φ w₀) v)) ∘
        (normalSpaceCoord (n := n) (φ w₀) φ w₀).subtypeL := by
    funext b
    have hPb : normalProj (n := n) (φ w₀) φ w₀ (b : 𝔼 n) = b :=
      (normalProj_eq_self_iff hxc hinj₀ _).2 ((mem_normalSpaceCoord_iff hxc hinj₀ _).1 b.2)
    have hne : normalExp (n := n) (φ w₀) φ w₀ (b : 𝔼 n) = expMap (E := 𝔼 n) (φ w₀) (b : 𝔼 n) := by
      show expMap (E := 𝔼 n) (φ w₀)
        (chartFrame (E := 𝔼 n) (φ w₀) (φ w₀) (normalProj (n := n) (φ w₀) φ w₀ (b : 𝔼 n)) :
          TangentSpace 𝓘(ℝ, 𝔼 n) (φ w₀)) = _
      rw [hPb]
      exact congrArg (expMap (E := 𝔼 n) (φ w₀)) (hcf _)
    show extChartAt 𝓘(ℝ, 𝔼 n) (φ w₀) (normalExp (n := n) (φ w₀) φ w₀ (b : 𝔼 n)) = _
    rw [hne]
    rfl
  rw [heq2] at h2
  have e2 := h2.unique hexp
  refine hD.congr_fderiv (ContinuousLinearMap.ext fun ⟨η, b⟩ ↦ ?_)
  have a1 := congrArg (fun T : (𝔼 k) →L[ℝ] (𝔼 n) ↦ T η) e1
  have a2 := congrArg (fun T : normalSpaceCoord (n := n) (φ w₀) φ w₀ →L[ℝ] (𝔼 n) ↦ T b) e2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, Submodule.subtypeL_apply, ContinuousLinearMap.id_apply] at a1 a2
  have hsum : ((η, b) : (𝔼 k) × (normalSpaceCoord (n := n) (φ w₀) φ w₀)) = (η, 0) + (0, b) := by
    simp
  unfold chartNormalExpDeriv
  rw [ContinuousLinearMap.coprod_apply, hsum, map_add, a1, a2]
  simp

/-- The derivative `(η, b) ↦ J η + b` is bijective: `range J ∩ L = 0` and `k + (n - k) = n`. -/
theorem chartNormalExpDeriv_bijective {w₀ : 𝔼 k} (hx : φ w₀ ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w₀)) :
    Bijective (chartNormalExpDeriv (n := n) x₀ φ w₀) := by
  have hPL : ∀ b : normalSpaceCoord (n := n) x₀ φ w₀,
      normalProj (n := n) x₀ φ w₀ (b : 𝔼 n) = b := fun b ↦
    (normalProj_eq_self_iff hx hinj _).2 ((mem_normalSpaceCoord_iff hx hinj _).1 b.2)
  have hinj' : Injective (chartNormalExpDeriv (n := n) x₀ φ w₀) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨η, b⟩ h
    have h' : coordJac (n := n) x₀ φ w₀ η + (b : 𝔼 n) = 0 := by
      simpa [chartNormalExpDeriv] using h
    have hP := congrArg (normalProj (n := n) x₀ φ w₀) h'
    rw [map_add, normalProj_coordJac hx hinj, hPL, map_zero, zero_add] at hP
    have hb : b = 0 := Subtype.ext hP
    subst hb
    have h0 : coordJac (n := n) x₀ φ w₀ η = 0 := by simpa using h'
    have : η = 0 := hinj (by rw [h0, map_zero])
    simp [this]
  refine ⟨hinj', ?_⟩
  have hrank : Module.finrank ℝ ((𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀)) =
      Module.finrank ℝ (𝔼 n) := by
    rw [Module.finrank_prod]
    have := finrank_normalSpaceCoord hx hinj
    simp only [finrank_euclideanSpace_fin]
    omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (chartNormalExpDeriv (n := n) x₀ φ w₀ : _ →ₗ[ℝ] _))).1 hinj'

/-- The derivative at the zero section as a continuous linear equivalence `𝔼 k × L ≃L 𝔼 n`. -/
def chartNormalExpDerivEquiv {w₀ : 𝔼 k} (hx : φ w₀ ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w₀)) :
    ((𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀)) ≃L[ℝ] (𝔼 n) :=
  (LinearEquiv.ofBijective (chartNormalExpDeriv (n := n) x₀ φ w₀ : _ →ₗ[ℝ] _)
    (chartNormalExpDeriv_bijective hx hinj)).toContinuousLinearEquiv

theorem coe_chartNormalExpDerivEquiv {w₀ : 𝔼 k} (hx : φ w₀ ∈ (chartAt (𝔼 n) x₀).source)
    (hinj : Injective (coordJac (n := n) x₀ φ w₀)) :
    ((chartNormalExpDerivEquiv hx hinj : _ ≃L[ℝ] _) :
      ((𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀)) →L[ℝ] (𝔼 n)) =
      chartNormalExpDeriv (n := n) x₀ φ w₀ :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- **N-3: the exponential map on `νS` is a local diffeomorphism near the zero section.**
Let `φ` be a local parametrization of `S` with `φ w₀ = x₀`, and `L = normalSpaceCoord x₀ φ w₀`
(the fibre of `νS` at `x₀` in chart coordinates). There are an open neighbourhood `N` of `(w₀, 0)`
in `𝔼 k × L` and an open set `Q ⊆ M` such that `F (w, a) = exp (normalBundleParam w a)` is
smooth and injective on `N`, maps `N` onto `Q`, and has a smooth inverse `G : Q → N`.
On `N` the parameter `w` lies in `W`, `φ w` in the chart at `x₀`, and the parametrization of `νS`
in the domain of `exp`. -/
theorem exists_normalExp_localDiffeo {S : Set M} {U : Set M} {W : Set (𝔼 k)} {w₀ : 𝔼 k}
    (hl : IsLocalParam (n := n) k S U W φ) (hw₀ : w₀ ∈ W) (hx₀ : φ w₀ = x₀) :
    ∃ (N : Set ((𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀))) (Q : Set M)
      (G : M → (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀)),
      IsOpen N ∧ (w₀, 0) ∈ N ∧ IsOpen Q ∧
      (∀ p ∈ N, p.1 ∈ W ∧ φ p.1 ∈ (chartAt (𝔼 n) x₀).source ∧
        normalBundleParam (n := n) x₀ φ p.1 (p.2 : 𝔼 n) ∈ expDomain (𝔼 n) M) ∧
      ContMDiffOn 𝓘(ℝ, (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀)) 𝓘(ℝ, 𝔼 n) ∞
        (fun p ↦ normalExp (n := n) x₀ φ p.1 (p.2 : 𝔼 n)) N ∧
      InjOn (fun p : (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀) ↦
        normalExp (n := n) x₀ φ p.1 (p.2 : 𝔼 n)) N ∧
      (fun p : (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀) ↦
        normalExp (n := n) x₀ φ p.1 (p.2 : 𝔼 n)) '' N = Q ∧
      ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, (𝔼 k) × (normalSpaceCoord (n := n) x₀ φ w₀)) ∞ G Q ∧
      (∀ p ∈ N, G (normalExp (n := n) x₀ φ p.1 (p.2 : 𝔼 n)) = p) ∧
      (∀ q ∈ Q, G q ∈ N ∧ normalExp (n := n) x₀ φ (G q).1 ((G q).2 : 𝔼 n) = q) := by
  have hxc : φ w₀ ∈ (chartAt (𝔼 n) x₀).source := hx₀ ▸ mem_chart_source _ _
  have hinj₀ := coordJac_injective_of_localParam hl hw₀ hxc
  obtain ⟨-, hW, hφm, -, -, -⟩ := id hl
  have hφ : ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ w₀ := hφm.contMDiffAt (hW.mem_nhds hw₀)
  set L := normalSpaceCoord (n := n) x₀ φ w₀ with hL
  set F : (𝔼 k) × L → M := fun p ↦ normalExp (n := n) x₀ φ p.1 (p.2 : 𝔼 n) with hF
  set Ê : (𝔼 k) × L → 𝔼 n := fun p ↦ extChartAt 𝓘(ℝ, 𝔼 n) x₀ (F p) with hÊdef
  have hdφ : ∀ p : (𝔼 k) × L, p.1 ∈ W → ContMDiffAt 𝓘(ℝ, 𝔼 k) 𝓘(ℝ, 𝔼 n) ∞ φ p.1 := fun p hp ↦
    hφm.contMDiffAt (hW.mem_nhds hp)
  have hd0 : normalBundleParam (n := n) x₀ φ w₀ (((0 : L)) : 𝔼 n) ∈ expDomain (𝔼 n) M := by
    show normalBundleParam (n := n) x₀ φ w₀ (0 : 𝔼 n) ∈ _
    rw [normalBundleParam_zero]
    exact zero_mem_expDomain (E := 𝔼 n) (φ w₀)
  have hF0 : F (w₀, 0) = x₀ := by
    show normalExp (n := n) x₀ φ w₀ (0 : 𝔼 n) = x₀
    rw [normalExp_zero, hx₀]
  have hxe0 : F (w₀, 0) ∈ (chartAt (𝔼 n) x₀).source := by rw [hF0]; exact mem_chart_source _ _
  have hC : ContDiffAt ℝ ∞ Ê (w₀, 0) := contDiffAt_chartNormalExpL hφ hxc hinj₀ hd0 hxe0
  have hÊ : HasFDerivAt Ê (chartNormalExpDeriv (n := n) x₀ φ w₀) (w₀, 0) :=
    hasFDerivAt_chartNormalExpL hl hw₀ hx₀
  let Deq := chartNormalExpDerivEquiv hxc hinj₀
  have hÊ' : HasFDerivAt Ê (Deq : ((𝔼 k) × L) →L[ℝ] (𝔼 n)) (w₀, 0) := by
    rw [coe_chartNormalExpDerivEquiv]; exact hÊ
  -- continuity of the parametrization and of `F` at `(w₀, 0)`
  have hP : ContinuousAt (fun p : (𝔼 k) × L ↦
      normalBundleParam (n := n) x₀ φ p.1 (p.2 : 𝔼 n)) (w₀, 0) :=
    (contMDiffAt_normalBundleParamL (w₀ := w₀) hφ hxc hinj₀ 0).continuousAt
  have hF1 : ContinuousAt F (w₀, 0) := by
    have hE : ContinuousAt (fun q : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ expMap (E := 𝔼 n) q.1 q.2)
        (normalBundleParam (n := n) x₀ φ w₀ (((0 : L)) : 𝔼 n)) :=
      ((contMDiffOn_expMap (E := 𝔼 n) (M := M)).contMDiffAt
        ((isOpen_expDomain (E := 𝔼 n) (M := M)).mem_nhds hd0)).continuousAt
    exact ContinuousAt.comp (f := fun p : (𝔼 k) × L ↦
      normalBundleParam (n := n) x₀ φ p.1 (p.2 : 𝔼 n)) hE hP
  have hA : ∀ᶠ p in 𝓝 ((w₀, 0) : (𝔼 k) × L), p.1 ∈ W ∧ φ p.1 ∈ (chartAt (𝔼 n) x₀).source ∧
      normalBundleParam (n := n) x₀ φ p.1 (p.2 : 𝔼 n) ∈ expDomain (𝔼 n) M ∧
      F p ∈ (chartAt (𝔼 n) x₀).source := by
    have e1 : ∀ᶠ p in 𝓝 ((w₀, 0) : (𝔼 k) × L), p.1 ∈ W :=
      continuousAt_fst.eventually_mem (hW.mem_nhds hw₀)
    have e2 : ∀ᶠ p in 𝓝 ((w₀, 0) : (𝔼 k) × L), φ p.1 ∈ (chartAt (𝔼 n) x₀).source :=
      (hφ.continuousAt.comp continuousAt_fst).eventually_mem
        ((chartAt (𝔼 n) x₀).open_source.mem_nhds hxc)
    have e3 := hP.eventually_mem ((isOpen_expDomain (E := 𝔼 n) (M := M)).mem_nhds hd0)
    have e4 := hF1.eventually_mem ((chartAt (𝔼 n) x₀).open_source.mem_nhds hxe0)
    filter_upwards [e1, e2, e3, e4] with p h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hfd : ContinuousAt (fderiv ℝ Ê) (w₀, 0) :=
    (hC.fderiv_right (m := 0) (by simp)).continuousAt
  have hB : ∀ᶠ p in 𝓝 ((w₀, 0) : (𝔼 k) × L),
      fderiv ℝ Ê p ∈ range ((↑) : (((𝔼 k) × L) ≃L[ℝ] (𝔼 n)) → ((𝔼 k) × L) →L[ℝ] (𝔼 n)) := by
    refine hfd.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ?_)
    rw [hÊ'.fderiv]
    exact ⟨Deq, rfl⟩
  obtain ⟨T, hTsub, hTo, hT0⟩ := _root_.mem_nhds_iff.1 (hA.and hB)
  have hCp : ∀ p ∈ T, ContDiffAt ℝ ∞ Ê p := fun p hp ↦ by
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hTsub hp
    exact contDiffAt_chartNormalExpL (hdφ p h1) h2 (coordJac_injective_of_localParam hl h1 h2) h3 h4
  let e : OpenPartialHomeomorph ((𝔼 k) × L) (𝔼 n) :=
    hC.toOpenPartialHomeomorph Ê hÊ' (by simp)
  have hecoe : (e : (𝔼 k) × L → 𝔼 n) = Ê := ContDiffAt.toOpenPartialHomeomorph_coe hC hÊ' (by simp)
  have he0 : ((w₀, 0) : (𝔼 k) × L) ∈ e.source :=
    hC.mem_toOpenPartialHomeomorph_source hÊ' (by simp)
  set N : Set ((𝔼 k) × L) := e.source ∩ T with hN
  have hNo : IsOpen N := e.open_source.inter hTo
  have hgood : ∀ p ∈ N, p.1 ∈ W ∧ φ p.1 ∈ (chartAt (𝔼 n) x₀).source ∧
      normalBundleParam (n := n) x₀ φ p.1 (p.2 : 𝔼 n) ∈ expDomain (𝔼 n) M ∧
      F p ∈ (chartAt (𝔼 n) x₀).source := fun p hp ↦ (hTsub hp.2).1
  have hFsm : ∀ p ∈ N, ContMDiffAt 𝓘(ℝ, (𝔼 k) × L) 𝓘(ℝ, 𝔼 n) ∞ F p := fun p hp ↦ by
    obtain ⟨h1, h2, h3, -⟩ := hgood p hp
    exact contMDiffAt_normalExpL (hdφ p h1) h2 (coordJac_injective_of_localParam hl h1 h2) h3
  have hNimg : IsOpen (e '' N) := e.isOpen_image_of_subset_source hNo inter_subset_left
  have hQeq : F '' N = (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source ∩ extChartAt 𝓘(ℝ, 𝔼 n) x₀ ⁻¹' (e '' N) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨by rw [extChartAt_source]; exact (hgood p hp).2.2.2, ⟨p, hp, rfl⟩⟩
    · rintro ⟨hq, p, hp, hpq⟩
      refine ⟨p, hp, ?_⟩
      have hFp : F p ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).source := by
        rw [extChartAt_source]; exact (hgood p hp).2.2.2
      exact (extChartAt 𝓘(ℝ, 𝔼 n) x₀).injOn hFp hq hpq
  have hQo : IsOpen (F '' N) := by
    rw [hQeq]
    exact (continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼 n)) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼 n)) x₀) hNimg
  have hGat : ∀ p ∈ N, ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, (𝔼 k) × L) ∞
      (fun q : M ↦ e.symm (extChartAt 𝓘(ℝ, 𝔼 n) x₀ q)) (F p) := fun p hp ↦ by
    obtain ⟨Eq, hEq⟩ := (hTsub hp.2).2
    have hder : HasFDerivAt Ê (Eq : ((𝔼 k) × L) →L[ℝ] (𝔼 n)) p := by
      rw [hEq]; exact ((hCp p hp.2).differentiableAt (by simp)).hasFDerivAt
    have hmem : Ê p ∈ e.target := e.map_source hp.1
    have hsymm : e.symm (Ê p) = p := e.left_inv hp.1
    have hcd : ContDiffAt ℝ ∞ e.symm (Ê p) :=
      e.contDiffAt_symm hmem (by rw [hsymm]; exact hder) (by rw [hsymm]; exact hCp p hp.2)
    exact (hcd.contMDiffAt).comp (I' := 𝓘(ℝ, 𝔼 n)) (F p)
      (contMDiffAt_extChartAt' (I := 𝓘(ℝ, 𝔼 n)) (n := ∞) (hgood p hp).2.2.2)
  refine ⟨N, F '' N, fun q ↦ e.symm (extChartAt 𝓘(ℝ, 𝔼 n) x₀ q), hNo, ⟨he0, hT0⟩, hQo,
    fun p hp ↦ ⟨(hgood p hp).1, (hgood p hp).2.1, (hgood p hp).2.2.1⟩,
    fun p hp ↦ (hFsm p hp).contMDiffWithinAt, ?_, rfl, ?_, ?_, ?_⟩
  · intro p hp p' hp' h
    have h1 : e p = e p' := by
      show extChartAt 𝓘(ℝ, 𝔼 n) x₀ (F p) = extChartAt 𝓘(ℝ, 𝔼 n) x₀ (F p')
      rw [show F p = F p' from h]
    exact e.injOn hp.1 hp'.1 h1
  · rintro _ ⟨p, hp, rfl⟩
    exact (hGat p hp).contMDiffWithinAt
  · intro p hp
    exact e.left_inv hp.1
  · rintro _ ⟨p, hp, rfl⟩
    have hG : e.symm (extChartAt 𝓘(ℝ, 𝔼 n) x₀ (F p)) = p := e.left_inv hp.1
    show e.symm (extChartAt 𝓘(ℝ, 𝔼 n) x₀ (F p)) ∈ N ∧
      F (e.symm (extChartAt 𝓘(ℝ, 𝔼 n) x₀ (F p))) = F p
    rw [hG]
    exact ⟨hp, rfl⟩

end RicciGeometry
