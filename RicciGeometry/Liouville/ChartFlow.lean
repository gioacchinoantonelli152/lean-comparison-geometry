module

public import IntermediateCurvature.Analysis.Jacobi
public import IntermediateCurvature.Geometry.ChristoffelLC
public import IntermediateCurvature.Geometry.ODEFlowSmooth
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The normalized geodesic spray in a chart and its divergence

Part of the proof of Lemma 17.4. In the preferred chart at
`x₀` with coordinates `(y, w)` on `TM`:

* `sprayQ x₀ (y, w) = G(y)(w, w)` (the squared speed), `chartSpray x₀ (y, w) = (w, -Γ(y)(w, w))`
  (the geodesic spray), `normSpray = Q^{-1/2} • chartSpray` (the normalized spray) and
  `chartDensity x₀ (y, w) = √det G(y) · √det G(y)` (the density of `m` in natural coordinates);
* `fderiv_sprayQ_chartSpray`: `DQ(X) = 0` (conservation of energy);
* `trace_fderiv_chartSpray`: `tr DX = -2 tr Γ(·, w)`;
* **`div_normSpray`**: `Dρ(X̃) + ρ tr DX̃ = 0` on `sprayDomain x₀ = {y ∈ target, Q > 0}`.
-/

@[expose] public section

noncomputable section

open Set Filter Bundle Manifold IntermediateCurvature
open scoped Topology Manifold ContDiff

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Trace on a product: `tr L = tr (fst ∘ L ∘ inl) + tr (snd ∘ L ∘ inr)`. -/
theorem trace_prod_eq {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [Module.Free ℝ V] [Module.Finite ℝ V] [Module.Free ℝ W] [Module.Finite ℝ W]
    (L : (V × W) →ₗ[ℝ] (V × W)) :
    LinearMap.trace ℝ (V × W) L =
      LinearMap.trace ℝ V (LinearMap.fst ℝ V W ∘ₗ L ∘ₗ LinearMap.inl ℝ V W) +
        LinearMap.trace ℝ W (LinearMap.snd ℝ V W ∘ₗ L ∘ₗ LinearMap.inr ℝ V W) := by
  have hL : L = (L ∘ₗ LinearMap.inl ℝ V W) ∘ₗ LinearMap.fst ℝ V W +
      (L ∘ₗ LinearMap.inr ℝ V W) ∘ₗ LinearMap.snd ℝ V W := by
    ext p <;> simp [← map_add]
  conv_lhs => rw [hL]
  rw [map_add, LinearMap.trace_comp_comm' (LinearMap.fst ℝ V W) (L ∘ₗ LinearMap.inl ℝ V W),
    LinearMap.trace_comp_comm' (LinearMap.snd ℝ V W) (L ∘ₗ LinearMap.inr ℝ V W)]

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

-- Instance shortcuts for nested continuous-linear-map spaces (as in the source's `Christoffel`).
local instance instNACGBilinRG {m : ℕ} : NormedAddCommGroup ((𝔼 m) →L[ℝ] (𝔼 m) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinRG {m : ℕ} : NormedSpace ℝ ((𝔼 m) →L[ℝ] (𝔼 m) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The squared speed `Q(y, w) = G(y)(w, w)` in the chart at `x₀`. -/
def sprayQ (x₀ : M) (p : (𝔼 n) × (𝔼 n)) : ℝ := chartMetric x₀ p.1 p.2 p.2

/-- The geodesic spray `(y, w) ↦ (w, -Γ(y)(w, w))` in the chart at `x₀`. -/
def chartSpray (x₀ : M) (p : (𝔼 n) × (𝔼 n)) : (𝔼 n) × (𝔼 n) :=
  (p.2, -christoffel x₀ p.1 p.2)

/-- The normalized spray `Q^{-1/2} • X`. -/
def normSpray (x₀ : M) (p : (𝔼 n) × (𝔼 n)) : (𝔼 n) × (𝔼 n) :=
  (√(sprayQ x₀ p))⁻¹ • chartSpray x₀ p

/-- The density `√det G(y) · √det G(y)` of `m` in natural coordinates. -/
def chartDensity (x₀ : M) (p : (𝔼 n) × (𝔼 n)) : ℝ :=
  √(chartGram x₀ p.1).det * √(chartGram x₀ p.1).det

/-- The domain `{(y, w) : y ∈ target, Q(y, w) > 0}` of the normalized spray. -/
def sprayDomain (x₀ : M) : Set ((𝔼 n) × (𝔼 n)) :=
  {p | p.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ∧ 0 < sprayQ x₀ p}

theorem contDiffAt_sprayQ {x₀ : M} {p : (𝔼 n) × (𝔼 n)}
    (hp : p.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) : ContDiffAt ℝ ∞ (sprayQ x₀) p := by
  have hG : ContDiffAt ℝ ∞ (fun p : (𝔼 n) × (𝔼 n) ↦ chartMetric x₀ p.1) p :=
    (contDiffAt_chartMetric hp).comp p contDiffAt_fst
  exact (hG.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd

theorem contDiffAt_chartSpray {x₀ : M} {p : (𝔼 n) × (𝔼 n)}
    (hp : p.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) : ContDiffAt ℝ ∞ (chartSpray x₀) p :=
  contDiffAt_snd.prodMk (contDiffAt_christoffel hp p.2).neg

theorem contDiffAt_normSpray {x₀ : M} {p : (𝔼 n) × (𝔼 n)} (hp : p ∈ sprayDomain x₀) :
    ContDiffAt ℝ ∞ (normSpray x₀) p :=
  (((contDiffAt_sprayQ hp.1).sqrt hp.2.ne').inv (Real.sqrt_pos.2 hp.2).ne').smul
    (contDiffAt_chartSpray hp.1)

theorem isOpen_sprayDomain (x₀ : M) : IsOpen (sprayDomain (n := n) x₀) := by
  have hT : IsOpen ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ×ˢ (univ : Set (𝔼 n))) :=
    (isOpen_extChartAt_target x₀).prod isOpen_univ
  have hc : ContinuousOn (sprayQ x₀) ((extChartAt 𝓘(ℝ, 𝔼 n) x₀).target ×ˢ univ) :=
    fun p hp ↦ (contDiffAt_sprayQ hp.1).continuousAt.continuousWithinAt
  have := hc.isOpen_inter_preimage hT (isOpen_Ioi (a := (0 : ℝ)))
  convert this using 1
  ext p
  simp [sprayDomain]

/-- **Conservation of energy**: `DQ(X) = 0`. -/
theorem fderiv_sprayQ_chartSpray {x₀ : M} {p : (𝔼 n) × (𝔼 n)}
    (hp : p.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    fderiv ℝ (sprayQ x₀) p (chartSpray x₀ p) = 0 := by
  have hG : HasFDerivAt (fun p : (𝔼 n) × (𝔼 n) ↦ chartMetric x₀ p.1)
      ((fderiv ℝ (chartMetric x₀) p.1).comp (ContinuousLinearMap.fst ℝ (𝔼 n) (𝔼 n))) p :=
    (((contDiffAt_chartMetric hp).differentiableAt (by simp)).hasFDerivAt).comp p hasFDerivAt_fst
  have h := (hG.clm_apply hasFDerivAt_snd).clm_apply hasFDerivAt_snd
  rw [show (fun p : (𝔼 n) × (𝔼 n) ↦ chartMetric x₀ p.1 p.2 p.2) = sprayQ x₀ from rfl] at h
  rw [h.fderiv]
  obtain ⟨y, w⟩ := p
  have hk := chartMetric_christoffel hp w w
  have hs := chartMetric_symm x₀ y w (christoffel x₀ y w)
  simp only [chartSpray, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
    map_neg, ContinuousLinearMap.neg_apply] at *
  simp only [chartMetricDeriv] at hk
  linarith


/-- Polarization: `Γ(w + t b, w + t b) = Γ(w, w) + t • (2 • Γ(b, w)) + t² • Γ(b, b)`. -/
theorem christoffel_add_smul {x₀ : M} {y : 𝔼 n} (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target)
    (w b : 𝔼 n) (t : ℝ) :
    christoffel x₀ y (w + t • b) =
      christoffel x₀ y w + t • ((2 : ℝ) • christoffelBilin x₀ y b w) +
        (t ^ 2) • christoffel x₀ y b := by
  have hr : ∀ u v v' : 𝔼 n, christoffelBilin x₀ y u (v + v') =
      christoffelBilin x₀ y u v + christoffelBilin x₀ y u v' := fun u v v' ↦ by
    rw [christoffelBilin_comm hy, christoffelBilin_add_left hy, christoffelBilin_comm hy v,
      christoffelBilin_comm hy v']
  have hs : ∀ (c : ℝ) (u v : 𝔼 n), christoffelBilin x₀ y u (c • v) =
      c • christoffelBilin x₀ y u v := fun c u v ↦ by
    rw [christoffelBilin_comm hy, christoffelBilin_smul_left hy, christoffelBilin_comm hy]
  rw [← christoffelBilin_self hy, ← christoffelBilin_self hy w, ← christoffelBilin_self hy b,
    christoffelBilin_add_left hy, hr, hr, christoffelBilin_smul_left hy, hs,
    christoffelBilin_smul_left hy, hs, christoffelBilin_comm hy w b]
  module

/-- The derivative of `t ↦ Γ(w + t b, w + t b)` at `0`. -/
theorem hasDerivAt_christoffel_line {x₀ : M} {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) (w b : 𝔼 n) :
    HasDerivAt (fun t : ℝ ↦ christoffel x₀ y (w + t • b))
      ((2 : ℝ) • christoffelBilin x₀ y b w) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).smul_const ((2 : ℝ) • christoffelBilin x₀ y b w)).const_add
    (christoffel x₀ y w)).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (christoffel x₀ y b))
  simp only [id, one_smul] at h
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by simp)
  exact christoffel_add_smul hy w b t

/-- `tr DX = -2 tr Γ(·, w)`. -/
theorem trace_fderiv_chartSpray {x₀ : M} {p : (𝔼 n) × (𝔼 n)}
    (hp : p.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    LinearMap.trace ℝ ((𝔼 n) × (𝔼 n))
        (fderiv ℝ (chartSpray x₀) p : ((𝔼 n) × (𝔼 n)) →ₗ[ℝ] (𝔼 n) × (𝔼 n)) =
      -2 * LinearMap.trace ℝ (𝔼 n) (christoffelLin x₀ p.1 p.2) := by
  set D := fderiv ℝ (chartSpray x₀) p with hDdef
  have hD : HasFDerivAt (chartSpray x₀) D p :=
    ((contDiffAt_chartSpray hp).differentiableAt (by simp)).hasFDerivAt
  have hdir : ∀ v, HasDerivAt (fun t : ℝ ↦ chartSpray x₀ (p + t • v)) (D v) 0 := by
    intro v
    have hl : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    exact hD.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hl (by simp)
  have h1 : LinearMap.fst ℝ (𝔼 n) (𝔼 n) ∘ₗ (D : _ →ₗ[ℝ] _) ∘ₗ LinearMap.inl ℝ (𝔼 n) (𝔼 n) = 0 := by
    refine LinearMap.ext fun a ↦ ?_
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := chartSpray x₀ (p + (0 : ℝ) • (a, 0)))).comp_hasDerivAt
      (0 : ℝ) (hdir (a, 0))
    have hc : (fun t : ℝ ↦ (chartSpray x₀ (p + t • (a, 0))).1) = fun _ ↦ p.2 := by
      funext t; simp [chartSpray]
    have h' : HasDerivAt (fun t : ℝ ↦ (chartSpray x₀ (p + t • (a, 0))).1) (D (a, 0)).1 0 := h
    rw [hc] at h'
    simpa using h'.unique (hasDerivAt_const (0 : ℝ) p.2)
  have h2 : LinearMap.snd ℝ (𝔼 n) (𝔼 n) ∘ₗ (D : _ →ₗ[ℝ] _) ∘ₗ LinearMap.inr ℝ (𝔼 n) (𝔼 n) =
      (-2 : ℝ) • christoffelLin x₀ p.1 p.2 := by
    refine LinearMap.ext fun b ↦ ?_
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := chartSpray x₀ (p + (0 : ℝ) • (0, b)))).comp_hasDerivAt
      (0 : ℝ) (hdir (0, b))
    have hc : (fun t : ℝ ↦ (chartSpray x₀ (p + t • (0, b))).2) =
        fun t ↦ -christoffel x₀ p.1 (p.2 + t • b) := by
      funext t; simp [chartSpray]
    have h' : HasDerivAt (fun t : ℝ ↦ (chartSpray x₀ (p + t • (0, b))).2) (D (0, b)).2 0 := h
    rw [hc] at h'
    have := h'.unique (hasDerivAt_christoffel_line hp p.2 b).neg
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply,
      ContinuousLinearMap.coe_coe, LinearMap.snd_apply, LinearMap.smul_apply,
      christoffelLin_apply hp]
    rw [this]
    module
  rw [trace_prod_eq, h1, h2, map_zero, map_smul, smul_eq_mul, zero_add]

/-- **The divergence identity**: `Dρ(X̃) + ρ tr DX̃ = 0` on the spray domain. -/
theorem div_normSpray {x₀ : M} {p : (𝔼 n) × (𝔼 n)} (hp : p ∈ sprayDomain x₀) :
    fderiv ℝ (chartDensity x₀) p (normSpray x₀ p) +
      chartDensity x₀ p * LinearMap.trace ℝ ((𝔼 n) × (𝔼 n))
        (fderiv ℝ (normSpray x₀) p : ((𝔼 n) × (𝔼 n)) →ₗ[ℝ] (𝔼 n) × (𝔼 n)) = 0 := by
  obtain ⟨L, hL, hLu⟩ := hasFDerivAt_sqrt_det_chartGram (x₀ := x₀) hp.1
  set s := √(chartGram x₀ p.1).det with hsdef
  set T := LinearMap.trace ℝ (𝔼 n) (christoffelLin x₀ p.1 p.2) with hT
  have hs : HasFDerivAt (fun q : (𝔼 n) × (𝔼 n) ↦ √(chartGram x₀ q.1).det)
      (L.comp (ContinuousLinearMap.fst ℝ (𝔼 n) (𝔼 n))) p := hL.comp p hasFDerivAt_fst
  have hρ : HasFDerivAt (chartDensity x₀) (s • L.comp (ContinuousLinearMap.fst ℝ (𝔼 n) (𝔼 n)) +
      s • L.comp (ContinuousLinearMap.fst ℝ (𝔼 n) (𝔼 n))) p := hs.mul hs
  set DQ := fderiv ℝ (sprayQ x₀) p with hDQ
  have hQ : HasFDerivAt (sprayQ x₀) DQ p :=
    ((contDiffAt_sprayQ hp.1).differentiableAt (by simp)).hasFDerivAt
  have hpos : 0 < √(sprayQ x₀ p) := Real.sqrt_pos.2 hp.2
  set g := (√(sprayQ x₀ p))⁻¹ with hgdef
  set Dg : ((𝔼 n) × (𝔼 n)) →L[ℝ] ℝ :=
    (-(√(sprayQ x₀ p) ^ 2)⁻¹) • (1 / (2 * √(sprayQ x₀ p))) • DQ with hDg
  have hg : HasFDerivAt (fun q ↦ (√(sprayQ x₀ q))⁻¹) Dg p :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt p (hQ.sqrt hp.2.ne')
  set DS := fderiv ℝ (chartSpray x₀) p with hDS
  have hX : HasFDerivAt (chartSpray x₀) DS p :=
    ((contDiffAt_chartSpray hp.1).differentiableAt (by simp)).hasFDerivAt
  have hN : HasFDerivAt (normSpray x₀) (g • DS + Dg.smulRight (chartSpray x₀ p)) p :=
    hg.smul hX
  have hDg0 : Dg (chartSpray x₀ p) = 0 := by
    rw [hDg, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      fderiv_sprayQ_chartSpray hp.1, smul_zero, smul_zero]
  have hsr : ((Dg.smulRight (chartSpray x₀ p) : ((𝔼 n) × (𝔼 n)) →L[ℝ] (𝔼 n) × (𝔼 n)) :
      ((𝔼 n) × (𝔼 n)) →ₗ[ℝ] (𝔼 n) × (𝔼 n)) =
      (Dg : ((𝔼 n) × (𝔼 n)) →ₗ[ℝ] ℝ).smulRight (chartSpray x₀ p) :=
    LinearMap.ext fun _ ↦ rfl
  have htr : LinearMap.trace ℝ ((𝔼 n) × (𝔼 n))
      ((g • DS + Dg.smulRight (chartSpray x₀ p) : ((𝔼 n) × (𝔼 n)) →L[ℝ] (𝔼 n) × (𝔼 n)) :
        ((𝔼 n) × (𝔼 n)) →ₗ[ℝ] (𝔼 n) × (𝔼 n)) = g * (-2 * T) := by
    rw [ContinuousLinearMap.coe_add, ContinuousLinearMap.coe_smul, hsr, map_add, map_smul,
      LinearMap.trace_smulRight, hDS, trace_fderiv_chartSpray hp.1, smul_eq_mul,
      ContinuousLinearMap.coe_coe, hDg0, add_zero]
  rw [hN.fderiv, hρ.fderiv, htr]
  have h1 : (normSpray x₀ p).1 = g • p.2 := rfl
  have h2 : chartDensity x₀ p = s * s := rfl
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', h1, map_smul, hLu, h2,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `DQ(X̃) = 0`. -/
theorem fderiv_sprayQ_normSpray {x₀ : M} {p : (𝔼 n) × (𝔼 n)}
    (hp : p.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) :
    fderiv ℝ (sprayQ x₀) p (normSpray x₀ p) = 0 := by
  rw [normSpray, map_smul, fderiv_sprayQ_chartSpray hp, smul_zero]

/-- **A local flow of the normalized spray** near `p₀ ∈ sprayDomain x₀`, `C²` in space and time,
along which `Q` is constant. -/
theorem exists_normSpray_flow (x₀ : M) {p₀ : (𝔼 n) × (𝔼 n)} (hp₀ : p₀ ∈ sprayDomain x₀) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ ψ : (𝔼 n) × (𝔼 n) → ℝ → (𝔼 n) × (𝔼 n),
      ContDiffOn ℝ 2 (fun q : ((𝔼 n) × (𝔼 n)) × ℝ ↦ ψ q.1 q.2)
        (Metric.ball p₀ r ×ˢ Ioo (-ε) ε) ∧
      ∀ p ∈ Metric.ball p₀ r, ψ p 0 = p ∧ ∀ h ∈ Ioo (-ε) ε, ψ p h ∈ sprayDomain x₀ ∧
        HasDerivAt (ψ p) (normSpray x₀ (ψ p h)) h ∧ sprayQ x₀ (ψ p h) = sprayQ x₀ p := by
  have hF : ContDiffOn ℝ ((2 : ℕ∞) + 1) (normSpray (n := n) x₀) (sprayDomain (n := n) x₀) := fun p hp ↦
    ((contDiffAt_normSpray hp).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  obtain ⟨ε, hε, r, hr, ψ, hψc, hψ⟩ := exists_contDiffOn_flow (isOpen_sprayDomain x₀) hF hp₀ 0
  simp only [zero_sub, zero_add] at hψc hψ
  refine ⟨ε, hε, r, hr, ψ, by exact_mod_cast hψc, fun p hp ↦ ⟨(hψ p hp).1, fun h hh ↦
    ⟨((hψ p hp).2 h hh).1, ((hψ p hp).2 h hh).2, ?_⟩⟩⟩
  have hd : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun s ↦ sprayQ x₀ (ψ p s)) 0 s := by
    intro s hs
    have hD := ((contDiffAt_sprayQ ((hψ p hp).2 s hs).1.1).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s ((hψ p hp).2 s hs).2
    rw [fderiv_sprayQ_normSpray ((hψ p hp).2 s hs).1.1] at hD
    exact hD
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd s hs).deriv) hh h0
  rw [this, (hψ p hp).1]

theorem contDiffAt_chartDensity {x₀ : M} {p : (𝔼 n) × (𝔼 n)}
    (hp : p.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) : ContDiffAt ℝ ∞ (chartDensity x₀) p := by
  have hs : ContDiffAt ℝ ∞ (fun q : (𝔼 n) × (𝔼 n) ↦ √(chartGram x₀ q.1).det) p :=
    ((contDiffOn_sqrt_det_chartGram x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hp)).comp p contDiffAt_fst
  exact hs.mul hs

theorem chartDensity_pos {x₀ : M} {p : (𝔼 n) × (𝔼 n)}
    (hp : p.1 ∈ (extChartAt 𝓘(ℝ, 𝔼 n) x₀).target) : 0 < chartDensity x₀ p := by
  have := Real.sqrt_pos.2 (det_chartGram_pos (x₀ := x₀) hp)
  exact mul_pos this this

end RicciGeometry
