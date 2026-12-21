module

public import IntermediateCurvature.Analysis.LipCalculus
public import IntermediateCurvature.Analysis.HessianChart
public import IntermediateCurvature.Analysis.Prop31Aux
public import IntermediateCurvature.Geometry.SegmentInequality
public import IntermediateCurvature.Geometry.LocalMinimality
public import IntermediateCurvature.Geometry.HopfRinowRiemannianComplete

/-!
# The Hessian along geodesics

On a complete Riemannian manifold:

* `ofReal_abs_taylor_le`: a second-order Taylor bound in `ℝ≥0∞`,
  `|f D - f 0 - D f'(D)| ≤ D ∫_0^D |f''|` (via `ofReal_sub_le_lintegral`; no measurability);
* `hasDerivAt_mvfderiv_expMap_smul`: along `γ(s) = exp_p(s θ)`,
  `(w ∘ γ)''(t) = ⟪Hess w (γ'(t)), γ'(t)⟫` (chart Hessian + geodesic equation);
* `hessNormE E w z = √|Hess w|²_HS(z)` as an extended real;
* `ofReal_abs_taylor_expMap_le`: for a unit `θ` and `w` smooth near `γ([0, D])`,
  `|w(γ D) - w(p) - D ⟪∇w, γ'(D)⟫| ≤ D ∫_0^D |Hess w|(γ)`;
* `IsUnitSegment.exists_eq_expMap`: unit-speed minimizing segments are radial geodesics with a
  unit initial vector;
* **`abs_sub_inner_rgrad_le_of_isUnitSegment`** (first statement);
* **`abs_inner_rgrad_distFn_sub_le`** (second statement): if `d_x` is differentiable at `z`
  and `w` is smooth on a neighbourhood of every minimal segment from `x` to `z`,
  `|d(x,z) ⟪∇d_x(z), ∇w(z)⟫ - (w z - w x)| ≤ d(x,z) · F_{|Hess w|}(x, z)`.

The bounds are stated in `ℝ≥0∞`
(`ENNReal.ofReal |…| ≤ ENNReal.ofReal D * …`), which needs no integrability or finiteness of the
segment functional.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

/-! ### A Taylor bound in `ℝ≥0∞` -/

/-- `ofReal |x| ≤ B` from the two one-sided bounds. -/
theorem ofReal_abs_le_of_le {x : ℝ} {B : ℝ≥0∞} (h1 : ENNReal.ofReal x ≤ B)
    (h2 : ENNReal.ofReal (-x) ≤ B) : ENNReal.ofReal |x| ≤ B := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

/-- **Second-order Taylor bound**: `|f D - f 0 - D f'(D)| ≤ D ∫_0^D G` if `|f''| ≤ G` on
`(0, D)`. No measurability of `G` is needed. -/
theorem ofReal_abs_taylor_le {f f' f'' : ℝ → ℝ} {G : ℝ → ℝ≥0∞} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ t ∈ Icc 0 D, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Icc 0 D, HasDerivAt f' (f'' t) t)
    (hG : ∀ t ∈ Ioo 0 D, ENNReal.ofReal |f'' t| ≤ G t) :
    ENNReal.ofReal |f D - f 0 - D * f' D| ≤ ENNReal.ofReal D * ∫⁻ t in Ioo 0 D, G t := by
  rw [restrict_Ioo_eq_restrict_Icc]
  set A := ∫⁻ t in Icc 0 D, G t with hA
  have hA' : ∀ s ∈ Icc 0 D, ENNReal.ofReal |f' s - f' D| ≤ A := by
    intro s hs
    have hsub : Icc s D ⊆ Icc 0 D := Icc_subset_Icc hs.1 le_rfl
    have hc : ContinuousOn f' (Icc s D) := fun t ht ↦
      (hf' t (hsub ht)).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Ioo s D, t ∈ Icc 0 D := fun t ht ↦ hsub (Ioo_subset_Icc_self ht)
    have hGs : ∀ t ∈ Ioo s D, t ∈ Ioo 0 D := fun t ht ↦ ⟨hs.1.trans_lt ht.1, ht.2⟩
    have h1 := ofReal_sub_le_lintegral hs.2 hc (fun t ht ↦ hf' t (hd t ht))
      (g := G) fun t ht ↦ (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (hG t (hGs t ht))
    have h2 := ofReal_sub_le_lintegral (f := fun t ↦ -f' t) hs.2 hc.neg
      (fun t ht ↦ (hf' t (hd t ht)).neg) (g := G)
      fun t ht ↦ (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans (hG t (hGs t ht))
    have hmono : ∫⁻ t in Icc s D, G t ≤ A := lintegral_mono_set hsub
    refine ofReal_abs_le_of_le ?_ ?_
    · refine le_trans (le_of_eq ?_) (h2.trans hmono); congr 1; ring
    · refine le_trans (le_of_eq ?_) (h1.trans hmono); congr 1; ring
  have hg : ∀ t ∈ Icc 0 D, HasDerivAt (fun s ↦ f s - s * f' D) (f' t - f' D) t := fun t ht ↦ by
    exact ((hf t ht).sub ((hasDerivAt_id' t).mul_const (f' D))).congr_deriv (by ring)
  have hgc : ContinuousOn (fun s ↦ f s - s * f' D) (Icc 0 D) := fun t ht ↦
    (hg t ht).continuousAt.continuousWithinAt
  have hconst : ∫⁻ _ in Icc 0 D, A = ENNReal.ofReal D * A := by
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]
  have h1 := ofReal_sub_le_lintegral hD hgc (fun t ht ↦ hg t (Ioo_subset_Icc_self ht))
    (g := fun _ ↦ A) fun t ht ↦ (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      (hA' t (Ioo_subset_Icc_self ht))
  have h2 := ofReal_sub_le_lintegral (f := fun s ↦ -(f s - s * f' D)) hD hgc.neg
    (fun t ht ↦ (hg t (Ioo_subset_Icc_self ht)).neg) (g := fun _ ↦ A)
    fun t ht ↦ (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans
      (hA' t (Ioo_subset_Icc_self ht))
  rw [hconst] at h1 h2
  refine ofReal_abs_le_of_le ?_ ?_
  · refine le_trans (le_of_eq ?_) h1; congr 1; ring
  · refine le_trans (le_of_eq ?_) h2; congr 1; ring

/-! ### Second derivative along radial geodesics -/

section Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]

variable (E) in
/-- The Hilbert–Schmidt norm `|Hess w|(z)` of the Hessian, as an extended real. -/
def hessNormE (w : M → ℝ) (z : M) : ℝ≥0∞ := ENNReal.ofReal √(hsNormSq (rhess E w z))

omit [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M] in
/-- `|⟪Hess w (v), v⟫| ≤ |Hess w|` for a unit vector `v`. -/
theorem ofReal_abs_inner_rhess_le (w : M → ℝ) {z : M} {v : TangentSpace 𝓘(ℝ, E) z}
    (hv : ‖v‖ = 1) : ENNReal.ofReal |⟪rhess E w z v, v⟫| ≤ hessNormE E w z := by
  refine ENNReal.ofReal_le_ofReal ?_
  calc |⟪rhess E w z v, v⟫| ≤ ‖rhess E w z v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖rhess E w z‖ * ‖v‖ * ‖v‖ := by gcongr; exact (rhess E w z).le_opNorm v
    _ = ‖rhess E w z‖ := by rw [hv, mul_one, mul_one]
    _ ≤ √(hsNormSq (rhess E w z)) := opNorm_le_sqrt_hsNormSq _

omit [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M] in
theorem mem_geodesicDomain_of_complete [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
    (p : M) (θ : E) (s : ℝ) : s ∈ geodesicDomain p θ := by
  rw [geodesicDomain_eq_univ]; trivial

set_option backward.isDefEq.respectTransparency false in
/-- **Second derivative along a radial geodesic**: for `γ(s) = exp_p(s θ)` and `w` smooth near
`γ t`, the derivative of `s ↦ dw(γ'(s))` at `t` is `⟪Hess w (γ'(t)), γ'(t)⟫`. -/
theorem hasDerivAt_mvfderiv_expMap_smul {w : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hw : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ w U) {p : M} {θ : E} {t : ℝ}
    (ht : expMap (E := E) p (t • θ : E) ∈ U) :
    HasDerivAt (fun s : ℝ ↦
        mvfderiv 𝓘(ℝ, E) w (expMap (E := E) p (s • θ : E)) (dExp p (s • θ) θ))
      ⟪rhess E w (expMap (E := E) p (t • θ : E)) (dExp p (t • θ) θ), dExp p (t • θ) θ⟫ t := by
  set γ : ℝ → M := fun s ↦ expMap (E := E) p (s • θ : E) with hγ
  set x₀ := γ t with hx₀
  have hγc : Continuous γ := by
    have h := contMDiffOn_expMap_smul_curve (E := E) p θ
    rw [geodesicDomain_eq_univ] at h
    exact (contMDiffOn_univ.1 h).continuous
  have hgeoOn : IsGeodesicOn E γ univ := by
    have h := isGeodesicOn_geodesic (E := E) p θ
    rw [geodesicDomain_eq_univ] at h
    have e : γ = geodesic p θ := funext fun s ↦ expMap_smul (mem_geodesicDomain_of_complete p θ s)
    rwa [e]
  have hg : IsChartGeodesicAt E x₀ γ t := hgeoOn t trivial x₀ (mem_chart_source E x₀)
  set c := chartCurve E x₀ γ with hc
  set F := chartFun (E := E) w x₀ with hF
  have hwx₀ : CMDiffAt 2 w x₀ := (hw.contMDiffAt (hU.mem_nhds ht)).of_le (by simp)
  have hF2 : ContDiffAt ℝ 2 F (c t) := contDiffAt_chartFun hwx₀
  have hFev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 F (c s) :=
    hg.hasDerivAt.continuousAt.tendsto.eventually (hF2.eventually (by simp))
  have hev : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s ↦ w (γ s)) (fderiv ℝ F (c s) (deriv c s)) s := by
    filter_upwards [hg.1, hFev, hg.eventually_eq_symm.eventually_nhds] with s hs1 hs2 hs3
    have h := (hs2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hs1.2
    refine h.congr_of_eventuallyEq (hs3.mono fun r hr ↦ ?_)
    show w (γ r) = w ((extChartAt 𝓘(ℝ, E) x₀).symm (c r))
    rw [← hr]
  have hev2 : ∀ᶠ s in 𝓝 t, mvfderiv 𝓘(ℝ, E) w (γ s) (dExp p (s • θ) θ) =
      fderiv ℝ F (c s) (deriv c s) := by
    filter_upwards [hev, hγc.continuousAt.preimage_mem_nhds (hU.mem_nhds ht)] with s hs hsU
    have h1 := hasDerivAt_comp_expMap_smul (p := p) (v := θ) (t := s)
      ((hw.contMDiffAt (hU.mem_nhds hsU)).mdifferentiableAt (by simp))
    exact h1.unique hs
  have hA : HasDerivAt (fun s ↦ fderiv ℝ F (c s)) (fderiv ℝ (fderiv ℝ F) (c t) (deriv c t)) t :=
    ((hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      t hg.hasDerivAt
  have hD := (hA.clm_apply hg.2).congr_of_eventuallyEq hev2
  convert hD using 1
  have hv : deriv c t = dExp p (t • θ) θ :=
    (hasDerivAt_chartCurve_of_hasMFDerivAt (E := E)
      (hasMFDerivAt_expMap_smul (mem_geodesicDomain_of_complete p θ t))).deriv
  rw [inner_rhess_self_eq_chart hwx₀, chartHess, hv, map_neg,
    ← christoffelBilin_self hg.chartCurve_mem_target]
  rfl

/-- **Taylor bound along a unit-speed radial geodesic** `γ(t) = exp_p(t θ)`, `‖θ‖ = 1`:
`|w(γ D) - w p - D ⟪∇w(γ D), γ'(D)⟫| ≤ D ∫_0^D |Hess w|(γ t) dt`. -/
theorem ofReal_abs_taylor_expMap_le {w : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hw : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ w U) {p : M} {θ : E}
    (hθ : @norm (TangentSpace 𝓘(ℝ, E) p) _ θ = 1) {D : ℝ} (hD : 0 ≤ D)
    (hγU : ∀ t ∈ Icc 0 D, expMap (E := E) p (t • θ : E) ∈ U) :
    ENNReal.ofReal |w (expMap (E := E) p (D • θ : E)) - w p -
        D * ⟪rgrad (E := E) w (expMap (E := E) p (D • θ : E)), dExp p (D • θ) θ⟫| ≤
      ENNReal.ofReal D * ∫⁻ t in Ioo 0 D, hessNormE E w (expMap (E := E) p (t • θ : E)) := by
  have h := ofReal_abs_taylor_le (f := fun s ↦ w (expMap (E := E) p (s • θ : E)))
    (f' := fun s ↦ mvfderiv 𝓘(ℝ, E) w (expMap (E := E) p (s • θ : E)) (dExp p (s • θ) θ))
    (f'' := fun s ↦ ⟪rhess E w (expMap (E := E) p (s • θ : E)) (dExp p (s • θ) θ),
      dExp p (s • θ) θ⟫)
    (G := fun s ↦ hessNormE E w (expMap (E := E) p (s • θ : E))) hD
    (fun s hs ↦ hasDerivAt_comp_expMap_smul
      ((hw.contMDiffAt (hU.mem_nhds (hγU s hs))).mdifferentiableAt (by simp)))
    (fun s hs ↦ hasDerivAt_mvfderiv_expMap_smul hU hw (hγU s hs))
    (fun s _ ↦ ofReal_abs_inner_rhess_le w
      ((norm_dExp_smul_self (mem_geodesicDomain_of_complete p θ s)).trans hθ))
  simp only [expMap_zero_smul] at h
  rwa [inner_rgrad]

/-! ### Unit segments -/

/-- A unit-speed minimizing segment from `x` to `z` (`D = d(x, z) > 0`) is the radial geodesic
`t ↦ exp_x(t θ)` with `‖θ‖ = 1`, and `D θ` lies in the segment domain. -/
theorem IsUnitSegment.exists_eq_expMap {x z : M} {γ : ℝ → M}
    (hγ : IsUnitSegment x z γ) (hD : 0 < (edist x z).toReal) :
    ∃ θ : E, @norm (TangentSpace 𝓘(ℝ, E) x) _ θ = 1 ∧
      ((edist x z).toReal • θ : E) ∈ segDom E x ∧
      ∀ t ∈ Icc 0 (edist x z).toReal, γ t = expMap (E := E) x (t • θ : E) := by
  set D := (edist x z).toReal with hDdef
  obtain ⟨h0, hDz, hiso⟩ := hγ
  obtain ⟨v, hv⟩ := exists_expMap_smul_eq_of_edist_eq (E := E) hD hiso
  rw [h0] at hv
  obtain ⟨r, hr, e, he⟩ := exists_isNormalBall (E := E) x
  set N := @norm (TangentSpace 𝓘(ℝ, E) x) _ v with hN
  have hN0 : 0 ≤ N := tnorm_nonneg x v
  set τ := min D (r / (2 * (N + 1))) with hτ
  have hτpos : 0 < τ := lt_min hD (by positivity)
  have hτD : τ ≤ D := min_le_left _ _
  have hτr : τ * N < r := by
    have h1 : τ ≤ r / (2 * (N + 1)) := min_le_right _ _
    have h2 : τ * N ≤ r / (2 * (N + 1)) * N := mul_le_mul_of_nonneg_right h1 hN0
    have h3 : r / (2 * (N + 1)) * N < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hmem : (τ • v : E) ∈ tangentBall E x r := by
    refine mem_tangentBall_iff_norm.mpr ?_
    rw [tnorm_smul, abs_of_pos hτpos]; exact hτr
  have e1 := he.edist_expMap hmem
  have hxτ : edist x (γ τ) = ENNReal.ofReal τ := by
    have h := hiso 0 ⟨le_rfl, hD.le⟩ τ ⟨hτpos.le, hτD⟩
    rwa [h0, zero_sub, abs_neg, abs_of_pos hτpos] at h
  rw [hv τ ⟨hτpos.le, hτD⟩, hxτ, tnorm_smul, abs_of_pos hτpos] at e1
  have hτN : τ = τ * N := (ENNReal.ofReal_eq_ofReal_iff hτpos.le (by positivity)).mp e1
  have hN1 : N = 1 := by
    have := mul_left_cancel₀ hτpos.ne' (hτN.symm.trans (mul_one τ).symm)
    exact this
  refine ⟨v, hN1, ?_, fun t ht ↦ (hv t ht).symm⟩
  show edist x (expMap (E := E) x (D • v : E)) = _
  rw [hv D ⟨hD.le, le_rfl⟩, hDz, tnorm_unit_smul x hN1 hD.le, hDdef, ENNReal.ofReal_toReal]
  exact (ENNReal.toReal_pos_iff.mp hD).2.ne

/-- **H1, first statement**: if `w` is smooth on an open set `U` containing a unit-speed minimizing
segment `γ` from `x` to `z` (`D = d(x, z) > 0`), then `γ` is the radial geodesic with unit
initial vector `θ` and
`|w z - w x - D ⟪∇w(z), γ'(D)⟫| ≤ D ∫_0^D |Hess w|(γ t) dt`, where `γ'(D) = d(exp_x)_{Dθ}(θ)`. -/
theorem abs_sub_inner_rgrad_le_of_isUnitSegment {w : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hw : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ w U) {x z : M} {γ : ℝ → M} (hγ : IsUnitSegment x z γ)
    (hγU : ∀ t ∈ Icc 0 (edist x z).toReal, γ t ∈ U) (hD : 0 < (edist x z).toReal) :
    ∃ θ : E, @norm (TangentSpace 𝓘(ℝ, E) x) _ θ = 1 ∧
      ((edist x z).toReal • θ : E) ∈ segDom E x ∧
      (∀ t ∈ Icc 0 (edist x z).toReal, γ t = expMap (E := E) x (t • θ : E)) ∧
      z = expMap (E := E) x ((edist x z).toReal • θ : E) ∧
      ENNReal.ofReal |w z - w x - (edist x z).toReal *
          ⟪rgrad (E := E) w z, dExp x ((edist x z).toReal • θ) θ⟫| ≤
        ENNReal.ofReal (edist x z).toReal *
          ∫⁻ t in Ioo 0 (edist x z).toReal, hessNormE E w (γ t) := by
  obtain ⟨θ, hθ, hseg, hrep⟩ := IsUnitSegment.exists_eq_expMap (E := E) hγ hD
  set D := (edist x z).toReal with hDdef
  have hz : z = expMap (E := E) x (D • θ : E) := by
    rw [← hrep D ⟨hD.le, le_rfl⟩]; exact hγ.2.1.symm
  refine ⟨θ, hθ, hseg, hrep, hz, ?_⟩
  have hint : ∫⁻ t in Ioo 0 D, hessNormE E w (γ t) =
      ∫⁻ t in Ioo 0 D, hessNormE E w (expMap (E := E) x (t • θ : E)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [hrep t (Ioo_subset_Icc_self ht)]
  rw [hint]
  have h := ofReal_abs_taylor_expMap_le hU hw hθ hD.le fun t ht ↦ by
    rw [← hrep t ht]; exact hγU t ht
  clear_value D
  subst hz
  exact h

/-- **H1, second statement**: if the distance function `d_x` is differentiable at `z` and `w` is
smooth on an open set containing every unit-speed minimizing segment from `x` to `z`, then
`|d(x,z) ⟪∇d_x(z), ∇w(z)⟫ - (w z - w x)| ≤ d(x,z) · F_{|Hess w|}(x, z)`. -/
theorem abs_inner_rgrad_distFn_sub_le [ConnectedSpace M] {w : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hw : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ w U) {x z : M} (hd : MDiffAt (distFn x) z)
    (hsegU : ∀ γ : ℝ → M, IsUnitSegment x z γ → ∀ t ∈ Icc 0 (edist x z).toReal, γ t ∈ U) :
    ENNReal.ofReal |(edist x z).toReal *
        ⟪rgrad (E := E) (distFn x) z, rgrad (E := E) w z⟫ - (w z - w x)| ≤
      ENNReal.ofReal (edist x z).toReal * segmentIntegral (hessNormE E w) x z := by
  rcases (ENNReal.toReal_nonneg (a := edist x z)).eq_or_lt with h0 | hD
  · have hxz : x = z := by
      have hne := edist_ne_top_of_connectedSpace x z
      refine edist_eq_zero.mp ?_
      rw [← ENNReal.ofReal_toReal hne, ← h0, ENNReal.ofReal_zero]
    subst hxz
    simp
  have h0 : ENNReal.ofReal (edist x z).toReal ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hD
  rw [segmentIntegral, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hγ ↦ ?_
  obtain ⟨θ, hθ, hseg, -, hz, h⟩ :=
    abs_sub_inner_rgrad_le_of_isUnitSegment hU hw hγ (hsegU γ hγ) hD
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [abs_sub_comm]
  congr 2
  rw [real_inner_comm]
  congr 2
  set D := (edist x z).toReal with hDdef
  clear_value D
  subst hz
  exact rgrad_distFn_eq_of_mem_segDom hθ hD hseg hd

end Geodesic

end IntermediateCurvature
