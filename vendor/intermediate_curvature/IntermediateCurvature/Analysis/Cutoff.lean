module

public import IntermediateCurvature.Analysis.CutoffMollify
public import IntermediateCurvature.Analysis.Bochner
public import IntermediateCurvature.Geometry.HopfRinowRiemannian
public import IntermediateCurvature.Metric.LengthSpaceRiemannian

/-!
# Smooth cutoff functions with gradient bounds

On a connected, complete Riemannian manifold `M` (modelled on a finite-dimensional `E`), for every
`x ∈ M` and `r > 0` there is a `C^∞` function `f : M → [0,1]` with `f = 1` on the closed ball
`B̄_r(x)`, `tsupport f ⊆ B_{2r}(x)` (hence compact, by Hopf–Rinow) and `‖∇f‖ ≤ 4/r`
(**`exists_smooth_cutoff`**). The constant `4` is universal (independent of the dimension).

## Construction

Let `d = d(x, ·)` and `h = min 1 (max 0 ((19 r - 10 d)/(8 r)))`, so `h = 1` on `{d ≤ 1.1 r}`,
`h = 0` on `{d ≥ 1.9 r}`, and `h` is `L₀ = 5/(4r)`-Lipschitz.

1. *Local smoothing* (`exists_local_smoothing`). Near `p`, in the preferred chart `φ = φ_p`, on a
   coordinate ball where the chart metric `g(a)` is within a factor `2` of `g(φ p) = g_p`
   (`exists_ball_chart_good`): straight coordinate segments have Riemannian length at most
   `√2 ‖b - a‖_{g_p}` (`edist_extChartAt_symm_le`), so `h ∘ φ⁻¹` is `√2 L₀`-Lipschitz for the
   norm `‖·‖_{g_p}`. Mollification (`exists_contDiff_approx_lip`) gives smooth `G` with the same
   Lipschitz bound for its differential, `|G - h ∘ φ⁻¹| ≤ ε`, and then
   `|d(G ∘ φ)_y w| ≤ √2 L₀ ‖Dφ w‖_{g_p} ≤ 2 L₀ ‖w‖_y`.
2. *Gluing* (`glue_bound`). With a smooth partition of unity `ψ_j` subordinate to the cover by
   `{d < 1.1 r}` (local function `1`), `{d > 1.9 r}` (local function `0`), and finitely many such
   chart pieces covering the compact annulus `{1.1 r ≤ d ≤ 1.9 r}` inside `{r < d < 2r}`, put
   `f = Σ ψ_j g_j`. Since `Σ_j dψ_j = 0`, `df = Σ ψ_j dg_j + Σ (g_j - h) dψ_j`, so
   `|df| ≤ 2 L₀ + Σ ε_j sup|dψ_j| ≤ 5/(2r) + 1/r` after choosing the `ε_j` *after* the partition.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- Instance shortcuts for nested continuous-linear-map spaces (as in `Geometry/Christoffel`).
local instance instNACGBilinCut : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinCut : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### The Riemannian norm at `p`, read on the model space -/

/-- The Riemannian norm `‖v‖_{g_p}` of `v ∈ T_pM = E`, as a function on `E`. -/
def cutNorm (p : M) (v : E) : ℝ := @norm (TangentSpace 𝓘(ℝ, E) p) _ v

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma cutNorm_nonneg (p : M) (v : E) : 0 ≤ cutNorm p v := @norm_nonneg (TangentSpace 𝓘(ℝ, E) p) _ v

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma cutNorm_smul (p : M) (t : ℝ) (v : E) : cutNorm p (t • v) = |t| * cutNorm p v := by
  have h := @norm_smul ℝ (TangentSpace 𝓘(ℝ, E) p) _ _ _ _ t v
  rw [Real.norm_eq_abs] at h
  exact h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma cutNorm_sub_comm (p : M) (a b : E) : cutNorm p (a - b) = cutNorm p (b - a) :=
  @norm_sub_rev (TangentSpace 𝓘(ℝ, E) p) _ a b

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The Riemannian norm of `T_pM` is dominated by a multiple of the model norm. -/
lemma exists_tnorm_le (p : M) : ∃ K > (0 : ℝ), ∀ v : E, cutNorm p v ≤ K * ‖v‖ := by
  set c : E →L[ℝ] TangentSpace 𝓘(ℝ, E) p :=
    ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm : E →L[ℝ] TangentSpace 𝓘(ℝ, E) p)
  refine ⟨‖c‖ + 1, by positivity, fun v ↦ ?_⟩
  have h := c.le_opNorm v
  have h2 : ‖c v‖ = cutNorm p v := rfl
  rw [h2] at h
  nlinarith [norm_nonneg v]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma cutNorm_sq_eq (p : M) (v : E) :
    cutNorm p v ^ 2 = chartMetric p (extChartAt 𝓘(ℝ, E) p p) v v :=
  (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) p) _ _ v).symm.trans
    (inner_eq_chartMetric_self p v v)

/-! ### Chart balls on which the metric is comparable to `g_p` -/

/-- Around `φ_p(p)` there is a coordinate ball inside the chart target, mapped into a given
neighbourhood `U` of `p`, on which `½ g_p ≤ g ≤ 2 g_p` (quadratic forms). -/
theorem exists_ball_chart_good (p : M) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ ρ > (0 : ℝ), ball (extChartAt 𝓘(ℝ, E) p p) ρ ⊆ (extChartAt 𝓘(ℝ, E) p).target ∧
      (∀ a ∈ ball (extChartAt 𝓘(ℝ, E) p p) ρ, (extChartAt 𝓘(ℝ, E) p).symm a ∈ U) ∧
      ∀ a ∈ ball (extChartAt 𝓘(ℝ, E) p p) ρ, ∀ v : E,
        chartMetric p a v v ≤ 2 * cutNorm p v ^ 2 ∧ cutNorm p v ^ 2 ≤ 2 * chartMetric p a v v := by
  obtain ⟨K, hK, hKX⟩ := exists_norm_le_norm_tangentSpace (E := E) p
  set φ := extChartAt 𝓘(ℝ, E) p with hφ
  set c := φ p with hc
  have hG : ContinuousAt (chartMetric (E := E) p) c :=
    (contDiffAt_chartMetric (mem_extChartAt_target p)).continuousAt
  have h1 : φ.target ∈ 𝓝 c := (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  have h2 : φ.symm ⁻¹' U ∈ 𝓝 c := by
    refine (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) p).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  have hK2 : 0 < 1 / (2 * K ^ 2) := by positivity
  have h3 : chartMetric (E := E) p ⁻¹' ball (chartMetric p c) (1 / (2 * K ^ 2)) ∈ 𝓝 c :=
    hG.preimage_mem_nhds (ball_mem_nhds _ hK2)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 (inter_mem h2 h3))
  refine ⟨ρ, hρ, fun a ha ↦ (hball ha).1, fun a ha ↦ (hball ha).2.1, fun a ha v ↦ ?_⟩
  have hd : dist (chartMetric p a) (chartMetric p c) < 1 / (2 * K ^ 2) := (hball ha).2.2
  rw [dist_eq_norm] at hd
  have hcv : chartMetric p c v v = cutNorm p v ^ 2 := (cutNorm_sq_eq p v).symm
  have hv : ‖v‖ ≤ K * cutNorm p v := hKX v
  have hdiff : |chartMetric p a v v - chartMetric p c v v| ≤
      ‖chartMetric p a - chartMetric p c‖ * ‖v‖ * ‖v‖ := by
    have := (chartMetric p a - chartMetric p c).le_opNorm₂ v v
    rwa [Real.norm_eq_abs, sub_apply, sub_apply] at this
  have hv2 : ‖v‖ * ‖v‖ ≤ K ^ 2 * cutNorm p v ^ 2 := by
    have := mul_le_mul hv hv (norm_nonneg v) (mul_nonneg hK.le (cutNorm_nonneg p v))
    nlinarith
  have hb : ‖chartMetric p a - chartMetric p c‖ * ‖v‖ * ‖v‖ ≤ cutNorm p v ^ 2 / 2 := by
    calc ‖chartMetric p a - chartMetric p c‖ * ‖v‖ * ‖v‖
        = ‖chartMetric p a - chartMetric p c‖ * (‖v‖ * ‖v‖) := by ring
      _ ≤ 1 / (2 * K ^ 2) * (K ^ 2 * cutNorm p v ^ 2) :=
          mul_le_mul hd.le hv2 (by positivity) (by positivity)
      _ = cutNorm p v ^ 2 / 2 := by field_simp
  rw [abs_le, hcv] at hdiff
  have ht := sq_nonneg (cutNorm p v)
  constructor <;> nlinarith [hdiff.1, hdiff.2]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The derivative of `φ⁻¹` is the coordinate frame (general model space). -/
theorem mfderiv_extChartAt_symm_eq_chartFrame' {x₀ : M} {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y : E →L[ℝ] E) =
      chartFrame (E := E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) := by
  have hz : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  have h := mfderivWithin_extChartAt_symm_eq_chartFrame (E := E) (x₀ := x₀) hz
  rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hy] at h
  rw [← h, ← mfderivWithin_univ]
  congr 1
  simp

/-! ### Lengths of coordinate segments -/

variable [IsRiemannianManifold 𝓘(ℝ, E) M]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- On a coordinate ball where `g ≤ 2 g_p`, the distance between two points is at most
`√2 ‖b - a‖_{g_p}` (length of the coordinate segment). -/
theorem edist_extChartAt_symm_le {p : M} {c : E} {ρ : ℝ}
    (hsub : ball c ρ ⊆ (extChartAt 𝓘(ℝ, E) p).target)
    (hmet : ∀ a ∈ ball c ρ, ∀ v : E, chartMetric p a v v ≤ 2 * cutNorm p v ^ 2)
    {a b : E} (ha : a ∈ ball c ρ) (hb : b ∈ ball c ρ) :
    edist ((extChartAt 𝓘(ℝ, E) p).symm a) ((extChartAt 𝓘(ℝ, E) p).symm b) ≤
      ENNReal.ofReal (√2 * cutNorm p (b - a)) := by
  set φ := extChartAt 𝓘(ℝ, E) p with hφ
  set ℓ : ℝ → E := fun t ↦ a + t • (b - a) with hℓdef
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t ∈ ball c ρ := fun t ht ↦ by
    have := (convex_ball c ρ) ha hb (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
    convert this using 1
    simp only [hℓdef, smul_sub, sub_smul, one_smul]
    abel
  set γ : ℝ → M := fun t ↦ φ.symm (ℓ t) with hγdef
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφs : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm (ℓ t) := fun t ht ↦
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hsub (hseg t ht)))
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ t := fun t ht ↦
    (hφs t ht).comp t hℓ.contMDiff.contMDiffAt
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  have h0 : γ 0 = φ.symm a := by simp [hγdef, hℓdef]
  have h1 : γ 1 = φ.symm b := by simp [hγdef, hℓdef]
  refine (riemannianEDist_le_pathELength
    (fun t ht ↦ ((hγ t ht).of_le (by simp)).contMDiffWithinAt) h0 h1 zero_le_one).trans ?_
  have hL : 0 ≤ √2 * cutNorm p (b - a) := mul_nonneg (Real.sqrt_nonneg _) (cutNorm_nonneg _ _)
  refine (pathELength_le_of_norm_le hL fun t ht ↦ ?_).trans (by rw [sub_zero, mul_one])
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hdℓ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) ℓ t ((1 : ℝ →L[ℝ] ℝ).smulRight (b - a)) := by
    have := (((hasDerivAt_id t).smul_const (b - a)).const_add a)
    simp only [one_smul] at this
    exact this.hasFDerivAt.hasMFDerivAt
  have hγd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ t
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (ℓ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (b - a))) :=
    ((hφs t ht').mdifferentiableAt (by simp)).hasMFDerivAt.comp t hdℓ
  have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (ℓ t) (b - a) := by
    rw [hγd.mfderiv]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (ℓ t) ((1 : ℝ) • (b - a)) = _
    rw [one_smul]
  rw [hcomp, mfderiv_extChartAt_symm_eq_chartFrame' (hsub (hseg t ht'))]
  set X := chartFrame (E := E) p (φ.symm (ℓ t)) (b - a)
  have hX : @norm (TangentSpace 𝓘(ℝ, E) (φ.symm (ℓ t))) _ X ^ 2 =
      chartMetric p (ℓ t) (b - a) (b - a) :=
    (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) (φ.symm (ℓ t))) _ _ X).symm.trans
      (chartMetric_apply p (ℓ t) (b - a) (b - a)).symm
  have hle := hmet _ (hseg t ht') (b - a)
  rw [← hX] at hle
  have hsq : (√2 * cutNorm p (b - a)) ^ 2 = 2 * cutNorm p (b - a) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [← hsq] at hle
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hL two_ne_zero).mp hle

/-! ### Differentials read in a chart -/

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
theorem mvfderiv_comp_extChartAt_apply {p y : M} (hy : y ∈ (chartAt E p).source) {G : E → ℝ}
    (hG : DifferentiableAt ℝ G (extChartAt 𝓘(ℝ, E) p y)) (w : TangentSpace 𝓘(ℝ, E) y) :
    mvfderiv 𝓘(ℝ, E) (G ∘ extChartAt 𝓘(ℝ, E) p) y w =
      fderiv ℝ G (extChartAt 𝓘(ℝ, E) p y) (tangentCoordChange 𝓘(ℝ, E) y p y w) := by
  rw [mvfderiv_comp_apply y hG.mdifferentiableAt (mdifferentiableAt_extChartAt hy),
    (hasMFDerivAt_extChartAt hy).mfderiv, mfderiv_chartAt_eq_tangentCoordChange hy,
    mvfderiv_eq_fderiv]
  rfl

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- A pointwise bound on the differential bounds the gradient. -/
theorem norm_rgrad_le_of_forall {f : M → ℝ} {y : M} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : TangentSpace 𝓘(ℝ, E) y, |mvfderiv 𝓘(ℝ, E) f y w| ≤ C * ‖w‖) :
    ‖rgrad (E := E) f y‖ ≤ C := by
  rw [rgrad, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ hC fun w ↦ by rw [Real.norm_eq_abs]; exact h w

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
theorem abs_mvfderiv_le_norm_rgrad (f : M → ℝ) (y : M) (w : TangentSpace 𝓘(ℝ, E) y) :
    |mvfderiv 𝓘(ℝ, E) f y w| ≤ ‖rgrad (E := E) f y‖ * ‖w‖ := by
  rw [← inner_rgrad]
  exact abs_real_inner_le_norm _ _

/-! ### Local smoothing -/

/-- **Local smoothing of a Lipschitz function.** Near `p` (inside a given neighbourhood `U`),
a continuous `L₀`-Lipschitz `h : M → [0,1]` is approximated to any precision `ε` by functions
smooth near `p`, with values in `[0,1]` and differential bounded by `2 L₀`. -/
theorem exists_local_smoothing (p : M) {U : Set M} (hU : U ∈ 𝓝 p) {h : M → ℝ} {L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hhc : Continuous h) (h01 : ∀ y, h y ∈ Icc (0 : ℝ) 1)
    (hlip : ∀ y z, edist y z ≠ ⊤ → |h y - h z| ≤ L₀ * (edist y z).toReal) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ W ⊆ (chartAt E p).source ∧
      ∀ ε > (0 : ℝ), ∃ g : M → ℝ, (∀ y ∈ W, CMDiffAt ∞ g y) ∧ ∀ y ∈ W,
        g y ∈ Icc (0 : ℝ) 1 ∧ |g y - h y| ≤ ε ∧
          ∀ w : TangentSpace 𝓘(ℝ, E) y, |mvfderiv 𝓘(ℝ, E) g y w| ≤ 2 * L₀ * ‖w‖ := by
  obtain ⟨ρ, hρ, hsub, hU', hmet⟩ := exists_ball_chart_good (E := E) p hU
  set φ := extChartAt 𝓘(ℝ, E) p with hφ
  set c := φ p with hc
  set W : Set M := (chartAt E p).source ∩ φ ⁻¹' ball c (ρ / 2) with hW
  have hWo : IsOpen W := by
    have := (continuousOn_extChartAt (I := 𝓘(ℝ, E)) p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) (isOpen_ball (x := c) (ε := ρ / 2))
    rwa [extChartAt_source] at this
  have hball2 : ball c (ρ / 2) ⊆ ball c ρ := ball_subset_ball (by linarith)
  refine ⟨W, hWo, ⟨mem_chart_source E p, mem_ball_self (by linarith)⟩, fun y hy ↦ ?_,
    inter_subset_left, fun ε hε ↦ ?_⟩
  · have hy' : y ∈ φ.source := by rw [extChartAt_source]; exact hy.1
    have := hU' (φ y) (hball2 hy.2)
    rwa [φ.left_inv hy'] at this
  obtain ⟨K, hK, hKv⟩ := exists_tnorm_le (E := E) p
  set F : E → ℝ := h ∘ φ.symm with hF
  have hFc : ContinuousOn F (ball c ρ) :=
    hhc.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hsub)
  have hF01 : ∀ a ∈ ball c ρ, F a ∈ Icc (0 : ℝ) 1 := fun a _ ↦ h01 _
  have hFlip : ∀ a ∈ ball c ρ, ∀ b ∈ ball c ρ,
      |F a - F b| ≤ (√2 * L₀) * cutNorm p (a - b) := by
    intro a ha b hb
    have hd := edist_extChartAt_symm_le hsub (fun a ha v ↦ (hmet a ha v).1) ha hb
    have hfin : edist (φ.symm a) (φ.symm b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
    have hd' := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (Real.sqrt_nonneg _) (cutNorm_nonneg _ _)) hd
    calc |F a - F b| ≤ L₀ * (edist (φ.symm a) (φ.symm b)).toReal := hlip _ _ hfin
      _ ≤ L₀ * (√2 * cutNorm p (b - a)) := mul_le_mul_of_nonneg_left hd' hL₀
      _ = (√2 * L₀) * cutNorm p (a - b) := by rw [cutNorm_sub_comm]; ring
  obtain ⟨G, hGs, hG⟩ := exists_contDiff_approx_lip (cutNorm p) (cutNorm_nonneg p) (cutNorm_smul p)
    hKv hρ (mul_nonneg (Real.sqrt_nonneg _) hL₀) hε hFc hF01 hFlip
  refine ⟨G ∘ φ, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact hGs.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy.1)
  have hy' : y ∈ φ.source := by rw [extChartAt_source]; exact hy.1
  obtain ⟨h1, h2, h3⟩ := hG (φ y) hy.2
  have hFy : F (φ y) = h y := by simp only [hF, Function.comp_apply, φ.left_inv hy']
  refine ⟨h1, by rw [Function.comp_apply, ← hFy]; exact h2, fun w ↦ ?_⟩
  rw [mvfderiv_comp_extChartAt_apply hy.1 ((hGs.differentiable (by simp)) _)]
  set X := tangentCoordChange 𝓘(ℝ, E) y p y w
  have hX := h3 X
  have hnorm : cutNorm p X ^ 2 ≤ 2 * @norm (TangentSpace 𝓘(ℝ, E) y) _ w ^ 2 := by
    have hm := (hmet (φ y) (hball2 hy.2) X).2
    have hi : @inner ℝ (TangentSpace 𝓘(ℝ, E) y) _ w w = chartMetric p (φ y) X X :=
      inner_eq_chartMetric hy.1 w w
    rw [← hi, @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) y)] at hm
    exact hm
  have hnorm' : cutNorm p X ≤ √2 * ‖w‖ := by
    have hsq : (√2 * ‖w‖) ^ 2 = 2 * ‖w‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    refine (pow_le_pow_iff_left₀ (cutNorm_nonneg _ _) (by positivity) two_ne_zero).mp ?_
    rw [hsq]; exact hnorm
  calc |fderiv ℝ G (φ y) X| ≤ √2 * L₀ * cutNorm p X := hX
    _ ≤ √2 * L₀ * (√2 * ‖w‖) := mul_le_mul_of_nonneg_left hnorm' (by positivity)
    _ = 2 * L₀ * ‖w‖ := by
        have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        linear_combination L₀ * ‖w‖ * this

/-! ### Gluing -/

omit [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma mvfderiv_eq_zero_of_notMem_tsupport {f : M → ℝ} {y : M} (hy : y ∉ tsupport f) :
    mvfderiv 𝓘(ℝ, E) f y = 0 := by
  ext v
  rw [mvfderiv_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy) v, mvfderiv_zero]

omit [IsRiemannianManifold 𝓘(ℝ, E) M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Gluing local approximations with a partition of unity.** -/
theorem glue_bound {ι : Type*} [Fintype ι] (ψ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ)
    {U : ι → Set M} (hψU : ψ.IsSubordinate U) {g : ι → M → ℝ}
    (hg : ∀ j, ∀ y ∈ U j, CMDiffAt ∞ (g j) y) {h : M → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) {c : ι → ℝ}
    (hc : ∀ j, 0 ≤ c j)
    (hgrad : ∀ j, ∀ y ∈ U j, ∀ w : TangentSpace 𝓘(ℝ, E) y,
      |mvfderiv 𝓘(ℝ, E) (g j) y w| ≤ Λ * ‖w‖)
    (hcomb : ∀ j, ∀ y ∈ U j, ∀ w : TangentSpace 𝓘(ℝ, E) y,
      |g j y - h y| * |mvfderiv 𝓘(ℝ, E) (ψ j) y w| ≤ c j * ‖w‖) :
    CMDiff ∞ (fun y ↦ ∑ j, ψ j y * g j y) ∧
      ∀ y (w : TangentSpace 𝓘(ℝ, E) y),
        |mvfderiv 𝓘(ℝ, E) (fun y ↦ ∑ j, ψ j y * g j y) y w| ≤ (Λ + ∑ j, c j) * ‖w‖ := by
  have hterm : ∀ j, CMDiff ∞ (fun y ↦ ψ j y * g j y) := fun j ↦ by
    have := ψ.contMDiff_smul (g := g j) (i := j) fun y hy ↦ hg j y (hψU j hy)
    simpa only [smul_eq_mul] using this
  have hsmooth : CMDiff ∞ (fun y ↦ ∑ j, ψ j y * g j y) := fun y ↦
    contMDiffAt_finsetSum fun j _ ↦ hterm j y
  refine ⟨hsmooth, fun y w ↦ ?_⟩
  have hψd : ∀ j, MDiffAt (ψ j) y := fun j ↦ (ψ j).contMDiff.mdifferentiableAt (by simp)
  -- the derivative of each term
  have hD : ∀ j, mvfderiv 𝓘(ℝ, E) (fun y ↦ ψ j y * g j y) y w =
      ψ j y * mvfderiv 𝓘(ℝ, E) (g j) y w + g j y * mvfderiv 𝓘(ℝ, E) (ψ j) y w := by
    intro j
    by_cases hy : y ∈ tsupport (ψ j)
    · have hgd : MDiffAt (g j) y := (hg j y (hψU j hy)).mdifferentiableAt (by simp)
      have := mvfderiv_mul (I := 𝓘(ℝ, E)) (hψd j) hgd
      have h' : (fun y ↦ ψ j y * g j y) = (⇑(ψ j) * g j) := rfl
      rw [h', this]
      simp only [add_apply, smul_apply, smul_eq_mul]
    · have h0 : ψ j y = 0 := image_eq_zero_of_notMem_tsupport hy
      have h1 : (fun y ↦ ψ j y * g j y) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
        simp [hz]
      rw [mvfderiv_congr_of_eventuallyEq h1 w, mvfderiv_const, h0,
        mvfderiv_eq_zero_of_notMem_tsupport hy]
      simp
  -- `Σ_j dψ_j = 0`
  have hsum1 : (fun y ↦ ∑ j, ψ j y) = fun _ ↦ (1 : ℝ) := by
    funext z
    have := ψ.sum_eq_one (mem_univ z)
    rwa [finsum_eq_sum_of_fintype] at this
  have hdsum : ∑ j, mvfderiv 𝓘(ℝ, E) (ψ j) y w = 0 := by
    have := mvfderiv_finset_sum (E := E) Finset.univ (g := fun j ↦ ⇑(ψ j)) (x := y)
      fun j _ ↦ hψd j
    rw [hsum1, mvfderiv_const] at this
    have h2 := congrArg (fun L ↦ L w) this
    simp only [zero_apply, sum_apply] at h2
    exact h2.symm
  have hmain : mvfderiv 𝓘(ℝ, E) (fun y ↦ ∑ j, ψ j y * g j y) y w =
      ∑ j, (ψ j y * mvfderiv 𝓘(ℝ, E) (g j) y w +
        (g j y - h y) * mvfderiv 𝓘(ℝ, E) (ψ j) y w) := by
    have := mvfderiv_finset_sum (E := E) Finset.univ (g := fun j y ↦ ψ j y * g j y) (x := y)
      fun j _ ↦ (hterm j y).mdifferentiableAt (by simp)
    rw [this, sum_apply, Finset.sum_congr rfl fun j _ ↦ hD j]
    simp_rw [sub_mul]
    have e : ∑ j, (ψ j y * mvfderiv 𝓘(ℝ, E) (g j) y w +
        (g j y * mvfderiv 𝓘(ℝ, E) (ψ j) y w - h y * mvfderiv 𝓘(ℝ, E) (ψ j) y w)) =
        ∑ j, (ψ j y * mvfderiv 𝓘(ℝ, E) (g j) y w + g j y * mvfderiv 𝓘(ℝ, E) (ψ j) y w) -
          h y * ∑ j, mvfderiv 𝓘(ℝ, E) (ψ j) y w := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [e, hdsum, mul_zero, sub_zero]
  rw [hmain]
  have hw := norm_nonneg w
  have hb1 : ∀ j, |ψ j y * mvfderiv 𝓘(ℝ, E) (g j) y w| ≤ ψ j y * (Λ * ‖w‖) := by
    intro j
    rw [abs_mul, abs_of_nonneg (ψ.nonneg j y)]
    by_cases h0 : ψ j y = 0
    · rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (hgrad j y (hψU j (subset_tsupport _ h0)) w) (ψ.nonneg j y)
  have hb2 : ∀ j, |(g j y - h y) * mvfderiv 𝓘(ℝ, E) (ψ j) y w| ≤ c j * ‖w‖ := by
    intro j
    rw [abs_mul]
    by_cases hy : y ∈ tsupport (ψ j)
    · exact hcomb j y (hψU j hy) w
    · rw [mvfderiv_eq_zero_of_notMem_tsupport hy]
      simp only [zero_apply, abs_zero, mul_zero]
      exact mul_nonneg (hc j) hw
  calc |∑ j, (ψ j y * mvfderiv 𝓘(ℝ, E) (g j) y w + (g j y - h y) * mvfderiv 𝓘(ℝ, E) (ψ j) y w)|
      ≤ ∑ j, (ψ j y * (Λ * ‖w‖) + c j * ‖w‖) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
          (abs_add_le _ _).trans (add_le_add (hb1 j) (hb2 j)))
    _ = (∑ j, ψ j y) * (Λ * ‖w‖) + (∑ j, c j) * ‖w‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ = (Λ + ∑ j, c j) * ‖w‖ := by
        rw [show (∑ j, ψ j y) = 1 from congrFun hsum1 y]
        ring

/-! ### Bounds for compactly supported smooth functions -/

omit [IsRiemannianManifold 𝓘(ℝ, E) M] in
/-- A `C²` function with compact support has a bounded differential. -/
theorem exists_bound_mvfderiv {f : M → ℝ} (hf : CMDiff 2 f) (hfc : HasCompactSupport f) :
    ∃ B ≥ (0 : ℝ), ∀ y (w : TangentSpace 𝓘(ℝ, E) y), |mvfderiv 𝓘(ℝ, E) f y w| ≤ B * ‖w‖ := by
  have hgr := contMDiff_rgrad (E := E) hf
  have hS : Continuous fun y ↦ ⟪rgrad (E := E) f y, rgrad (E := E) f y⟫ :=
    continuous_iff_continuousAt.2 fun y ↦ (contMDiffAt_inner_two (hgr y) (hgr y)).continuousAt
  have hN : Continuous fun y ↦ ‖rgrad (E := E) f y‖ := by
    have : (fun y ↦ ‖rgrad (E := E) f y‖) = fun y ↦ √⟪rgrad (E := E) f y, rgrad (E := E) f y⟫ := by
      funext y; exact norm_eq_sqrt_real_inner _
    rw [this]; exact hS.sqrt
  have hNc : HasCompactSupport fun y ↦ ‖rgrad (E := E) f y‖ := by
    refine hfc.mono' fun y hy ↦ ?_
    by_contra hy'
    apply hy
    simp only
    rw [show rgrad (E := E) f y = 0 from ?_, norm_zero]
    rw [rgrad, mvfderiv_eq_zero_of_notMem_tsupport hy', map_zero]
  obtain ⟨B, hB⟩ := hN.bounded_above_of_compact_support hNc
  refine ⟨max B 0, le_max_right _ _, fun y w ↦ ?_⟩
  refine (abs_mvfderiv_le_norm_rgrad f y w).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have := hB y
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
  exact this.trans (le_max_left _ _)

/-! ### The cutoff function -/

lemma abs_clamp_sub_le (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  calc |min 1 (max 0 a) - min 1 (max 0 b)| ≤ max |1 - 1| |max 0 a - max 0 b| :=
        abs_min_sub_min_le_max _ _ _ _
    _ = |max 0 a - max 0 b| := by simp
    _ ≤ |a - b| := by rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs _ _ _

/-- **Smooth cutoff functions.** On a connected, complete Riemannian manifold
modelled on a finite-dimensional space, for every `x` and `r > 0` there is a `C^∞` function
`f : M → [0,1]` with `f = 1` on `B̄_r(x)`, `tsupport f ⊆ B_{2r}(x)`, compact support and
`‖∇f‖ ≤ 4/r`. -/
theorem exists_smooth_cutoff [ConnectedSpace M] [CompleteSpace M] (x : M) {r : ℝ} (hr : 0 < r) :
    ∃ f : M → ℝ, CMDiff ∞ f ∧ (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ closedEBall x (ENNReal.ofReal r), f y = 1) ∧
      tsupport f ⊆ eball x (ENNReal.ofReal (2 * r)) ∧ HasCompactSupport f ∧
      ∀ y, ‖rgrad (E := E) f y‖ ≤ 4 / r := by
  classical
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  haveI : SigmaCompactSpace M := sigmaCompactSpace_of_connected M
  -- the distance from `x`
  set d : M → ℝ := fun y ↦ (edist x y).toReal with hd
  have hfin : ∀ y z : M, edist y z ≠ ⊤ := edist_ne_top_of_connectedSpace
  have hdc : Continuous d := ENNReal.continuousOn_toReal.comp_continuous
    (continuous_const.edist continuous_id) fun y ↦ hfin x y
  have htri : ∀ a b c : M, (edist a b).toReal ≤ (edist a c).toReal + (edist c b).toReal :=
    fun a b c ↦ by
      rw [← ENNReal.toReal_add (hfin a c) (hfin c b)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin a c, hfin c b⟩) (edist_triangle a c b)
  have hdlip : ∀ y z, |d y - d z| ≤ (edist y z).toReal := by
    intro y z
    have h1 := htri x y z
    have h2 := htri x z y
    rw [edist_comm z y] at h1
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hmemC : ∀ y (s : ℝ), 0 ≤ s → (y ∈ closedEBall x (ENNReal.ofReal s) ↔ d y ≤ s) :=
    fun y s hs ↦ by
      rw [mem_closedEBall, edist_comm, ENNReal.le_ofReal_iff_toReal_le (hfin x y) hs]
  have hmemB : ∀ y (s : ℝ), y ∈ eball x (ENNReal.ofReal s) ↔ d y < s := fun y s ↦ by
    rw [mem_eball, edist_comm, ENNReal.lt_ofReal_iff_toReal_lt (hfin x y)]
  -- the Lipschitz profile
  set L₀ : ℝ := 5 / (4 * r) with hL₀def
  have hL₀ : 0 ≤ L₀ := by positivity
  set h : M → ℝ := fun y ↦ min 1 (max 0 ((19 * r - 10 * d y) / (8 * r))) with hhdef
  have hhc : Continuous h := continuous_const.min (continuous_const.max
    ((continuous_const.sub (continuous_const.mul hdc)).div_const _))
  have h01 : ∀ y, h y ∈ Icc (0 : ℝ) 1 := fun y ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hlip : ∀ y z, edist y z ≠ ⊤ → |h y - h z| ≤ L₀ * (edist y z).toReal := by
    intro y z _
    refine (abs_clamp_sub_le _ _).trans ?_
    have e : (19 * r - 10 * d y) / (8 * r) - (19 * r - 10 * d z) / (8 * r) =
        -(L₀ * (d y - d z)) := by rw [hL₀def]; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg hL₀]
    exact mul_le_mul_of_nonneg_left (hdlip y z) hL₀
  have hh1 : ∀ y, d y < 11 / 10 * r → h y = 1 := fun y hy ↦ by
    refine min_eq_left ?_
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (by positivity)]; linarith
  have hh0 : ∀ y, 19 / 10 * r < d y → h y = 0 := fun y hy ↦ by
    have : (19 * r - 10 * d y) / (8 * r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp only [hhdef, max_eq_left this, min_eq_right zero_le_one]
  -- the sets of the cover
  set UA : Set M := {y | d y < 11 / 10 * r}
  set Ui : Set M := {y | 19 / 10 * r < d y}
  set Ann : Set M := {y | r < d y ∧ d y < 2 * r}
  set Kc : Set M := {y | 11 / 10 * r ≤ d y ∧ d y ≤ 19 / 10 * r}
  have hUAo : IsOpen UA := isOpen_lt hdc continuous_const
  have hUio : IsOpen Ui := isOpen_lt continuous_const hdc
  have hAnno : IsOpen Ann := (isOpen_lt continuous_const hdc).inter (isOpen_lt hdc continuous_const)
  have hK2 : IsCompact (closedEBall x (ENNReal.ofReal (2 * r))) :=
    isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, E) x ENNReal.ofReal_ne_top
  have hsub2 : ∀ y, d y < 2 * r → y ∈ closedEBall x (ENNReal.ofReal (2 * r)) := fun y hy ↦
    (hmemC y _ (by positivity)).2 hy.le
  have hKc : IsCompact Kc := hK2.of_isClosed_subset
    ((isClosed_le continuous_const hdc).inter (isClosed_le hdc continuous_const))
    fun y hy ↦ hsub2 y (by linarith [hy.2])
  -- local pieces
  have hloc : ∀ p ∈ Kc, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ Ann ∧ W ⊆ (chartAt E p).source ∧
      ∀ ε > (0 : ℝ), ∃ g : M → ℝ, (∀ y ∈ W, CMDiffAt ∞ g y) ∧ ∀ y ∈ W,
        g y ∈ Icc (0 : ℝ) 1 ∧ |g y - h y| ≤ ε ∧
          ∀ w : TangentSpace 𝓘(ℝ, E) y, |mvfderiv 𝓘(ℝ, E) g y w| ≤ 2 * L₀ * ‖w‖ :=
    fun p hp ↦ exists_local_smoothing p (hAnno.mem_nhds ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      hL₀ hhc h01 hlip
  choose W hWo hpW hWA hWs hWg using hloc
  obtain ⟨t, ht⟩ := hKc.elim_nhds_subcover' W fun p hp ↦ (hWo p hp).mem_nhds (hpW p hp)
  -- the index set and the cover
  let U : Option (Option t) → Set M := fun j ↦ match j with
    | none => UA
    | some none => Ui
    | some (some i) => W i.1.1 i.1.2
  have hUo : ∀ j, IsOpen (U j) := by
    rintro (_ | _ | i)
    exacts [hUAo, hUio, hWo _ _]
  have hcover : univ ⊆ ⋃ j, U j := by
    intro y _
    by_cases h1 : d y < 11 / 10 * r
    · exact mem_iUnion.2 ⟨none, h1⟩
    by_cases h2 : 19 / 10 * r < d y
    · exact mem_iUnion.2 ⟨some none, h2⟩
    have hyK : y ∈ Kc := ⟨not_lt.1 h1, not_lt.1 h2⟩
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (ht hyK)
    exact mem_iUnion.2 ⟨some (some ⟨q, hq⟩), hyq⟩
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, E)) isClosed_univ U hUo
    hcover
  -- bounds for the differentials of the partition functions of the chart pieces
  have hWsub : ∀ i : t, W i.1.1 i.1.2 ⊆ closedEBall x (ENNReal.ofReal (2 * r)) := fun i y hy ↦
    hsub2 y (hWA _ _ hy).2
  have hBex : ∀ i : t, ∃ B ≥ (0 : ℝ), ∀ y (w : TangentSpace 𝓘(ℝ, E) y),
      |mvfderiv 𝓘(ℝ, E) (ψ (some (some i))) y w| ≤ B * ‖w‖ := fun i ↦
    exists_bound_mvfderiv ((ψ (some (some i))).contMDiff.of_le (by simp))
      (hK2.of_isClosed_subset (isClosed_tsupport _) ((hψ (some (some i))).trans (hWsub i)))
  choose B hB0 hB using hBex
  set N : ℝ := (Fintype.card t : ℝ) + 1 with hN
  have hNpos : 0 < N := by positivity
  set ε : t → ℝ := fun i ↦ 1 / (r * N * (B i + 1)) with hεdef
  have hε : ∀ i, 0 < ε i := fun i ↦ by have := hB0 i; positivity
  have hgex := fun i : t ↦ hWg i.1.1 i.1.2 (ε i) (hε i)
  choose g hgs hgp using hgex
  let G : Option (Option t) → M → ℝ := fun j ↦ match j with
    | none => fun _ ↦ 1
    | some none => fun _ ↦ 0
    | some (some i) => g i
  let c : Option (Option t) → ℝ := fun j ↦ match j with
    | none => 0
    | some none => 0
    | some (some i) => ε i * B i
  have hc : ∀ j, 0 ≤ c j := by
    rintro (_ | _ | i)
    exacts [le_rfl, le_rfl, mul_nonneg (hε i).le (hB0 i)]
  have hGs : ∀ j, ∀ y ∈ U j, CMDiffAt ∞ (G j) y := by
    rintro (_ | _ | i) y hy
    exacts [contMDiffAt_const, contMDiffAt_const, hgs i y hy]
  have hGgrad : ∀ j, ∀ y ∈ U j, ∀ w : TangentSpace 𝓘(ℝ, E) y,
      |mvfderiv 𝓘(ℝ, E) (G j) y w| ≤ 2 * L₀ * ‖w‖ := by
    rintro (_ | _ | i) y hy w
    · simp only [G, mvfderiv_const, zero_apply, abs_zero]; positivity
    · simp only [G, mvfderiv_const, zero_apply, abs_zero]; positivity
    · exact ((hgp i y hy).2.2 w)
  have hcomb : ∀ j, ∀ y ∈ U j, ∀ w : TangentSpace 𝓘(ℝ, E) y,
      |G j y - h y| * |mvfderiv 𝓘(ℝ, E) (ψ j) y w| ≤ c j * ‖w‖ := by
    rintro (_ | _ | i) y hy w
    · simp only [G, c, hh1 y hy, sub_self, abs_zero, zero_mul, le_refl]
    · simp only [G, c, hh0 y hy, sub_self, abs_zero, zero_mul, le_refl]
    · simp only [G, c]
      rw [mul_assoc]
      exact mul_le_mul (hgp i y hy).2.1 (hB i y w) (abs_nonneg _) (hε i).le
  obtain ⟨hFs, hFd⟩ := glue_bound ψ hψ hGs (by positivity : (0 : ℝ) ≤ 2 * L₀) hc hGgrad hcomb
  set F : M → ℝ := fun y ↦ ∑ j, ψ j y * G j y with hF
  -- basic facts on the partition
  have hsum1 : ∀ y, ∑ j, ψ j y = 1 := fun y ↦ by
    have := ψ.sum_eq_one (mem_univ y)
    rwa [finsum_eq_sum_of_fintype] at this
  have hψ0 : ∀ j y, y ∉ U j → ψ j y = 0 := fun j y hy ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hψ j h')
  have hGU : ∀ j, ∀ y ∈ U j, G j y ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _ | i) y hy
    exacts [⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, (hgp i y hy).1]
  have htsupp : tsupport F ⊆ eball x (ENNReal.ofReal (2 * r)) := by
    set T : Set M := tsupport (ψ none) ∪ ⋃ i : t, tsupport (ψ (some (some i))) with hT
    have hTc : IsClosed T := (isClosed_tsupport _).union (isClosed_iUnion_of_finite fun _ ↦ isClosed_tsupport _)
    have hsuppT : support F ⊆ T := by
      intro y hy
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      rcases j with _ | _ | i
      · exact Or.inl (subset_tsupport _ (left_ne_zero_of_mul hj))
      · simp [G] at hj
      · exact Or.inr (mem_iUnion.2 ⟨i, subset_tsupport _ (left_ne_zero_of_mul hj)⟩)
    refine (closure_minimal hsuppT hTc).trans fun y hy ↦ ?_
    rw [hmemB]
    rcases hy with hy | hy
    · have := hψ none hy
      simp only [U, UA, mem_setOf_eq] at this
      linarith
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact (hWA _ _ (hψ _ hi)).2
  refine ⟨F, hFs, fun y ↦ ?_, fun y hy ↦ ?_, htsupp, ?_, fun y ↦ ?_⟩
  · -- values in `[0,1]`
    have hterm : ∀ j, 0 ≤ ψ j y * G j y ∧ ψ j y * G j y ≤ ψ j y := fun j ↦ by
      by_cases h0 : ψ j y = 0
      · simp [h0]
      have hyU : y ∈ U j := hψ j (subset_tsupport _ h0)
      have hG := hGU j y hyU
      exact ⟨mul_nonneg (ψ.nonneg j y) hG.1, mul_le_of_le_one_right (ψ.nonneg j y) hG.2⟩
    refine ⟨Finset.sum_nonneg fun j _ ↦ (hterm j).1, ?_⟩
    calc F y ≤ ∑ j, ψ j y := Finset.sum_le_sum fun j _ ↦ (hterm j).2
      _ = 1 := hsum1 y
  · -- `f = 1` on `B̄_r(x)`
    have hdy : d y ≤ r := (hmemC y r hr.le).1 hy
    have hz : ∀ j, j ≠ none → ψ j y = 0 := by
      rintro (_ | _ | i) hj
      · exact absurd rfl hj
      · exact hψ0 _ y fun h' ↦ by simp only [U, Ui, mem_setOf_eq] at h'; linarith
      · exact hψ0 _ y fun h' ↦ by have := (hWA _ _ h').1; linarith
    have h1 := hsum1 y
    rw [Fintype.sum_option, Fintype.sum_option, hz (some none) (by simp),
      Finset.sum_eq_zero fun i _ ↦ hz (some (some i)) (by simp)] at h1
    simp only [add_zero] at h1
    have hsum0 : ∑ i : t, ψ (some (some i)) y * g i y = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hz (some (some i)) (by simp), zero_mul]
    simp only [hF, Fintype.sum_option, G, h1, hz (some none) (by simp), zero_mul, one_mul, hsum0,
      add_zero]
  · -- compact support
    exact hK2.of_isClosed_subset (isClosed_tsupport _) fun y hy ↦
      eball_subset_closedEBall (htsupp hy)
  · -- the gradient bound
    refine norm_rgrad_le_of_forall (by positivity) fun w ↦ (hFd y w).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hsumc : ∑ j, c j ≤ 1 / r := by
      rw [Fintype.sum_option, Fintype.sum_option]
      simp only [c, zero_add]
      calc ∑ i : t, ε i * B i ≤ ∑ _i : t, 1 / (r * N) := Finset.sum_le_sum fun i _ ↦ by
            simp only [hεdef]
            rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by have := hB0 i; positivity)
              (by positivity)]
            have := hB0 i
            nlinarith [mul_pos hr hNpos]
        _ = Fintype.card t / (r * N) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ 1 / r := by
            rw [div_le_div_iff₀ (by positivity) hr]
            nlinarith
    calc 2 * L₀ + ∑ j, c j ≤ 2 * L₀ + 1 / r := by linarith
      _ ≤ 4 / r := by
          rw [hL₀def]
          rw [show 2 * (5 / (4 * r)) + 1 / r = 7 / 2 / r by field_simp; ring]
          exact div_le_div_of_nonneg_right (by norm_num) hr.le

end IntermediateCurvature
