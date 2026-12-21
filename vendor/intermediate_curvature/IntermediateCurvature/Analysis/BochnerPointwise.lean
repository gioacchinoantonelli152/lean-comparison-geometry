module

public import IntermediateCurvature.Analysis.Bochner
public import IntermediateCurvature.Foundations.CurvatureAlgebraRiemann
public import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The pointwise Bochner formula for functions (P5)

For `f : M → ℝ` of class `C³` (`rlap_inner_rgrad_self`, global; `rlap_inner_rgrad_self_of_contMDiffAt`,
`C³` at the point only):

`Δ|∇f|² = 2 |Hess f|²_HS + 2 ⟪∇f, ∇Δf⟫ + 2 Ric(∇f, ∇f)`,

with `rlap`, `rgrad`, `rhess`, `hsNormSq` of `Analysis/{Gradient,Hessian}.lean` and the Ricci
curvature `(curvTensor x).ricci`. The proof applies the polarized vector-field identity
`ricci_eq_bochner` (A5) to `X = Y = ∇f`, using `∇|∇f|² = 2 Hess f(∇f)` (symmetry of the Hessian),
`div((Δf)∇f) = (Δf)² + ⟪∇Δf, ∇f⟫` and `tr(Hess f ∘ Hess f) = |Hess f|²_HS`.

Consequence used by Cheng–Yau (`rlap_inner_rgrad_self_ge`, Kato-free): with `n = dim M`,
`Δ|∇f|² ≥ (2/n) (Δf)² + 2 ⟪∇f, ∇Δf⟫ + 2 Ric(∇f, ∇f)`, from `(tr A)² ≤ n |A|²_HS`.

Local calculus (`T2Space M`): `exists_contMDiff_eventuallyEq` (a function `C^k` at `x` agrees near
`x` with a globally `C^k` function, by a smooth bump function), `contMDiff_rgrad_of_le`
(`f ∈ C^{k+1} ⇒ ∇f ∈ C^k`), its local form `contMDiffAt_rgrad`, and the germ congruences
`rgrad_congr`, `rdiv_congr`, `rlap_congr`, `rhess_congr`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField FiberBundle Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

/-! ### Linear algebra -/

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For a symmetric endomorphism, `tr(A ∘ A) = |A|²_HS`. -/
theorem trace_comp_self_eq_hsNormSq (A : V →L[ℝ] V) (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) :
    LinearMap.trace ℝ V ((A ∘L A : V →L[ℝ] V) : V →ₗ[ℝ] V) = hsNormSq A := by
  set b := stdOrthonormalBasis ℝ V
  rw [trace_eq_sum_inner' _ b, hsNormSq_eq_sum A b]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ← hA, real_inner_self_eq_norm_sq]

end Algebra

/-! ### Smoothness of the gradient -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- For `f` of class `C^{k+1}` (`k ≥ 1`) and `V` of class `C^k` on the chart domain at `x`, the
function `y ↦ df_y(V y)` is `C^k` at `x`. -/
theorem contMDiffAt_mvfderiv_apply_of_le {k : ℕ} (hk : 1 ≤ k) {f : M → ℝ}
    (hf : CMDiff (k + 1) f) {V : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hV : ∀ z ∈ (chartAt E x).source, CMDiffAt k (T% V) z) :
    CMDiffAt k (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (V y)) x := by
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hy := mem_extChartAt_target (I := 𝓘(ℝ, E)) x
  have hf2 : CMDiffAt 2 f x := (hf x).of_le (by exact_mod_cast Nat.add_le_add_right hk 1)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq_mvfderiv_chart hf2 V)
  have hfT : ContDiffOn ℝ (k + 1) (f ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      (extChartAt 𝓘(ℝ, E) x).target :=
    contMDiffOn_iff_contDiffOn.mp
      (hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (n := ∞) x).of_le (by simp)))
  have hD : ContDiffOn ℝ k (fun z ↦ fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) z)
      (extChartAt 𝓘(ℝ, E) x).target := hfT.fderiv_of_isOpen ho le_rfl
  have hVc : ContDiffOn ℝ k (coordVF x V) (extChartAt 𝓘(ℝ, E) x).target :=
    contDiffOn_coordVF (k := k) (by simpa using hV)
  exact ((hD.clm_apply hVc).contDiffAt (ho.mem_nhds hy)).comp_contMDiffAt
    (contMDiffAt_extChartAt (n := k))

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The gradient of a `C^{k+1}` function (`k ≥ 1`) is a `C^k` vector field. -/
theorem contMDiff_rgrad_of_le {k : ℕ} (hk : 1 ≤ k) {f : M → ℝ} (hf : CMDiff (k + 1) f) :
    CMDiff k (T% (rgrad (E := E) f)) := by
  intro x
  refine contMDiffAt_section_of_inner_localFrame (I := 𝓘(ℝ, E))
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (Module.finBasis ℝ E) (k := k) fun l ↦ ?_
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x with he
  have hbase : e.baseSet = (chartAt E x).source := TangentBundle.trivializationAt_baseSet x
  have hV : ∀ z ∈ (chartAt E x).source,
      CMDiffAt k (T% (e.localFrame (Module.finBasis ℝ E) l)) z := by
    intro z hz
    rw [← hbase] at hz
    exact ((e.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, E)) (n := k) (Module.finBasis ℝ E) l
      z hz).contMDiffAt (e.open_baseSet.mem_nhds hz))
  have h := contMDiffAt_mvfderiv_apply_of_le hk hf hV
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact inner_rgrad f y _

end Smooth

/-! ### Germ calculus -/

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Localization.** A function that is `C^k` at `x` agrees near `x` with a globally `C^k`
function (multiply by a smooth bump function at `x`). -/
theorem exists_contMDiff_eventuallyEq [T2Space M] {k : ℕ} {f : M → ℝ} {x : M}
    (hf : CMDiffAt k f x) : ∃ g : M → ℝ, CMDiff k g ∧ g =ᶠ[𝓝 x] f := by
  have hU : {y | CMDiffAt k f y} ∈ 𝓝 x :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := k) (by simp)).mp hf
  obtain ⟨β, -, hβ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp hU
  refine ⟨fun y ↦ β y * f y, contMDiff_of_tsupport fun y hy ↦ ?_, ?_⟩
  · have hyβ : y ∈ tsupport β := tsupport_mul_subset_left hy
    exact (β.contMDiffAt.of_le (by exact_mod_cast le_top)).mul (hβ hyβ)
  · filter_upwards [β.eventuallyEq_one] with y hy
    simp [hy]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The gradient at `x` only depends on the germ of the function at `x`. -/
theorem rgrad_congr {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    rgrad (E := E) f x = rgrad (E := E) g x := by
  refine eq_rgrad_iff.2 fun v ↦ ?_
  rw [inner_rgrad, mvfderiv_congr_of_eventuallyEq h]

theorem eventuallyEq_rgrad {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    rgrad (E := E) f =ᶠ[𝓝 x] rgrad (E := E) g :=
  h.eventuallyEq_nhds.mono fun _ hy ↦ rgrad_congr hy

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma eventuallyEq_totalSpace {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (h : X =ᶠ[𝓝 x] Y) : (T% X) =ᶠ[𝓝 x] (T% Y) := by
  filter_upwards [h] with y hy
  simp only [hy]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- The covariant derivative at `x` only depends on the germ of the field at `x`. -/
theorem cov_congr {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M} (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) (h : X =ᶠ[𝓝 x] Y) : cov X x = cov Y x := by
  have hcov : IsCovariantDerivativeOn E
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).toFun univ :=
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
  exact hcov.congr_of_eventuallyEq (x := x) (σ := X) (σ' := Y) hX hY univ_mem h

theorem rdiv_congr {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M} (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) (h : X =ᶠ[𝓝 x] Y) : rdiv X x = rdiv Y x := by
  simp only [rdiv, cov_congr hX hY h]

/-- Local form of `contMDiff_rgrad_of_le`. -/
theorem contMDiffAt_rgrad [T2Space M] {k : ℕ} (hk : 1 ≤ k) {f : M → ℝ} {x : M}
    (hf : CMDiffAt (k + 1) f x) : CMDiffAt k (T% (rgrad (E := E) f)) x := by
  obtain ⟨g, hg, hgf⟩ := exists_contMDiff_eventuallyEq (k := k + 1) hf
  exact (contMDiff_rgrad_of_le hk hg x).congr_of_eventuallyEq
    (eventuallyEq_totalSpace (eventuallyEq_rgrad hgf.symm))

theorem mdifferentiableAt_rgrad [T2Space M] {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x) :
    MDiffAt (T% (rgrad (E := E) f)) x :=
  (contMDiffAt_rgrad (k := 1) le_rfl hf).mdifferentiableAt one_ne_zero

theorem rhess_congr [T2Space M] {f g : M → ℝ} {x : M} (hg : CMDiffAt 2 g x)
    (h : f =ᶠ[𝓝 x] g) : rhess E f x = rhess E g x := by
  have hgr := eventuallyEq_rgrad (E := E) h
  have hG := mdifferentiableAt_rgrad (E := E) hg
  exact cov_congr (hG.congr_of_eventuallyEq (eventuallyEq_totalSpace hgr)) hG hgr

/-- The Laplacian at `x` only depends on the germ of the function at `x`. -/
theorem rlap_congr [T2Space M] {f g : M → ℝ} {x : M} (hg : CMDiffAt 2 g x)
    (h : f =ᶠ[𝓝 x] g) : rlap E f x = rlap E g x := by
  have hgr := eventuallyEq_rgrad (E := E) h
  have hG := mdifferentiableAt_rgrad (E := E) hg
  exact rdiv_congr (hG.congr_of_eventuallyEq (eventuallyEq_totalSpace hgr)) hG hgr

theorem eventuallyEq_rlap [T2Space M] {f g : M → ℝ} {x : M} (hg : CMDiffAt 3 g x)
    (h : f =ᶠ[𝓝 x] g) : rlap E f =ᶠ[𝓝 x] rlap E g := by
  have hg' : ∀ᶠ y in 𝓝 x, CMDiffAt 2 g y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 3) (by simp)).mp hg).mono fun y hy ↦
      hy.of_le (by norm_num)
  filter_upwards [h.eventuallyEq_nhds, hg'] with y hy hgy
  exact rlap_congr hgy hy

end Local

/-! ### The Bochner formula -/

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

/-- `∇|∇f|² = 2 Hess f (∇f)` for `f` of class `C²`. -/
theorem rgrad_inner_rgrad_self {f : M → ℝ} (hf : CMDiff 2 f) (y : M) :
    rgrad (E := E) (fun z ↦ ⟪rgrad (E := E) f z, rgrad (E := E) f z⟫) y =
      (2 : ℝ) • rhess E f y (rgrad (E := E) f y) := by
  symm
  refine eq_rgrad_iff.2 fun v ↦ ?_
  rw [mvfderiv_inner_rgrad hf hf y v, real_inner_smul_left, rhess_symm hf y,
    real_inner_comm (rgrad (E := E) f y) (rhess E f y v)]
  ring

/-- **Pointwise Bochner formula** for a `C³` function:
`Δ|∇f|² = 2 |Hess f|²_HS + 2 ⟪∇f, ∇Δf⟫ + 2 Ric(∇f, ∇f)`. -/
theorem rlap_inner_rgrad_self {f : M → ℝ} (hf : CMDiff 3 f) (p : M) :
    rlap E (fun z ↦ ⟪rgrad (E := E) f z, rgrad (E := E) f z⟫) p =
      2 * hsNormSq (rhess E f p) + 2 * ⟪rgrad (E := E) f p, rgrad (E := E) (rlap E f) p⟫ +
        2 * (curvTensor p).ricci (rgrad (E := E) f p) (rgrad (E := E) f p) := by
  have hf2 : CMDiff 2 f := hf.of_le (by norm_num)
  set X := rgrad (E := E) f with hXdef
  have hX : CMDiff 2 (T% X) := contMDiff_rgrad_of_le (k := 2) (by norm_num) hf
  have h1 := ricci_eq_bochner hX hX p
  -- `Δ|∇f|² = 2 div(∇_X X)`
  set Z : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ cov X y (X y) with hZ
  have hZd : MDiffAt (T% Z) p := (IsC2.cov (hX p) (hX p)).mdifferentiableAt one_ne_zero
  have hgr : rgrad (E := E) (fun z ↦ ⟪X z, X z⟫) = (fun _ : M ↦ (2 : ℝ)) • Z := by
    funext y
    exact rgrad_inner_rgrad_self hf2 y
  have hA : rlap E (fun z ↦ ⟪X z, X z⟫) p = 2 * rdiv Z p := by
    rw [rlap_eq, hgr, rdiv_smul hZd mdifferentiableAt_const, mvfderiv_const]
    simp
  -- `div((div X) X) = (div X)² + ⟪∇ div X, X⟫`
  have hB : rdiv (rdiv X • X) p = rdiv X p * rdiv X p + ⟪X p, rgrad (E := E) (rlap E f) p⟫ := by
    rw [rdiv_smul (IsC2.mdiff (hX p)) ((contMDiffAt_rdiv hX p).mdifferentiableAt one_ne_zero),
      real_inner_comm, inner_rgrad]
    rfl
  -- `tr(Hess f ∘ Hess f) = |Hess f|²`
  have hC : covTraceComp X X p = hsNormSq (rhess E f p) :=
    trace_comp_self_eq_hsNormSq (rhess E f p) (rhess_symm hf2 p)
  rw [hA]
  rw [hB, hC] at h1
  linarith

variable [T2Space M]

/-- **Pointwise Bochner formula**, local form: `f` of class `C³` at `p` only. -/
theorem rlap_inner_rgrad_self_of_contMDiffAt {f : M → ℝ} {p : M} (hf : CMDiffAt 3 f p) :
    rlap E (fun z ↦ ⟪rgrad (E := E) f z, rgrad (E := E) f z⟫) p =
      2 * hsNormSq (rhess E f p) + 2 * ⟪rgrad (E := E) f p, rgrad (E := E) (rlap E f) p⟫ +
        2 * (curvTensor p).ricci (rgrad (E := E) f p) (rgrad (E := E) f p) := by
  obtain ⟨g, hg, hgf⟩ := exists_contMDiff_eventuallyEq (k := 3) hf
  have hfg := hgf.symm
  have hgr := eventuallyEq_rgrad (E := E) hfg
  have hG2 : CMDiff 2 (T% (rgrad (E := E) g)) := contMDiff_rgrad_of_le (k := 2) (by norm_num) hg
  have hQ : (fun z ↦ ⟪rgrad (E := E) f z, rgrad (E := E) f z⟫) =ᶠ[𝓝 p]
      fun z ↦ ⟪rgrad (E := E) g z, rgrad (E := E) g z⟫ := by
    filter_upwards [hgr] with z hz
    rw [hz]
  have hQ2 : CMDiffAt 2 (fun z ↦ ⟪rgrad (E := E) g z, rgrad (E := E) g z⟫) p :=
    contMDiffAt_inner_two (hG2 p) (hG2 p)
  rw [rlap_congr hQ2 hQ, rlap_inner_rgrad_self hg p, rhess_congr ((hg p).of_le (by norm_num)) hfg,
    rgrad_congr hfg, rgrad_congr (eventuallyEq_rlap (hg p) hfg)]

end Bochner

/-! ### The Kato-free inequality -/

section Inequality

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- A Ricci lower bound `RicciGE n M κ` gives `Ric(v, v) ≥ κ |v|²` for the Ricci form of the
curvature tensor. -/
theorem ricci_ge_of_ricciGE {κ : ℝ} (hRic : RicciGE n M κ) (x : M)
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) : κ * ‖v‖ ^ 2 ≤ (curvTensor (E := 𝔼 n) x).ricci v v := by
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = n := finrank_euclideanSpace_fin
  set e := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)).reindex (finCongr hdim)
  rw [← sum_inner_riemannCurvature_eq_ricci x e v]
  exact hRic x e v

/-- `(Δf)² ≤ n |Hess f|²_HS`. -/
theorem sq_rlap_le (f : M → ℝ) (x : M) :
    rlap (𝔼 n) f x ^ 2 ≤ n * hsNormSq (rhess (𝔼 n) f x) := by
  have h := sq_trace_le (rhess (𝔼 n) f x)
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = n := finrank_euclideanSpace_fin
  rw [hdim] at h
  rw [rlap_eq_trace_rhess]
  exact h

/-- **Kato-free Bochner inequality.** For `f` of class `C³` at `p` on an `n`-manifold with
`Ric ≥ κ`: `Δ|∇f|² ≥ (2/n)(Δf)² + 2 ⟪∇f, ∇Δf⟫ + 2κ|∇f|²`. -/
theorem rlap_inner_rgrad_self_ge (hn : 0 < n) {κ : ℝ} (hRic : RicciGE n M κ) {f : M → ℝ} {p : M}
    (hf : CMDiffAt 3 f p) :
    2 / n * rlap (𝔼 n) f p ^ 2 + 2 * ⟪rgrad (E := 𝔼 n) f p, rgrad (E := 𝔼 n) (rlap (𝔼 n) f) p⟫ +
        2 * κ * ‖rgrad (E := 𝔼 n) f p‖ ^ 2 ≤
      rlap (𝔼 n) (fun z ↦ ⟪rgrad (E := 𝔼 n) f z, rgrad (E := 𝔼 n) f z⟫) p := by
  rw [rlap_inner_rgrad_self_of_contMDiffAt hf]
  have h1 := sq_rlap_le (n := n) f p
  have h2 := ricci_ge_of_ricciGE hRic p (rgrad (E := 𝔼 n) f p)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : 2 / n * rlap (𝔼 n) f p ^ 2 ≤ 2 * hsNormSq (rhess (𝔼 n) f p) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    nlinarith
  nlinarith

end Inequality

end IntermediateCurvature
