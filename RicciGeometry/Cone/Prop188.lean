module

public import RicciGeometry.Cone.Prop188Connected
public import RicciGeometry.Manifold.OpenCurvature
public import RicciGeometry.Manifold.OpenVolume
public import RicciGeometry.Manifold.ComponentRiemannian

/-!
# Proposition 18.8 (`Ψ`-conical function)

Lecture notes, Proposition 18.8 (p. 123; proof pp. 123–126): "Let `(Mⁿ, g)` be a smooth manifold
such that `Ric ≥ −(n − 1)δ`, with `δ > 0`, satisfying (#2′) and `|B_1(p)| ≥ ν`. Then there exists
a `Ψ(δ | n, ν, ε)`-conical function `h` on `B_1(p) ∖ B_ε(p)`", i.e. (a)–(d) of
`RicciGeometry.IsConicalFunction`.

Readings: `M` complete (standing assumption of
p. 95), `0 < ε < 1/2` (p. 122), `Ψ(δ | n, ν, ε)` as `∀ τ > 0, ∃ δ₀ > 0, ∀ δ ∈ (0, δ₀]`; `h : M → ℝ`
smooth on some open `U ⊇ B_1(p) ∖ B_ε(p)`; (#0) as `RicciGE n M (−(n − 1)δ)`, (#1) as
`ν ≤ |B_1(p)|`, (#2′) as `|B_δ(p)|/V(n,−δ,δ) − |B_16(p)|/V(n,−δ,16) < δ`, `|·|` the Riemannian
volume `μ`.

`M` is not assumed connected: the connected case (`exists_conical_function_connected`) is applied
to the connected component of `p` (an open, closed, complete, connected Riemannian submanifold with
the restricted volume, the same Ricci bound and the same balls around `p`), and the function is
extended by `0`; gradients, Hessians and integrals over `B_1(p) ∖ B_ε(p)` (which lies in the
component) are those of the component. For `n = 0` the annulus is empty.

* `rgrad_comp_subtypeVal_all`, `rhess_comp_subtypeVal_at`, `hsNormSq_rhess_sub_comp_subtypeVal` — the
  gradient and Hessian of an open subset are those of `M`;
* `prop_18_8` — **Proposition 18.8**.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter Function TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Real Topology RealInnerProductSpace

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local instance instLocallyConnectedSpaceEuclidean188 (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

section Transfer

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The gradient is the junk value `0` at a point where `f` is not differentiable. -/
theorem rgrad_eq_zero_of_not_mdifferentiableAt {f : M → ℝ} {x : M}
    (hf : ¬ MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f x) : rgrad (E := 𝔼 n) f x = 0 := by
  have h0 : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f x = 0 := mfderiv_zero_of_not_mdifferentiableAt hf
  symm
  refine eq_rgrad_iff.2 fun v ↦ ?_
  simp [mvfderiv, h0]

/-- The gradient on an open subset `U` of the restriction of `f` is the gradient of `f`. -/
theorem rgrad_comp_subtypeVal_all (U : Opens M) (f : M → ℝ) (x : U) :
    rgrad (E := 𝔼 n) (fun y : U ↦ f y) x =
      (rgrad (E := 𝔼 n) f (x : M) : TangentSpace 𝓘(ℝ, 𝔼 n) x) := by
  by_cases hf : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) f (x : M)
  · symm
    refine (eq_rgrad_iff (E := 𝔼 n) (M := U)).2 fun v ↦ ?_
    rw [mvfderiv_comp_subtypeVal x hf]
    exact inner_rgrad f (x : M) v
  · have hf' : ¬ MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) (fun y : U ↦ f y) x := fun h ↦
      hf (mdifferentiableAt_subtype_iff.1 h)
    rw [rgrad_eq_zero_of_not_mdifferentiableAt hf', rgrad_eq_zero_of_not_mdifferentiableAt hf]
    rfl

theorem norm_rgrad_comp_subtypeVal_all (U : Opens M) (f : M → ℝ) (x : U) :
    ‖rgrad (E := 𝔼 n) (fun y : U ↦ f y) x‖ = ‖rgrad (E := 𝔼 n) f (x : M)‖ := by
  rw [rgrad_comp_subtypeVal_all]
  rfl

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- The Hessian on an open subset `U` of the restriction of a `C²` function is its Hessian. -/
theorem rhess_comp_subtypeVal_at (U : Opens M) {f : M → ℝ} (x : U)
    (hf : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 f x) :
    rhess (𝔼 n) (fun y : U ↦ f y) x =
      rhess (𝔼 n) f (x : M) := by
  have h1M : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have e : rgrad (E := 𝔼 n) (fun y : U ↦ f y) = restrictSection U (rgrad (E := 𝔼 n) f) :=
    funext fun y ↦ rgrad_comp_subtypeVal_all U f y
  ext a
  rw [rhess_apply, e]
  exact leviCivitaConnection_restrictSection x (mdifferentiableAt_rgrad hf) a

theorem hsNormSq_rhess_sub_comp_subtypeVal (U : Opens M) {f : M → ℝ} (x : U)
    (hf : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 2 f x) :
    hsNormSq (rhess (𝔼 n) (fun y : U ↦ f y) x -
        (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) =
      hsNormSq (rhess (𝔼 n) f (x : M) -
        (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (x : M))) := by
  rw [rhess_comp_subtypeVal_at U x hf]
  rfl

end Transfer

/-- **Proposition 18.8** (lecture notes, p. 123): for every `n`, `ν > 0`, `0 < ε < 1/2` and
`τ > 0` there is `δ₀ > 0` such that for every `δ ∈ (0, δ₀]`, every complete Riemannian
`n`-manifold `M` with Riemannian volume `μ`, `Ric ≥ −(n − 1)δ` (#0), and every `p ∈ M` with (#2′)
and `|B_1(p)| ≥ ν` (#1), there is a function `h`, smooth on an open set `U ⊇ B_1(p) ∖ B_ε(p)`,
which is `τ`-conical on `B_1(p) ∖ B_ε(p)` ((a)–(d) of `IsConicalFunction`). -/
theorem prop_18_8 (n : ℕ) {ν ε τ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
        [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        IsRiemannianVolume n M μ → RicciGE n M (-(((n : ℝ) - 1) * δ)) →
        ∀ p : M,
        (μ (eball p (ENNReal.ofReal δ))).toReal / volModel n (-δ) δ -
          (μ (eball p (ENNReal.ofReal 16))).toReal / volModel n (-δ) 16 < δ →
        ν ≤ (μ (eball p (ENNReal.ofReal 1))).toReal →
        ∃ (h : M → ℝ) (U : Set M), IsOpen U ∧ annulus p ε 1 ⊆ U ∧
          ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h U ∧ IsConicalFunction n μ p ε τ h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the annulus is empty
    refine ⟨1, one_pos, fun δ _ _ M _ _ _ _ _ _ _ _ _ μ _ _ p _ _ ↦ ?_⟩
    have hA : annulus p ε 1 = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      have hx1 : edist p x ≠ ⊤ := ne_top_of_lt (mem_eball'.1 hx.1)
      have := eq_of_edist_ne_top_of_dim_zero hx1
      subst this
      exact hx.2 (mem_eball_self (ENNReal.ofReal_pos.2 hε))
    refine ⟨fun _ ↦ 0, ∅, isOpen_empty, hA.le, contMDiffOn_empty, ?_⟩
    unfold IsConicalFunction
    rw [hA]
    simp
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨δ₀, hδ₀, hmain⟩ := exists_conical_function_connected.{u} m hν hε hε2 hτ
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ M _ _ _ _ _ _ _ _ _ μ hμ hRic p h2' hν1 ↦ ?_⟩
  set U := componentOpens (𝔼 (m + 1)) p with hUdef
  set pU : U := ⟨p, mem_componentOpens _ p⟩ with hpU
  have hball : ∀ r : ℝ, μ.comap Subtype.val (eball pU (ENNReal.ofReal r)) =
      μ (eball p (ENNReal.ofReal r)) := fun r ↦
    comap_eball_component (𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) μ p _
  obtain ⟨hU, VU, hVo, hAV, hsm, hcon⟩ := hmain δ hδ hδδ₀ U (μ.comap Subtype.val)
    (isRiemannianVolume_comap U hμ) (ricciGE_restrict U hRic) pU
    (by rw [hball]; exact hν1) (by simp only [hball]; exact h2')
  -- the extension by `0`
  set hM : M → ℝ := fun y ↦ if hy : y ∈ U then hU ⟨y, hy⟩ else 0 with hhM
  have hcomp : ∀ x : U, hM x = hU x := fun x ↦ by simp [hhM]
  have hcompF : (fun x : U ↦ hM x) = hU := funext hcomp
  -- the annulus lies in the component
  have hAU : annulus p ε 1 ⊆ (U : Set M) := fun y hy ↦
    mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 (m + 1)))
      (ne_top_of_lt (mem_eball'.1 hy.1))
  have hpre : annulus pU ε 1 = Subtype.val ⁻¹' annulus p ε 1 := by
    ext x; exact Iff.rfl
  have hAUm : MeasurableSet (annulus pU ε 1) := measurableSet_annulus pU ε 1
  have hint : ∀ F : M → ℝ≥0∞, ∫⁻ y in annulus p ε 1, F y ∂μ =
      ∫⁻ x in annulus pU ε 1, F x ∂(μ.comap Subtype.val) := fun F ↦ by
    have := setLIntegral_subtype (μ := μ) U.isOpen.measurableSet
      (Subtype.val ⁻¹' annulus p ε 1) F
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hAU] at this
    rw [hpre]
    exact this.symm
  have hsmx : ∀ x ∈ VU, ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) 2 hM x := fun x hx ↦ by
    have h1 : ContMDiffAt 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ) 2 hU x :=
      ((hsm x hx).contMDiffAt (hVo.mem_nhds hx)).of_le (by simp)
    rw [← hcompF] at h1
    exact contMDiffAt_subtype_iff.1 h1
  refine ⟨hM, Subtype.val '' VU, U.isOpen.isOpenMap_subtype_val VU hVo, fun y hy ↦
    ⟨⟨y, hAU hy⟩, hAV (by rw [hpre]; exact hy), rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := (hsm x hx).contMDiffAt (hVo.mem_nhds hx)
    rw [← hcompF] at h1
    exact (contMDiffAt_subtype_iff.1 h1).contMDiffWithinAt
  unfold IsConicalFunction at hcon ⊢
  obtain ⟨ca, cb, cc, cd⟩ := hcon
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hint]
    refine le_trans (le_of_eq (setLIntegral_congr_fun hAUm fun x hx ↦ ?_)) ca
    rw [← hsNormSq_rhess_sub_comp_subtypeVal U x (hsmx x (hAV hx)), hcompF]
  · rw [hint]
    refine le_trans (le_of_eq (setLIntegral_congr_fun hAUm fun x hx ↦ ?_)) cb
    rw [← norm_rgrad_comp_subtypeVal_all U hM x, hcompF, hcomp]
  · rw [hint]
    have e : (fun y : U ↦ hM y - distFn p y ^ 2) = fun z ↦ hU z - distFn pU z ^ 2 :=
      funext fun z ↦ by rw [hcomp]; rfl
    refine le_trans (le_of_eq (setLIntegral_congr_fun hAUm fun x hx ↦ ?_)) cc
    have := norm_rgrad_comp_subtypeVal_all (n := m + 1) U (fun z ↦ hM z - distFn p z ^ 2) x
    beta_reduce at this
    rw [e] at this
    rw [this]
  · intro y hy
    have := cd ⟨y, hAU hy⟩ (by rw [hpre]; exact hy)
    rw [← hcomp ⟨y, hAU hy⟩] at this
    exact this

end RicciGeometry
