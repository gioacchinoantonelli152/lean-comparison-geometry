module

public import RicciGeometry.Covering.LocalIsometryLC
public import IntermediateCurvature.Statement.RicciGE

/-!
# Curvature naturality under local isometries

Let `f : M' → M` be a `C^∞` map between Riemannian `n`-manifolds with isometric differential.
Then `df (R'(a, b) c) = R(df a, df b) df c` (`mfderiv_riemannCurvature_of_inner_mfderiv`), and
Ricci lower bounds / positivity of the Ricci form at `f x` transfer to `x`
(`ricciGE_of_inner_mfderiv`, `ricciPos_of_inner_mfderiv`).
-/

@[expose] public section

open Set Filter Bundle TopologicalSpace Manifold FiberBundle VectorField
open scoped Manifold Topology ContDiff RealInnerProductSpace

namespace RicciGeometry

namespace LocalIsometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

attribute [local instance] isContMDiffRiemannianBundle_one

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {M' : Type*} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {f : M' → M}

variable
  (hinner : ∀ (x : M') (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x),
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) _ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x v)
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x w) = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w)

include hinner in
/-- **Curvature naturality.** `df (R'(a, b) c) = R(df a, df b) (df c)`. -/
theorem mfderiv_riemannCurvature_of_inner_mfderiv (hf : CMDiff ∞ f) (x : M')
    (a b c : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x (IntermediateCurvature.riemannCurvature x a b c) =
      IntermediateCurvature.riemannCurvature (f x) (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x a)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x b) (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x c) := by
  have hfx : CMDiffAt ∞ f x := hf x
  set L := mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x with hL
  set covM := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M
  set covM' := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M'
  set X := extend (𝔼 n) (B := M) (E := TangentSpace 𝓘(ℝ, 𝔼 n)) (x := f x)
    (L a : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) with hXdef
  set Y := extend (𝔼 n) (B := M) (E := TangentSpace 𝓘(ℝ, 𝔼 n)) (x := f x)
    (L b : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) with hYdef
  set Z := extend (𝔼 n) (B := M) (E := TangentSpace 𝓘(ℝ, 𝔼 n)) (x := f x)
    (L c : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) with hZdef
  obtain ⟨hX2, hXe⟩ := IntermediateCurvature.extend_props (I := 𝓘(ℝ, 𝔼 n)) (f x)
    (L a : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) 2
  obtain ⟨hY2, hYe⟩ := IntermediateCurvature.extend_props (I := 𝓘(ℝ, 𝔼 n)) (f x)
    (L b : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) 2
  obtain ⟨hZ2, hZe⟩ := IntermediateCurvature.extend_props (I := 𝓘(ℝ, 𝔼 n)) (f x)
    (L c : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) 2
  have hX0 : extend (𝔼 n) (B := M) (E := TangentSpace 𝓘(ℝ, 𝔼 n)) (x := f x)
      (L a : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) (f x) = L a := extend_apply_self (𝔼 n) _
  have hY0 : extend (𝔼 n) (B := M) (E := TangentSpace 𝓘(ℝ, 𝔼 n)) (x := f x)
      (L b : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) (f x) = L b := extend_apply_self (𝔼 n) _
  have hZ0 : extend (𝔼 n) (B := M) (E := TangentSpace 𝓘(ℝ, 𝔼 n)) (x := f x)
      (L c : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) (f x) = L c := extend_apply_self (𝔼 n) _
  have hX1 : MDiffAt (T% X) (f x) := hXe.self_of_nhds
  have hY1 : MDiffAt (T% Y) (f x) := hYe.self_of_nhds
  have hZ1 : MDiffAt (T% Z) (f x) := hZe.self_of_nhds
  have hX'2 : CMDiffAt 2 (T% (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f X)) x :=
    contMDiffAt_mpullback hinner hfx (k := 2) (by exact_mod_cast hX2)
  have hY'2 : CMDiffAt 2 (T% (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Y)) x :=
    contMDiffAt_mpullback hinner hfx (k := 2) (by exact_mod_cast hY2)
  have hZ'2 : CMDiffAt 2 (T% (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Z)) x :=
    contMDiffAt_mpullback hinner hfx (k := 2) (by exact_mod_cast hZ2)
  have hXx := mpullback_apply_eq hinner X x a hX0
  have hYx := mpullback_apply_eq hinner Y x b hY0
  have hZx := mpullback_apply_eq hinner Z x c hZ0
  have hR' := IntermediateCurvature.riemannCurvature_apply (M := M') x hX'2 hY'2 hZ'2
  have hR := IntermediateCurvature.riemannCurvature_apply (M := M) (f x) hX2 hY2 hZ2
  rw [hXx, hYx, hZx] at hR'
  rw [hX0, hY0, hZ0] at hR
  rw [hR', hR]
  have hZeM : ∀ᶠ y : M' in 𝓝 x, MDiffAt (T% Z) (f y) :=
    (hfx.continuousAt.eventually hZe)
  have inner_term : ∀ A : (q : M) → TangentSpace 𝓘(ℝ, 𝔼 n) q, CMDiffAt 2 (T% A) (f x) →
      ∀ v : TangentSpace 𝓘(ℝ, 𝔼 n) x,
      L (covM' (fun y ↦ covM' (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Z) y
          (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f A y)) x v) =
        covM (fun y ↦ covM Z y (A y)) (f x) (L v) := by
    intro A hA2 v
    set S : (q : M) → TangentSpace 𝓘(ℝ, 𝔼 n) q := fun q ↦ covM Z q (A q)
    have hS : MDiffAt (T% S) (f x) := by
      have h := IntermediateCurvature.contMDiffAt_leviCivitaConnection
        (I := 𝓘(ℝ, 𝔼 n)) (k := 1) (hA2.of_le (by norm_num)) (hZ2.of_le (by norm_num))
      exact h.mdifferentiableAt one_ne_zero
    have hSU : MDiffAt (T% (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f S)) x :=
      mdifferentiableAt_mpullback hinner hfx hS
    have hev : (fun y ↦ covM' (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Z) y
          (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f A y)) =ᶠ[𝓝 x]
        mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f S := by
      filter_upwards [hZeM] with y hy
      exact leviCivitaConnection_mpullback_mpullback hinner hf hy
    have hSU' : MDiffAt (T% (fun y ↦ covM' (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Z) y
          (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f A y))) x := by
      refine hSU.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      exact congrArg (fun t ↦ (⟨y, t⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M')) hy
    have e1 := covM'.isCovariantDerivativeOn.congr_of_eventuallyEq hSU' hSU Filter.univ_mem hev
    rw [e1]
    exact leviCivitaConnection_mpullback hinner hf hS v
  have hbr : L (mlieBracket 𝓘(ℝ, 𝔼 n) (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f X)
      (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Y) x) = mlieBracket 𝓘(ℝ, 𝔼 n) X Y (f x) := by
    rw [← mlieBracket_mpullback hfx hX1 hY1]
    exact mfderiv_mpullback hinner _ x
  have hlast := leviCivitaConnection_mpullback hinner hf hZ1
    (a := mlieBracket 𝓘(ℝ, 𝔼 n) (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f X)
      (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Y) x)
  rw [hbr] at hlast
  rw [map_sub, map_sub, inner_term Y (by exact_mod_cast hY2) a,
    inner_term X (by exact_mod_cast hX2) b, hlast]

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] in
include hinner in
/-- Orthonormal bases are carried to orthonormal bases by an isometric differential. -/
theorem exists_orthonormalBasis_mfderiv (x : M')
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) :
    ∃ e' : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)),
      ∀ i, e' i = mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x (e i) := by
  let φ : TangentSpace 𝓘(ℝ, 𝔼 n) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) (f x) :=
    (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x).toLinearMap
  let ψ := φ.isometryOfInner (fun v w ↦ hinner x v w)
  have hd : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) := by
    rw [show Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) = n from finrank_euclideanSpace_fin,
      show Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) = n from finrank_euclideanSpace_fin]
  exact ⟨e.map (ψ.toLinearIsometryEquiv hd), fun i ↦ by rw [OrthonormalBasis.map_apply]; rfl⟩

include hinner in
/-- The Ricci sum is invariant under an isometric differential: for an orthonormal basis `e` and
`v` at `x`, there is an orthonormal basis `e'` at `f x` with
`∑ ⟪R'(v, e_i) e_i, v⟫ = ∑ ⟪R(df v, e'_i) e'_i, df v⟫`. -/
theorem exists_sum_inner_riemannCurvature_eq (hf : CMDiff ∞ f) (x : M')
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    ∃ e' : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)),
      ∑ i, inner ℝ (IntermediateCurvature.riemannCurvature x v (e i) (e i)) v =
        ∑ i, inner ℝ (IntermediateCurvature.riemannCurvature (f x)
          (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x v) (e' i) (e' i))
          (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x v) := by
  obtain ⟨e', he'⟩ := exists_orthonormalBasis_mfderiv hinner x e
  refine ⟨e', Finset.sum_congr rfl fun i _ ↦ ?_⟩
  rw [he' i, ← mfderiv_riemannCurvature_of_inner_mfderiv hinner hf]
  exact (hinner x _ v).symm

include hinner in
/-- **Ricci lower bounds pull back along local isometries.** -/
theorem ricciGE_of_inner_mfderiv (hf : CMDiff ∞ f) {κ : ℝ}
    (h : IntermediateCurvature.RicciGE n M κ) : IntermediateCurvature.RicciGE n M' κ := by
  intro x e v
  obtain ⟨e', hs⟩ := exists_sum_inner_riemannCurvature_eq hinner hf x e v
  rw [hs]
  have hn : ‖mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x v‖ = ‖v‖ := by
    have := hinner x v v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have := h (f x) e' (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x v)
  rwa [hn] at this

include hinner in
/-- **Positivity of the Ricci form pulls back along local isometries** (the hypothesis `hp` of
Corollary 12.17 at `x` from the same hypothesis at `f x`). -/
theorem ricciPos_of_inner_mfderiv (hf : CMDiff ∞ f) (x : M')
    (hp : ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)),
      v ≠ 0 → 0 < ∑ i, inner ℝ (IntermediateCurvature.riemannCurvature (f x) v (e i) (e i)) v) :
    ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
      (v : TangentSpace 𝓘(ℝ, 𝔼 n) x),
      v ≠ 0 → 0 < ∑ i, inner ℝ (IntermediateCurvature.riemannCurvature x v (e i) (e i)) v := by
  intro e v hv
  obtain ⟨e', hs⟩ := exists_sum_inner_riemannCurvature_eq hinner hf x e v
  rw [hs]
  refine hp e' _ fun h0 ↦ hv ?_
  have := hinner x v v
  rw [h0, inner_zero_left] at this
  exact (@inner_self_eq_zero ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ _ _ v).1 this.symm

end LocalIsometry

end RicciGeometry
