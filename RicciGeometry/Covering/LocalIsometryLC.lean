module

public import IntermediateCurvature.Foundations.CurvatureLC
public import IntermediateCurvature.Statement.RiemannCurvatureApply
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Levi-Civita connection and pullback along a local isometry

Let `f : M' → M` be a `C^∞` map between Riemannian `n`-manifolds whose differential is isometric
at every point (`⟪df v, df w⟫ = ⟪v, w⟫`).  Then `df x` is invertible (an injective endomorphism of
`𝔼 n`), and for the pullback `f^* V = (df)⁻¹ V ∘ f` of vector fields (`mpullback`):

* `mfderiv_isInvertible_of_inner`: invertibility of `df x`;
* `mfderiv_mpullback`, `inner_mpullback`: `df (f^*V) = V ∘ f` and `⟪f^*V, f^*W⟫ = ⟪V, W⟫ ∘ f`;
* `mvfderiv_comp_of_mdifferentiableAt`: chain rule for the derivative of a scalar function;
* `mlieBracket_mpullback`: `f^*[V, W] = [f^*V, f^*W]`;
* `contMDiffAt_mpullback`, `mdifferentiableAt_mpullback`: smoothness of pullbacks;
* `leviCivitaConnection_mpullback`: Koszul naturality, `df (∇'_a f^*Y) = ∇_{df a} Y` for `Y`
  differentiable at `f x`, and its pointwise form `leviCivitaConnection_mpullback_mpullback`
  `∇'_{f^*X} f^*Z = f^*(∇_X Z)`.
-/

@[expose] public section

open Set Filter Bundle TopologicalSpace Manifold FiberBundle VectorField
open scoped Manifold Topology ContDiff RealInnerProductSpace

namespace RicciGeometry

namespace LocalIsometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {M' : Type*} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {f : M' → M}

/-- A `C^∞` Riemannian metric is `C^1` (local instance, as the Levi-Civita connection needs `C^1`). -/
theorem isContMDiffRiemannianBundle_one {N : Type*} [TopologicalSpace N] [ChartedSpace (𝔼 n) N]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : N ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n) (fun x : N ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

attribute [local instance] isContMDiffRiemannianBundle_one

variable
  (hinner : ∀ (x : M') (v w : TangentSpace 𝓘(ℝ, 𝔼 n) x),
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) _ (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x v)
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x w) = @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v w)

include hinner in
/-- An isometric differential is invertible (an injective endomorphism of `𝔼 n`). -/
theorem mfderiv_isInvertible_of_inner (x : M') :
    (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x).IsInvertible := by
  set L : (𝔼 n) →L[ℝ] (𝔼 n) := mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x with hL
  have hinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v v = 0 := by
      rw [← hinner x v v]
      have hv' : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x v = 0 := hv
      rw [hv']
      exact inner_zero_left _
    exact @inner_self_eq_zero ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ _ _ v |>.1 h0
  refine ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
  ext v
  exact congrFun (LinearEquiv.coe_ofInjectiveEndo L.toLinearMap hinj) v

include hinner in
/-- `df (f^* V) = V ∘ f`. -/
theorem mfderiv_mpullback (V : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y) (x : M') :
    mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f V x) = V (f x) :=
  ((mfderiv_isInvertible_of_inner hinner x).inverse_apply_eq.1 rfl).symm

include hinner in
/-- Pulling back a vector field at `x` recovers `a` when the field takes the value `df a`. -/
theorem mpullback_apply_eq (V : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y) (x : M')
    (a : TangentSpace 𝓘(ℝ, 𝔼 n) x) (hV : V (f x) = mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x a) :
    mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f V x = a :=
  (mfderiv_isInvertible_of_inner hinner x).inverse_apply_eq.2 hV

include hinner in
/-- `⟪f^*V, f^*W⟫ = ⟪V, W⟫ ∘ f`. -/
theorem inner_mpullback (V W : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y) (x : M') :
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f V x)
      (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f W x) =
    @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) _ (V (f x)) (W (f x)) := by
  rw [← hinner x, mfderiv_mpullback hinner, mfderiv_mpullback hinner]

/-- Chain rule for the derivative of a scalar function along `f`. -/
theorem mvfderiv_comp_of_mdifferentiableAt {h : M → ℝ} {x : M'} (hf : MDiffAt f x)
    (hh : MDiffAt h (f x)) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    mvfderiv 𝓘(ℝ, 𝔼 n) (h ∘ f) x v =
      mvfderiv 𝓘(ℝ, 𝔼 n) h (f x) (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x v) := by
  unfold mvfderiv
  rw [mfderiv_comp x hh hf]
  rfl

/-- Naturality of the Lie bracket under pullback by a `C^∞` map with invertible differential. -/
theorem mlieBracket_mpullback {V W : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y} {x : M'}
    (hf : CMDiffAt ∞ f x) (hV : MDiffAt (T% V) (f x)) (hW : MDiffAt (T% W) (f x)) :
    mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f (mlieBracket 𝓘(ℝ, 𝔼 n) V W) x =
      mlieBracket 𝓘(ℝ, 𝔼 n) (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f V)
        (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f W) x := by
  have : IsManifold 𝓘(ℝ, 𝔼 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  have : IsManifold 𝓘(ℝ, 𝔼 n) (minSmoothness ℝ 2) M' :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  exact mpullback_mlieBracket hV hW hf (by simp [minSmoothness_of_isRCLikeNormedField])

include hinner in
/-- Pullbacks of `C^k` vector fields (`k ≤ 2`... in fact any finite `k`) are `C^k`. -/
theorem contMDiffAt_mpullback {V : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y} {x : M'} {k : ℕ}
    (hf : CMDiffAt ∞ f x) (hV : CMDiffAt k (T% V) (f x)) :
    CMDiffAt k (T% (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f V)) x :=
  ContMDiffAt.mpullback_vectorField_preimage hV hf (mfderiv_isInvertible_of_inner hinner x)
    (by norm_cast; exact le_top)

include hinner in
/-- Pullbacks of vector fields differentiable at `f x` are differentiable at `x`. -/
theorem mdifferentiableAt_mpullback {V : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y} {x : M'}
    (hf : CMDiffAt ∞ f x) (hV : MDiffAt (T% V) (f x)) :
    MDiffAt (T% (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f V)) x :=
  MDifferentiableAt.mpullback_vectorField hV hf (mfderiv_isInvertible_of_inner hinner x)
    (by norm_cast)

include hinner in
/-- **Koszul naturality.** For `Y` differentiable at `f x`,
`df (∇'_a (f^*Y)) = ∇_{df a} Y`. -/
theorem leviCivitaConnection_mpullback (hf : CMDiff ∞ f)
    {Y : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y} {x : M'} (hY : MDiffAt (T% Y) (f x))
    (a : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M'
          (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Y) x a) =
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M Y (f x)
        (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x a) := by
  have hinv := mfderiv_isInvertible_of_inner hinner x
  set L := mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x with hL
  have hfx : CMDiffAt ∞ f x := hf x
  have hfd : MDiffAt f x := hfx.mdifferentiableAt (by simp)
  apply ext_inner_right ℝ
  intro w
  obtain ⟨b, rfl⟩ : ∃ b, L b = w := by
    obtain ⟨e, he⟩ := hinv
    exact ⟨e.symm w, by rw [← he]; exact e.apply_symm_apply w⟩
  obtain ⟨X, hXa, hX⟩ : ∃ X : (q : M) → TangentSpace 𝓘(ℝ, 𝔼 n) q,
      X (f x) = L a ∧ MDiffAt (T% X) (f x) :=
    ⟨extend (𝔼 n) (L a : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)), extend_apply_self (𝔼 n) _,
      mdifferentiableAt_extend 𝓘(ℝ, 𝔼 n) (𝔼 n) _⟩
  obtain ⟨Z, hZb, hZ⟩ : ∃ Z : (q : M) → TangentSpace 𝓘(ℝ, 𝔼 n) q,
      Z (f x) = L b ∧ MDiffAt (T% Z) (f x) :=
    ⟨extend (𝔼 n) (L b : TangentSpace 𝓘(ℝ, 𝔼 n) (f x)), extend_apply_self (𝔼 n) _,
      mdifferentiableAt_extend 𝓘(ℝ, 𝔼 n) (𝔼 n) _⟩
  have hX' := mdifferentiableAt_mpullback hinner hfx hX
  have hY' := mdifferentiableAt_mpullback hinner hfx hY
  have hZ' := mdifferentiableAt_mpullback hinner hfx hZ
  have hXx := mpullback_apply_eq hinner X x a hXa
  have hZx := mpullback_apply_eq hinner Z x b hZb
  have eU := CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, 𝔼 n) hX' hY' hZ'
  have eM := CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, 𝔼 n) hX hY hZ
  beta_reduce at eU eM
  have key : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M'
        (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Y) x (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f X x))
        (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Z x) =
      @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) _
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M Y (f x) (X (f x))) (Z (f x)) := by
    refine eU.trans (Eq.trans ?_ eM.symm)
    have fn : ∀ A B : (q : M) → TangentSpace 𝓘(ℝ, 𝔼 n) q, MDiffAt (T% A) (f x) →
        MDiffAt (T% B) (f x) → ∀ v : TangentSpace 𝓘(ℝ, 𝔼 n) x,
        mvfderiv 𝓘(ℝ, 𝔼 n) (fun q : M' ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _
            (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f A q) (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f B q)) x v =
          mvfderiv 𝓘(ℝ, 𝔼 n) (fun q : M ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (A q) (B q))
            (f x) (L v) := by
      intro A B hA hB v
      have e1 := mvfderiv_comp_of_mdifferentiableAt (h := fun q : M ↦
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (A q) (B q)) hfd
        (MDifferentiableAt.inner_bundle hA hB) v
      have e2 : (fun q : M' ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _
            (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f A q) (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f B q)) =
          (fun q : M ↦ @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (A q) (B q)) ∘ f := by
        funext q
        exact inner_mpullback hinner A B q
      rw [e2]
      exact e1
    have br : ∀ A B C : (q : M) → TangentSpace 𝓘(ℝ, 𝔼 n) q, MDiffAt (T% B) (f x) →
        MDiffAt (T% C) (f x) →
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f A x)
          (mlieBracket 𝓘(ℝ, 𝔼 n) (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f B)
            (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f C) x) =
        @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (f x)) _ (A (f x))
          (mlieBracket 𝓘(ℝ, 𝔼 n) B C (f x)) := by
      intro A B C hB hC
      rw [← mlieBracket_mpullback hfx hB hC]
      exact inner_mpullback hinner A _ x
    rw [fn Y Z hY hZ, fn Z X hZ hX, fn X Y hX hY, br Y X Z hX hZ, br Z Y X hY hX,
      br X Z Y hZ hY, mfderiv_mpullback hinner X x, mfderiv_mpullback hinner Y x,
      mfderiv_mpullback hinner Z x]
  rw [hXx, hZx, hXa, hZb] at key
  exact (hinner x _ b).trans key

include hinner in
/-- Koszul naturality, inverse form: `∇'_a (f^*Y) = (df)⁻¹ (∇_{df a} Y)`. -/
theorem leviCivitaConnection_mpullback_apply (hf : CMDiff ∞ f)
    {Y : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y} {x : M'} (hY : MDiffAt (T% Y) (f x))
    (a : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M'
        (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Y) x a =
      (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x).inverse
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M Y (f x)
          (mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f x a)) :=
  ((mfderiv_isInvertible_of_inner hinner x).inverse_apply_eq.2
    (leviCivitaConnection_mpullback hinner hf hY a).symm).symm

include hinner in
/-- Koszul naturality, pointwise form: `∇'_{f^*X} (f^*Z) = f^*(∇_X Z)` at `y` when `Z` is
differentiable at `f y`. -/
theorem leviCivitaConnection_mpullback_mpullback (hf : CMDiff ∞ f)
    {X Z : (y : M) → TangentSpace 𝓘(ℝ, 𝔼 n) y} {y : M'} (hZ : MDiffAt (T% Z) (f y)) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M'
        (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f Z) y (mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f X y) =
      mpullback 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) f
        (fun q ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M Z q (X q)) y := by
  rw [leviCivitaConnection_mpullback_apply hinner hf hZ, mfderiv_mpullback hinner]
  rfl

end LocalIsometry

end RicciGeometry
