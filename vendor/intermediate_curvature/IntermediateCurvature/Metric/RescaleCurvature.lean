module

public import IntermediateCurvature.Metric.Rescale
public import IntermediateCurvature.Statement.RiemannCurvatureEqOfIsLeviCivita
public import IntermediateCurvature.Statement.RicciGE
public import IntermediateCurvature.Statement.IntermediateCurvatureGE
public import IntermediateCurvature.Statement.IsRiemannianVolume
public import IntermediateCurvature.Foundations.Curvature

/-!
# Riemannian rescaling `g ↦ c² g`: curvature and volume

For `c > 0` and `M` in the instance package, `Rescale c M` (metric `c² g`, distance `c d`,
`Metric/Rescale.lean`) satisfies the instance package, and:

* `isLeviCivitaConnection_rescale`: the Levi-Civita connection of `g` is a Levi-Civita connection of
  `c² g` (constant rescaling);
* `riemannCurvature_rescale`: the `(1,3)` curvature tensor is unchanged;
* `ricciGE_rescale_iff`: `Ric_{c²g} ≥ κ c⁻² · c²g ↔ Ric_g ≥ κ g`, i.e.
  `RicciGE n (Rescale c M) (κ / c²) ↔ RicciGE n M κ`;
* `intermediateCurvatureGE_rescale_iff`: `C_r ≥ k / c²` for `c² g` iff `C_r ≥ k` for `g`;
* `isRiemannianVolume_rescale`: the Riemannian volume of `c² g` is `cⁿ μ`
  (`chartGram_rescale`: `g̃_ij = c² g_ij` in every preferred chart).
-/

@[expose] public section

open Set Manifold Bundle MeasureTheory
open scoped ENNReal Manifold ContDiff RealInnerProductSpace

noncomputable section

universe u

namespace IntermediateCurvature

namespace Rescale

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  {c : ℝ} [hc : Fact (0 < c)]

/-- The full instance package is available on `Rescale c M`. -/
example [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
    [ConnectedSpace M] [CompleteSpace M] :
    IsManifold 𝓘(ℝ, 𝔼 n) ∞ (Rescale c M) ∧
    IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : Rescale c M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) ∧
    IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (Rescale c M) ∧ BorelSpace (Rescale c M) ∧
    ConnectedSpace (Rescale c M) ∧ CompleteSpace (Rescale c M) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! ### The Levi-Civita connection and the curvature tensor -/

/-- A vector field on `Rescale c M`, read as a vector field on `M`. -/
def fieldOf (X : Π x : Rescale c M, TangentSpace 𝓘(ℝ, 𝔼 n) x) : Π x : M, TangentSpace 𝓘(ℝ, 𝔼 n) x :=
  X

variable (c M) in
/-- The Levi-Civita connection of `g`, as a covariant derivative on the tangent bundle of
`Rescale c M`. -/
def lcRescale :
    CovariantDerivative 𝓘(ℝ, 𝔼 n) (𝔼 n) (TangentSpace 𝓘(ℝ, 𝔼 n) : Rescale c M → Type _) :=
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M

theorem lcRescale_apply (σ : Π x : Rescale c M, TangentSpace 𝓘(ℝ, 𝔼 n) x) (x : Rescale c M)
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    tangentOf (lcRescale (n := n) M c σ x v) =
      haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
          (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M (fieldOf σ) (ofRescale x)
        (tangentOf v) := rfl

/-- The torsion of the Levi-Civita connection of `g`, on `Rescale c M`, vanishes. -/
theorem torsion_lcRescale : (lcRescale (n := n) M c).torsion = 0 := by
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine (lcRescale (n := n) M c).torsion_eq_zero_iff.mpr ?_
  intro X Y x hX hY
  exact (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, 𝔼 n) M).torsion_eq_zero_iff.mp
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, 𝔼 n) (M := M)) hX hY

theorem mdifferentiableAt_inner_rescale
    {σ τ : Π x : Rescale c M, TangentSpace 𝓘(ℝ, 𝔼 n) x} {x : Rescale c M}
    (hσ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n))
      (fun y : M ↦ (⟨y, fieldOf σ y⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) (ofRescale x))
    (hτ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n))
      (fun y : M ↦ (⟨y, fieldOf τ y⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) (ofRescale x)) :
    MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) (fun y : Rescale c M ↦
      inner ℝ (tangentOf (σ y)) (tangentOf (τ y))) x := by
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf' : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ)
      (fun y : M ↦ inner ℝ (fieldOf σ y) (fieldOf τ y)) (ofRescale x) :=
    MDifferentiableAt.inner_bundle hσ hτ
  exact hf'

theorem mfderiv_inner_rescale {σ τ : Π x : Rescale c M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    {x : Rescale c M} (v : TangentSpace 𝓘(ℝ, 𝔼 n) x)
    (hf : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) (fun y : Rescale c M ↦
      inner ℝ (tangentOf (σ y)) (tangentOf (τ y))) x) :
    mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) (fun y : Rescale c M ↦ inner ℝ (σ y) (τ y)) x v =
      (c ^ 2) • mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) (fun y : Rescale c M ↦
        inner ℝ (tangentOf (σ y)) (tangentOf (τ y))) x v := by
  have key : mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) (fun y : Rescale c M ↦ inner ℝ (σ y) (τ y)) x =
      (c ^ 2) • mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) (fun y : Rescale c M ↦
        inner ℝ (tangentOf (σ y)) (tangentOf (τ y))) x := by
    rw [← const_smul_mfderiv hf]; rfl
  rw [key]; rfl

/-- The Levi-Civita connection of `g` is compatible with `c² g` (pointwise form). -/
theorem mfderiv_inner_lcRescale {x : Rescale c M} {X σ τ : Π x : Rescale c M, TangentSpace 𝓘(ℝ, 𝔼 n) x}
    (hσ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n))
      (fun y : M ↦ (⟨y, fieldOf σ y⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) (ofRescale x))
    (hτ : MDifferentiableAt 𝓘(ℝ, 𝔼 n) (𝓘(ℝ, 𝔼 n).prod 𝓘(ℝ, 𝔼 n))
      (fun y : M ↦ (⟨y, fieldOf τ y⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M)) (ofRescale x)) :
    mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, ℝ) (fun y : Rescale c M ↦ inner ℝ (σ y) (τ y)) x (X x) =
      inner ℝ (lcRescale (n := n) M c σ x (X x)) (τ x) +
        inner ℝ (σ x) (lcRescale (n := n) M c τ x (X x)) := by
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hM := (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, 𝔼 n)
    (M := M)).mvfderiv_inner_eq (x := ofRescale x) (fieldOf X) hσ hτ
  refine (mfderiv_inner_rescale (X x) (mdifferentiableAt_inner_rescale hσ hτ)).trans ?_
  have h2 := congrArg (c ^ 2 * ·) hM
  simp only [mul_add] at h2
  exact h2

/-- **The Levi-Civita connection is invariant under constant rescaling**: the Levi-Civita
connection of `g` is a Levi-Civita connection of `c² g`. -/
theorem isLeviCivitaConnection_rescale
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : Rescale c M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)] :
    (lcRescale (n := n) M c).IsLeviCivitaConnection :=
  ⟨(CovariantDerivative.isMetricCompatible_iff _).mpr fun _ hσ hτ ↦
      mfderiv_inner_lcRescale hσ hτ, torsion_lcRescale⟩

/-- **The `(1,3)` curvature tensor is invariant under constant rescaling**:
`R_{c²g}(u,v)w = R_g(u,v)w`. -/
theorem riemannCurvature_rescale (x : Rescale c M) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    tangentOf (riemannCurvature x u v w) =
      riemannCurvature (ofRescale x) (tangentOf u) (tangentOf v) (tangentOf w) := by
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) 1 (𝔼 n)
      (fun x : Rescale c M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [riemannCurvature_eq_of_isLeviCivitaConnection (lcRescale (n := n) M c)
    (isLeviCivitaConnection_rescale (c := c) (M := M)) x u v w]
  rfl

/-! ### Orthonormal frames: `v ↦ c v` is a linear isometry `(T_x M, c² g) → (T_x M, g)` -/

/-- The identity `T_x M → T_x(Rescale c M)`. -/
def tangentTo {x : Rescale c M} (v : TangentSpace 𝓘(ℝ, 𝔼 n) (ofRescale x)) :
    TangentSpace 𝓘(ℝ, 𝔼 n) x := v

variable (c) in
/-- `v ↦ c v`, a linear isometry from `T_x M` with `c² g` onto `T_x M` with `g`. -/
def tangentIsometry (x : Rescale c M) :
    TangentSpace 𝓘(ℝ, 𝔼 n) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, 𝔼 n) (ofRescale x) :=
  LinearEquiv.isometryOfInner
    { toFun := fun v ↦ c • tangentOf v
      invFun := fun w ↦ c⁻¹ • tangentTo w
      map_add' := fun v w ↦ smul_add c (tangentOf v) (tangentOf w)
      map_smul' := fun a v ↦ smul_comm c a (tangentOf v)
      left_inv := fun v ↦ by
        show c⁻¹ • c • v = v
        rw [smul_smul, inv_mul_cancel₀ hc.out.ne', one_smul]
      right_inv := fun w ↦ by
        show c • c⁻¹ • w = w
        rw [smul_smul, mul_inv_cancel₀ hc.out.ne', one_smul] }
    (fun v w ↦ by
      show inner ℝ (c • tangentOf v) (c • tangentOf w) = inner ℝ v w
      rw [inner_rescale, real_inner_smul_left, real_inner_smul_right]; ring)

theorem tangentIsometry_apply (x : Rescale c M) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    tangentIsometry c x v = c • tangentOf v := rfl

theorem riemannCurvature_smul_smul_middle (y : M) (a : ℝ) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) y) :
    riemannCurvature y u (a • v) (a • w) = (a * a) • riemannCurvature y u v w := by
  show curvVec (E := 𝔼 n) y u (a • v) (a • w) = (a * a) • curvVec (E := 𝔼 n) y u v w
  rw [curvVec_smul_middle, curvVec_smul_right, smul_smul]

theorem riemannCurvature_smul_left (y : M) (a : ℝ) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) y) :
    riemannCurvature y (a • u) v w = a • riemannCurvature y u v w :=
  curvVec_smul_left (E := 𝔼 n) a u v w

theorem inner_riemannCurvature_rescale (x : Rescale c M) (a b d e : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    inner ℝ (riemannCurvature x a b d) e =
      c ^ 2 * inner ℝ (riemannCurvature (ofRescale x) (tangentOf a) (tangentOf b) (tangentOf d))
        (tangentOf e) := by
  rw [inner_rescale, riemannCurvature_rescale]

/-- The Ricci sum of `c² g` in an orthonormal frame `e` equals the Ricci sum of `g` in the
orthonormal frame `c e`. -/
theorem sum_inner_riemannCurvature_rescale (x : Rescale c M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    ∑ i, inner ℝ (riemannCurvature x v (e i) (e i)) v =
      ∑ i, inner ℝ (riemannCurvature (ofRescale x) (tangentOf v)
        (e.map (tangentIsometry c x) i) (e.map (tangentIsometry c x) i)) (tangentOf v) := by
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [OrthonormalBasis.map_apply, tangentIsometry_apply, riemannCurvature_smul_smul_middle,
    real_inner_smul_left, inner_riemannCurvature_rescale, sq]

/-- The Definition 1.1 sum of `c² g` in an orthonormal frame `e` is `c⁻²` times that of `g` in the
orthonormal frame `c e`. -/
theorem intermediateSum_rescale (x : Rescale c M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) (r : ℕ) :
    intermediateSum x e r =
      (c ^ 2)⁻¹ * intermediateSum (ofRescale x) (e.map (tangentIsometry c x)) r := by
  simp only [intermediateSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, tangentIsometry_apply,
    tangentIsometry_apply, riemannCurvature_smul_smul_middle, riemannCurvature_smul_left,
    smul_smul, real_inner_smul_left, real_inner_smul_right, inner_riemannCurvature_rescale]
  have hc0 : c ≠ 0 := hc.out.ne'
  field_simp

theorem map_map_symm {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V ≃ₗᵢ[ℝ] W)
    (f : OrthonormalBasis (Fin n) ℝ W) : (f.map L.symm).map L = f :=
  DFunLike.coe_injective (funext fun i ↦ by simp)

/-- Mapping adapted frames along a linear isometry. -/
theorem isAdapted_map {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V ≃ₗᵢ[ℝ] W)
    {e : OrthonormalBasis (Fin n) ℝ V} {S : Submodule ℝ V} {r : ℕ}
    (h : ∀ a : Fin n, (a.val < r → e a ∈ S) ∧ (r ≤ a.val → e a ∈ Sᗮ)) :
    ∀ a : Fin n, (a.val < r → e.map L a ∈ S.map (L.toLinearEquiv : V →ₗ[ℝ] W)) ∧
      (r ≤ a.val → e.map L a ∈ (S.map (L.toLinearEquiv : V →ₗ[ℝ] W))ᗮ) := by
  intro a
  refine ⟨fun ha ↦ Submodule.mem_map_of_mem ((h a).1 ha), fun ha ↦ ?_⟩
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨w, hw, rfl⟩
  rw [OrthonormalBasis.map_apply]
  show inner ℝ (L w) (L (e a)) = 0
  rw [LinearIsometryEquiv.inner_map_map]
  exact (Submodule.mem_orthogonal _ _).1 ((h a).2 ha) w hw

theorem sum_inner_riemannCurvature_rescale_symm (x : Rescale c M)
    (f : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (ofRescale x)))
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) (ofRescale x)) :
    ∑ i, inner ℝ (riemannCurvature x (tangentTo v) (f.map (tangentIsometry c x).symm i)
        (f.map (tangentIsometry c x).symm i)) (tangentTo v) =
      ∑ i, inner ℝ (riemannCurvature (ofRescale x) v (f i) (f i)) v := by
  rw [sum_inner_riemannCurvature_rescale, map_map_symm]; rfl

theorem intermediateSum_rescale_symm (x : Rescale c M)
    (f : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) (ofRescale x))) (r : ℕ) :
    intermediateSum x (f.map (tangentIsometry c x).symm) r =
      (c ^ 2)⁻¹ * intermediateSum (ofRescale x) f r := by
  rw [intermediateSum_rescale, map_map_symm]

/-- **Ricci scaling**: `Ric_{c²g} ≥ (κ/c²) c² g` iff `Ric_g ≥ κ g`. -/
theorem ricciGE_rescale_iff (κ : ℝ) :
    RicciGE n (Rescale c M) (κ / c ^ 2) ↔ RicciGE n M κ := by
  have hc0 : c ≠ 0 := hc.out.ne'
  constructor
  · intro h y f v
    have hx := h (toRescale c y) (f.map (tangentIsometry (n := n) c (toRescale c y)).symm)
      (tangentTo (x := toRescale c y) v)
    have e := sum_inner_riemannCurvature_rescale_symm (n := n) (toRescale c y) f v
    have hn := norm_rescale (toRescale c y) (tangentTo (x := toRescale c y) v)
    calc κ * ‖v‖ ^ 2 = κ / c ^ 2 * (c * ‖v‖) ^ 2 := by field_simp
      _ = κ / c ^ 2 * ‖tangentTo (x := toRescale c y) v‖ ^ 2 := by rw [hn]; rfl
      _ ≤ _ := hx
      _ = _ := e
  · intro h x e v
    have hy := h (ofRescale x) (e.map (tangentIsometry c x)) (tangentOf v)
    rw [sum_inner_riemannCurvature_rescale, norm_rescale]
    calc κ / c ^ 2 * (c * ‖tangentOf v‖) ^ 2 = κ * ‖tangentOf v‖ ^ 2 := by field_simp
      _ ≤ _ := hy

/-- **Intermediate curvature scaling**: `C_r(c² g) ≥ k / c²` iff `C_r(g) ≥ k`. -/
theorem intermediateCurvatureGE_rescale_iff (r : ℕ) (k : ℝ) :
    IntermediateCurvatureGE n (Rescale c M) r (k / c ^ 2) ↔ IntermediateCurvatureGE n M r k := by
  have hc2 : 0 < c ^ 2 := pow_pos hc.out 2
  have hc0 : c ≠ 0 := hc.out.ne'
  constructor
  · intro h y W hW f hf
    have hA := isAdapted_map (tangentIsometry (n := n) c (toRescale c y)).symm hf
    have hx := h (toRescale c y) _ ((LinearEquiv.finrank_map_eq _ W).trans hW) _ hA
    have e := intermediateSum_rescale_symm (n := n) (toRescale c y) f r
    have hx' : k / c ^ 2 ≤ (c ^ 2)⁻¹ * intermediateSum y f r := hx.trans_eq e
    rw [div_le_iff₀ hc2] at hx'
    calc k ≤ (c ^ 2)⁻¹ * intermediateSum y f r * c ^ 2 := hx'
      _ = intermediateSum y f r := by field_simp
  · intro h x W hW e he
    have hA := isAdapted_map (tangentIsometry (n := n) c x) he
    have hy := h (ofRescale x) _ ((LinearEquiv.finrank_map_eq _ W).trans hW) _ hA
    rw [intermediateSum_rescale, div_le_iff₀ hc2]
    calc k ≤ intermediateSum (ofRescale x) (e.map (tangentIsometry c x)) r := hy
      _ = (c ^ 2)⁻¹ * intermediateSum (ofRescale x) (e.map (tangentIsometry c x)) r * c ^ 2 := by
        field_simp

/-! ### The Riemannian volume -/

/-- **Gram matrix scaling**: in every preferred chart, `g̃_ij = c² g_ij`. -/
theorem chartGram_rescale (x : Rescale c M) (y : 𝔼 n) :
    chartGram x y = (c ^ 2) • chartGram (ofRescale x) y := by
  ext i j
  exact inner_rescale _ _ _

theorem sqrt_det_chartGram_rescale (x : Rescale c M) (y : 𝔼 n) :
    √(chartGram x y).det = c ^ n * √(chartGram (ofRescale x) y).det := by
  have h : (c ^ 2) ^ n = (c ^ n) ^ 2 := by ring
  rw [chartGram_rescale, Matrix.det_smul, Fintype.card_fin, h, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg hc.out.le n)]

variable (n c) in
/-- The Riemannian volume of `c² g`: `cⁿ μ`, transported to `Rescale c M`. -/
def rescaleMeasure [MeasurableSpace M] (μ : Measure M) : Measure (Rescale c M) :=
  ENNReal.ofReal (c ^ n) • μ.map (toRescale c)

theorem rescaleMeasure_apply [MeasurableSpace M] (μ : Measure M) {A : Set (Rescale c M)}
    (hA : MeasurableSet A) :
    rescaleMeasure n c μ A = ENNReal.ofReal (c ^ n) * μ (toRescale c ⁻¹' A) := by
  rw [rescaleMeasure, smul_apply, Measure.map_apply measurable_toRescale hA, smul_eq_mul]

theorem rescaleMeasure_preimage [MeasurableSpace M] (μ : Measure M) {s : Set M}
    (hs : MeasurableSet s) :
    rescaleMeasure n c μ (ofRescale ⁻¹' s) = ENNReal.ofReal (c ^ n) * μ s :=
  rescaleMeasure_apply μ (measurable_ofRescale hs)

/-- Volumes of balls: `Vol_{c²g} B_{cr}(p) = cⁿ Vol_g B_r(p)`. -/
theorem rescaleMeasure_eball [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (p : M) (r : ℝ) :
    rescaleMeasure n c μ (Metric.eball (toRescale c p) (ENNReal.ofReal (c * r))) =
      ENNReal.ofReal (c ^ n) * μ (Metric.eball p (ENNReal.ofReal r)) := by
  rw [rescaleMeasure_apply μ Metric.isOpen_eball.measurableSet,
    toRescale_preimage_eball_ofReal p r]

/-- Volumes of closed balls: `Vol_{c²g} B̄_{cr}(p) = cⁿ Vol_g B̄_r(p)`. -/
theorem rescaleMeasure_closedEBall [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (p : M)
    (r : ℝ) :
    rescaleMeasure n c μ (Metric.closedEBall (toRescale c p) (ENNReal.ofReal (c * r))) =
      ENNReal.ofReal (c ^ n) * μ (Metric.closedEBall p (ENNReal.ofReal r)) := by
  rw [rescaleMeasure_apply μ Metric.isClosed_closedEBall.measurableSet,
    toRescale_preimage_closedEBall_ofReal p r]

/-- **Volume scaling**: if `μ` is the Riemannian volume of `g`, then `cⁿ μ` is the Riemannian volume
of `c² g`. -/
theorem isRiemannianVolume_rescale [MeasurableSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) : IsRiemannianVolume n (Rescale c M) (rescaleMeasure n c μ) := by
  intro x A hA hAs
  rw [rescaleMeasure_apply μ hA, hμ (ofRescale x) (toRescale c ⁻¹' A) (measurable_toRescale hA) hAs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hset : (extChartAt 𝓘(ℝ, 𝔼 n) x) '' A =
      (extChartAt 𝓘(ℝ, 𝔼 n) (ofRescale x)) '' (toRescale c ⁻¹' A) := rfl
  rw [hset]
  refine lintegral_congr fun y ↦ ?_
  rw [sqrt_det_chartGram_rescale, ENNReal.ofReal_mul (pow_nonneg hc.out.le n)]

end Rescale

end IntermediateCurvature
