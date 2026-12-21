module

public import IntermediateCurvature.Foundations.LeviCivitaSmooth
public import IntermediateCurvature.Foundations.LieBracketFunction
public import IntermediateCurvature.Foundations.CurvatureAlgebra

/-!
# The Riemann curvature tensor of the Levi-Civita connection

For vector fields `X Y Z` on a boundaryless Riemannian manifold modelled on `E`, the field formula
`R(X,Y)Z = ∇_X∇_Y Z - ∇_Y∇_X Z - ∇_[X,Y] Z` at `x` (`curvField`), built from Mathlib's
`CovariantDerivative.leviCivitaConnection`, satisfies for fields `C²` at `x`:

* antisymmetry in `(X, Y)` (`curvField_antisymm`, no hypotheses);
* metric skewness `⟪R(X,Y)Z, W⟫ = -⟪R(X,Y)W, Z⟫` (`inner_curvField_skew`: metric compatibility
  and `X(Yf) - Y(Xf) = [X,Y]f`);
* the first Bianchi identity (`curvField_bianchi`: torsion-freeness and the Jacobi identity).

These three identities alone (no linearity) give pair symmetry, hence that `R(X,Y)Z` at `x`
depends only on `X x, Y x, Z x` (`curvField_eq_curvVec`). On tangent vectors, `curvVec x u v w`
evaluates the formula on the canonical extensions `FiberBundle.extend`; it is trilinear and an
algebraic curvature tensor (`curvTensor`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter VectorField FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

variable (M) in
/-- The curvature field formula `R(X,Y)Z = ∇_X∇_Y Z - ∇_Y∇_X Z - ∇_[X,Y] Z` at `x`, for the
Levi-Civita connection `CovariantDerivative.leviCivitaConnection`. -/
def curvField (X Y Z : Π y : M, TangentSpace 𝓘(ℝ, E) y) (x : M) : TangentSpace 𝓘(ℝ, E) x :=
  cov (fun y ↦ cov Z y (Y y)) x (X x) - cov (fun y ↦ cov Z y (X y)) x (Y x) -
    cov Z x (mlieBracket 𝓘(ℝ, E) X Y x)

/-! ### Smoothness bookkeeping -/

section Smooth

variable {x : M}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma IsC2.mdiff {X : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hX : CMDiffAt 2 (T% X) x) :
    MDiffAt (T% X) x :=
  hX.mdifferentiableAt two_ne_zero

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma IsC2.eventually_mdiff {X : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hX : CMDiffAt 2 (T% X) x) :
    ∀ᶠ y in 𝓝 x, MDiffAt (T% X) y := by
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hX] with y hy
  exact hy.mdifferentiableAt two_ne_zero

/-- `∇_A B` is `C¹` at `x` for `A B` that are `C²` at `x`. -/
lemma IsC2.cov {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hA : CMDiffAt 2 (T% A) x)
    (hB : CMDiffAt 2 (T% B) x) : CMDiffAt 1 (T% (fun y ↦ cov B y (A y))) x :=
  contMDiffAt_leviCivitaConnection (I := 𝓘(ℝ, E)) (k := 1) (hA.of_le (by norm_num))
    (hB.of_le (by norm_num))

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- `[A, B]` is `C¹` at `x` for `A B` that are `C²` at `x`. -/
lemma IsC2.bracket {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hA : CMDiffAt 2 (T% A) x)
    (hB : CMDiffAt 2 (T% B) x) : CMDiffAt 1 (T% (mlieBracket 𝓘(ℝ, E) A B)) x := by
  have : IsManifold 𝓘(ℝ, E) (((2 : ℕ∞) : ℕ∞ω) + 1) M :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  exact ContMDiffAt.mlieBracket_vectorField (m := 1) (n := 2) hA hB
    (by simp [minSmoothness_of_isRCLikeNormedField, one_add_one_eq_two])

end Smooth

/-! ### Algebraic facts about the connection -/

section Connection

variable {x : M}

lemma cov_sub_apply {S T : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hS : MDiffAt (T% S) x)
    (hT : MDiffAt (T% T) x) (v : TangentSpace 𝓘(ℝ, E) x) :
    cov (fun y ↦ S y - T y) x v = cov S x v - cov T x v := by
  have hD : MDiffAt (T% (fun y ↦ S y - T y)) x := mdifferentiableAt_sub_section hS hT
  have h := (cov).isCovariantDerivativeOnUniv.add hD hT
  have hST : ((fun y ↦ S y - T y) + T) = S := by ext y; simp
  rw [hST] at h
  rw [h]
  simp

/-- Torsion-freeness of the Levi-Civita connection. -/
lemma cov_sub_cov_eq_mlieBracket {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y} {y : M}
    (hA : MDiffAt (T% A) y) (hB : MDiffAt (T% B) y) :
    cov B y (A y) - cov A y (B y) = mlieBracket 𝓘(ℝ, E) A B y :=
  ((cov).torsion_eq_zero_iff.mp
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E))) hA hB

/-- `∇_V (∇_A B - ∇_B A) = ∇_V [A, B]` at `x`, for `A B` that are `C²` at `x`. -/
lemma cov_torsion_field {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hA : CMDiffAt 2 (T% A) x) (hB : CMDiffAt 2 (T% B) x) (v : TangentSpace 𝓘(ℝ, E) x) :
    cov (fun y ↦ cov B y (A y)) x v - cov (fun y ↦ cov A y (B y)) x v =
      cov (mlieBracket 𝓘(ℝ, E) A B) x v := by
  have h1 := (IsC2.cov hA hB).mdifferentiableAt one_ne_zero
  have h2 := (IsC2.cov hB hA).mdifferentiableAt one_ne_zero
  have h3 := (IsC2.bracket hA hB).mdifferentiableAt one_ne_zero
  rw [← cov_sub_apply h1 h2]
  have hev : (fun y ↦ cov B y (A y) - cov A y (B y)) =ᶠ[𝓝 x] mlieBracket 𝓘(ℝ, E) A B := by
    filter_upwards [IsC2.eventually_mdiff hA, IsC2.eventually_mdiff hB] with y hAy hBy
    exact cov_sub_cov_eq_mlieBracket hAy hBy
  have hD : MDiffAt (T% (fun y ↦ cov B y (A y) - cov A y (B y))) x :=
    mdifferentiableAt_sub_section h1 h2
  rw [(cov).isCovariantDerivativeOn.congr_of_eventuallyEq hD h3 Filter.univ_mem hev]

end Connection

/-! ### The three identities -/

section Identities

variable {x : M}

/-- Antisymmetry `R(X,Y)Z = -R(Y,X)Z`. -/
theorem curvField_antisymm (X Y Z : Π y : M, TangentSpace 𝓘(ℝ, E) y) (x : M) :
    curvField M X Y Z x = -curvField M Y X Z x := by
  simp only [curvField]
  rw [mlieBracket_swap_apply (V := Y), map_neg]
  abel

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Jacobi identity** at a point in cyclic form. -/
lemma mlieBracket_cyclic {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    mlieBracket 𝓘(ℝ, E) X (mlieBracket 𝓘(ℝ, E) Y Z) x +
      mlieBracket 𝓘(ℝ, E) Y (mlieBracket 𝓘(ℝ, E) Z X) x +
      mlieBracket 𝓘(ℝ, E) Z (mlieBracket 𝓘(ℝ, E) X Y) x = 0 := by
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 3) M :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  have hm : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  have J := leibniz_identity_mlieBracket_apply (hX.of_le hm) (hY.of_le hm) (hZ.of_le hm)
  have hZX := (IsC2.bracket hZ hX).mdifferentiableAt one_ne_zero
  have h1 : mlieBracket 𝓘(ℝ, E) (mlieBracket 𝓘(ℝ, E) X Y) Z x =
      -mlieBracket 𝓘(ℝ, E) Z (mlieBracket 𝓘(ℝ, E) X Y) x := mlieBracket_swap_apply
  have h2 : mlieBracket 𝓘(ℝ, E) Y (mlieBracket 𝓘(ℝ, E) X Z) x =
      -mlieBracket 𝓘(ℝ, E) Y (mlieBracket 𝓘(ℝ, E) Z X) x := by
    rw [mlieBracket_swap (V := X) (W := Z), ← neg_one_smul ℝ (mlieBracket 𝓘(ℝ, E) Z X),
      mlieBracket_const_smul_right hZX, neg_one_smul]
  rw [J, h1, h2]
  abel

/-- **First Bianchi identity** `R(X,Y)Z + R(Y,Z)X + R(Z,X)Y = 0` for fields `C²` at `x`. -/
theorem curvField_bianchi {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    curvField M X Y Z x + curvField M Y Z X x + curvField M Z X Y x = 0 := by
  have t1 := cov_sub_cov_eq_mlieBracket (IsC2.mdiff hX)
    ((IsC2.bracket hY hZ).mdifferentiableAt one_ne_zero)
  have t2 := cov_sub_cov_eq_mlieBracket (IsC2.mdiff hY)
    ((IsC2.bracket hZ hX).mdifferentiableAt one_ne_zero)
  have t3 := cov_sub_cov_eq_mlieBracket (IsC2.mdiff hZ)
    ((IsC2.bracket hX hY).mdifferentiableAt one_ne_zero)
  have h1 := cov_torsion_field hY hZ (X x)
  have h2 := cov_torsion_field hZ hX (Y x)
  have h3 := cov_torsion_field hX hY (Z x)
  calc curvField M X Y Z x + curvField M Y Z X x + curvField M Z X Y x
      = (cov (mlieBracket 𝓘(ℝ, E) Y Z) x (X x) - cov X x (mlieBracket 𝓘(ℝ, E) Y Z x)) +
        (cov (mlieBracket 𝓘(ℝ, E) Z X) x (Y x) - cov Y x (mlieBracket 𝓘(ℝ, E) Z X x)) +
        (cov (mlieBracket 𝓘(ℝ, E) X Y) x (Z x) - cov Z x (mlieBracket 𝓘(ℝ, E) X Y x)) := by
        rw [← h1, ← h2, ← h3]; simp only [curvField]; abel
    _ = 0 := by rw [t1, t2, t3]; exact mlieBracket_cyclic hX hY hZ

/-- Metric compatibility of the Levi-Civita connection at a point. -/
lemma mvfderiv_inner_eq_cov (V : Π y : M, TangentSpace 𝓘(ℝ, E) y)
    {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y} {y : M}
    (hA : MDiffAt (T% A) y) (hB : MDiffAt (T% B) y) :
    mvfderiv 𝓘(ℝ, E) (fun z ↦ ⟪A z, B z⟫) y (V y) =
      ⟪cov A y (V y), B y⟫ + ⟪A y, cov B y (V y)⟫ :=
  (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)).mvfderiv_inner_eq V hA hB

/-- **Metric skewness** `⟪R(X,Y)Z, W⟫ + ⟪Z, R(X,Y)W⟫ = 0` for fields `C²` at `x`. -/
theorem inner_curvField_add_inner_curvField {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x)
    (hW : CMDiffAt 2 (T% W) x) :
    ⟪curvField M X Y Z x, W x⟫ + ⟪Z x, curvField M X Y W x⟫ = 0 := by
  have hg : CMDiffAt 2 (fun z ↦ ⟪Z z, W z⟫) x := ContMDiffAt.inner_bundle
    (h := IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)) hZ hW
  -- `V ⟪Z, W⟫ = ⟪∇_V Z, W⟫ + ⟪Z, ∇_V W⟫` near `x`, then differentiate along `U`
  have hsecond : ∀ {U V : Π y : M, TangentSpace 𝓘(ℝ, E) y}, CMDiffAt 2 (T% U) x →
      CMDiffAt 2 (T% V) x →
      mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ ⟪Z z, W z⟫) y (V y)) x (U x) =
        ⟪cov (fun y ↦ cov Z y (V y)) x (U x), W x⟫ + ⟪cov Z x (V x), cov W x (U x)⟫ +
        (⟪cov Z x (U x), cov W x (V x)⟫ + ⟪Z x, cov (fun y ↦ cov W y (V y)) x (U x)⟫) := by
    intro U V hU hV
    have hZV := (IsC2.cov hV hZ).mdifferentiableAt one_ne_zero
    have hWV := (IsC2.cov hV hW).mdifferentiableAt one_ne_zero
    have hev : (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ ⟪Z z, W z⟫) y (V y)) =ᶠ[𝓝 x]
        (fun y ↦ ⟪cov Z y (V y), W y⟫ + ⟪Z y, cov W y (V y)⟫) := by
      filter_upwards [IsC2.eventually_mdiff hZ, IsC2.eventually_mdiff hW] with y hZy hWy
      exact mvfderiv_inner_eq_cov V hZy hWy
    rw [mvfderiv_congr_of_eventuallyEq hev]
    have ha : MDiffAt (fun y ↦ ⟪cov Z y (V y), W y⟫) x :=
      MDifferentiableAt.inner_bundle hZV (IsC2.mdiff hW)
    have hb : MDiffAt (fun y ↦ ⟪Z y, cov W y (V y)⟫) x :=
      MDifferentiableAt.inner_bundle (IsC2.mdiff hZ) hWV
    rw [mvfderiv_fun_add ha hb]
    simp only [add_apply]
    rw [mvfderiv_inner_eq_cov U hZV (IsC2.mdiff hW), mvfderiv_inner_eq_cov U (IsC2.mdiff hZ) hWV]
  have hXY := hsecond hX hY
  have hYX := hsecond hY hX
  have hbr := mvfderiv_inner_eq_cov (mlieBracket 𝓘(ℝ, E) X Y) (IsC2.mdiff hZ) (IsC2.mdiff hW)
  have hLie := mvfderiv_mvfderiv_sub_eq_mlieBracket hg (IsC2.mdiff hX) (IsC2.mdiff hY)
  simp only [curvField, inner_sub_left, inner_sub_right]
  rw [hXY, hYX, hbr] at hLie
  linarith

/-- **Metric skewness** `⟪R(X,Y)Z, W⟫ = -⟪R(X,Y)W, Z⟫` for fields `C²` at `x`. -/
theorem inner_curvField_skew {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x)
    (hW : CMDiffAt 2 (T% W) x) :
    ⟪curvField M X Y Z x, W x⟫ = -⟪curvField M X Y W x, Z x⟫ := by
  have := inner_curvField_add_inner_curvField hX hY hZ hW
  have h2 := real_inner_comm (curvField M X Y W x) (Z x)
  linarith

/-- **Pair symmetry** `⟪R(X,Y)Z, W⟫ = ⟪R(Z,W)X, Y⟫` for fields `C²` at `x`, from the three
identities alone. -/
theorem inner_curvField_pair_symm {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x)
    (hW : CMDiffAt 2 (T% W) x) :
    ⟪curvField M X Y Z x, W x⟫ = ⟪curvField M Z W X x, Y x⟫ :=
  pair_symm_of_identities (T := {V : Π y : M, TangentSpace 𝓘(ℝ, E) y // CMDiffAt 2 (T% V) x})
    (fun a b c d ↦ ⟪curvField M a.1 b.1 c.1 x, d.1 x⟫)
    (fun a b c d ↦ by rw [curvField_antisymm, inner_neg_left])
    (fun a b c d ↦ inner_curvField_skew a.2 b.2 c.2 d.2)
    (fun a b c d ↦ by
      rw [← inner_add_left, ← inner_add_left, curvField_bianchi a.2 b.2 c.2, inner_zero_left])
    ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ ⟨W, hW⟩

/-- **Tensoriality.** `⟪R(X,Y)Z, W⟫` at `x` depends only on `X x, Y x, Z x` for fields `C²` at
`x`. -/
theorem inner_curvField_congr {X Y Z W X' Y' Z' : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x)
    (hW : CMDiffAt 2 (T% W) x) (hX' : CMDiffAt 2 (T% X') x) (hY' : CMDiffAt 2 (T% Y') x)
    (hZ' : CMDiffAt 2 (T% Z') x) (hXX : X x = X' x) (hYY : Y x = Y' x) (hZZ : Z x = Z' x) :
    ⟪curvField M X Y Z x, W x⟫ = ⟪curvField M X' Y' Z' x, W x⟫ := by
  have e1 : ⟪curvField M X Y Z x, W x⟫ = ⟪curvField M X' Y Z x, W x⟫ := by
    rw [inner_curvField_pair_symm hX hY hZ hW, inner_curvField_skew hZ hW hX hY, hXX,
      ← inner_curvField_skew hZ hW hX' hY, ← inner_curvField_pair_symm hX' hY hZ hW]
  have e2 : ⟪curvField M X' Y Z x, W x⟫ = ⟪curvField M X' Y' Z x, W x⟫ := by
    rw [curvField_antisymm, inner_neg_left, inner_curvField_pair_symm hY hX' hZ hW,
      inner_curvField_skew hZ hW hY hX', neg_neg, hYY, inner_curvField_pair_symm hX' hY' hZ hW]
  have e3 : ⟪curvField M X' Y' Z x, W x⟫ = ⟪curvField M X' Y' Z' x, W x⟫ := by
    rw [inner_curvField_skew hX' hY' hZ hW, hZZ, ← inner_curvField_skew hX' hY' hZ' hW]
  rw [e1, e2, e3]

end Identities

/-! ### The curvature tensor on tangent vectors -/

section Tensor

variable (x : M)

/-- `R(u,v)w` at `x`, evaluated on the canonical extensions `FiberBundle.extend` of `u v w`
(literally the body of `riemannCurvature`). -/
def curvVec (u v w : TangentSpace 𝓘(ℝ, E) x) : TangentSpace 𝓘(ℝ, E) x :=
  let X := extend E u
  let Y := extend E v
  let Z := extend E w
  cov (fun y ↦ cov Z y (Y y)) x u - cov (fun y ↦ cov Z y (X y)) x v -
    cov Z x (mlieBracket 𝓘(ℝ, E) X Y x)

lemma curvVec_eq_curvField (u v w : TangentSpace 𝓘(ℝ, E) x) :
    curvVec x u v w = curvField M (extend E u) (extend E v) (extend E w) x := by
  simp only [curvVec, curvField, extend_apply_self]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
lemma contMDiffAt_extend_two (u : TangentSpace 𝓘(ℝ, E) x) :
    CMDiffAt 2 (T% (extend E u)) x :=
  contMDiffAt_extend 𝓘(ℝ, E) E u

variable {x}

lemma curvVec_antisymm (u v w : TangentSpace 𝓘(ℝ, E) x) :
    curvVec x u v w = -curvVec x v u w := by
  rw [curvVec_eq_curvField, curvVec_eq_curvField, curvField_antisymm]

lemma curvVec_bianchi (u v w : TangentSpace 𝓘(ℝ, E) x) :
    curvVec x u v w + curvVec x v w u + curvVec x w u v = 0 := by
  rw [curvVec_eq_curvField, curvVec_eq_curvField, curvVec_eq_curvField]
  exact curvField_bianchi (contMDiffAt_extend_two x u) (contMDiffAt_extend_two x v)
    (contMDiffAt_extend_two x w)

lemma inner_curvVec_skew (u v w z : TangentSpace 𝓘(ℝ, E) x) :
    ⟪curvVec x u v w, z⟫ = -⟪curvVec x u v z, w⟫ := by
  rw [curvVec_eq_curvField, curvVec_eq_curvField]
  have h := inner_curvField_skew (contMDiffAt_extend_two x u) (contMDiffAt_extend_two x v)
    (contMDiffAt_extend_two x w) (contMDiffAt_extend_two x z)
  simpa only [extend_apply_self] using h

lemma inner_curvVec_pair_symm (u v w z : TangentSpace 𝓘(ℝ, E) x) :
    ⟪curvVec x u v w, z⟫ = ⟪curvVec x w z u, v⟫ :=
  pair_symm_of_identities (fun a b c d ↦ ⟪curvVec x a b c, d⟫)
    (fun a b c d ↦ by rw [curvVec_antisymm, inner_neg_left])
    (fun a b c d ↦ inner_curvVec_skew a b c d)
    (fun a b c d ↦ by
      rw [← inner_add_left, ← inner_add_left, curvVec_bianchi, inner_zero_left])
    u v w z

lemma inner_curvVec_eq (u v w z : TangentSpace 𝓘(ℝ, E) x) :
    ⟪curvVec x u v w, z⟫ = -⟪curvVec x w z v, u⟫ := by
  rw [inner_curvVec_pair_symm, inner_curvVec_skew]

lemma curvVec_add_left (u u' v w : TangentSpace 𝓘(ℝ, E) x) :
    curvVec x (u + u') v w = curvVec x u v w + curvVec x u' v w := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_add_left, inner_curvVec_eq, inner_curvVec_eq u, inner_curvVec_eq u',
    inner_add_right]
  ring

lemma curvVec_smul_left (c : ℝ) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    curvVec x (c • u) v w = c • curvVec x u v w := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [real_inner_smul_left, inner_curvVec_eq, inner_curvVec_eq u, real_inner_smul_right]
  ring

lemma curvVec_add_middle (u v v' w : TangentSpace 𝓘(ℝ, E) x) :
    curvVec x u (v + v') w = curvVec x u v w + curvVec x u v' w := by
  rw [curvVec_antisymm, curvVec_add_left, curvVec_antisymm v, curvVec_antisymm v']
  abel

lemma curvVec_smul_middle (c : ℝ) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    curvVec x u (c • v) w = c • curvVec x u v w := by
  rw [curvVec_antisymm, curvVec_smul_left, curvVec_antisymm v, smul_neg, neg_neg]

lemma curvVec_add_right (u v w w' : TangentSpace 𝓘(ℝ, E) x) :
    curvVec x u v (w + w') = curvVec x u v w + curvVec x u v w' := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_add_left, inner_curvVec_skew, inner_curvVec_skew u v w,
    inner_curvVec_skew u v w', inner_add_right]
  ring

lemma curvVec_smul_right (c : ℝ) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    curvVec x u v (c • w) = c • curvVec x u v w := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [real_inner_smul_left, inner_curvVec_skew, inner_curvVec_skew u v w,
    real_inner_smul_right]
  ring

variable (x) in
/-- The Riemann curvature of the Levi-Civita connection at `x` as an algebraic curvature tensor
on `T_xM`. -/
def curvTensor : AlgCurvatureTensor (TangentSpace 𝓘(ℝ, E) x) where
  toFun := LinearMap.mk₂ ℝ
    (fun u v ↦
      { toFun := curvVec x u v
        map_add' := curvVec_add_right u v
        map_smul' := fun c w ↦ curvVec_smul_right c u v w })
    (fun u u' v ↦ LinearMap.ext fun w ↦ curvVec_add_left u u' v w)
    (fun c u v ↦ LinearMap.ext fun w ↦ curvVec_smul_left c u v w)
    (fun u v v' ↦ LinearMap.ext fun w ↦ curvVec_add_middle u v v' w)
    (fun c u v ↦ LinearMap.ext fun w ↦ curvVec_smul_middle c u v w)
  antisymm' u v w := curvVec_antisymm u v w
  skew' u v w z := inner_curvVec_skew u v w z
  bianchi' u v w := curvVec_bianchi u v w

@[simp]
lemma curvTensor_apply (u v w : TangentSpace 𝓘(ℝ, E) x) :
    curvTensor x u v w = curvVec x u v w := rfl

/-- **Tensoriality.** For fields `C²` at `x`, the field formula at `x` only depends on the values
`X x, Y x, Z x`. -/
theorem curvField_eq_curvVec {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    curvField M X Y Z x = curvVec x (X x) (Y x) (Z x) := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [curvVec_eq_curvField]
  have h := inner_curvField_congr hX hY hZ (contMDiffAt_extend_two x z)
    (contMDiffAt_extend_two x (X x)) (contMDiffAt_extend_two x (Y x))
    (contMDiffAt_extend_two x (Z x)) (by simp) (by simp) (by simp)
  simpa only [extend_apply_self] using h

end Tensor

end IntermediateCurvature
