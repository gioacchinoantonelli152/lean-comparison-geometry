module

public import RicciGeometry.Comparison.StratificationDefs
public import RicciGeometry.GromovHausdorff.BallFlatLimit
public import RicciGeometry.Cone.VolumeConeScale
public import RicciGeometry.Splitting.AlmostSplittingConnected

/-!
# Quantitative strata under blow-up

* `quantStratumInf C k η` — `Q^∞_η(C)`: the points `y` of `C` with
  `d_pGH(B_s(y), B_s((0,z))) ≥ η s` for all `Z`, `z` and **all** scales `s > 0`;
* `rescaledWithLpEquiv` (`Rescaled r (𝔼 m × Z) ≃ᵢ 𝔼 m × Rescaled r Z`),
  `pghEDist_eball_toRescaled_general` (ball distances scale by `r`);
* `mem_quantStratumInf_of_blowup`: `y_j ∈ S^k_{η, ρ_j}(X)` with `ρ_j / r_j → 0`,
  `r_j → 0` and `(X, r_j⁻¹ d, y_j) → (C, y)` weakly give `y ∈ Q^∞_η(C)`;
* `quantStratumInf_eq_empty_of_isometryEquiv`: `Q^∞_η(C) = ∅` if `C ≃ᵢ 𝔼 (k+1) × W`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped ENNReal Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `Q^∞_η(C)`: the points `y` such that for all `Z`, `z` and **all** scales
`s > 0`, `η s ≤ d_pGH(B_s(y), B_s((0,z)))` (balls in `C` and in `𝔼 (k+1) × Z`). -/
def quantStratumInf (C : Type w) [MetricSpace C] (k : ℕ) (η : ℝ) : Set C :=
  {y | ∀ (Z : Type w) [MetricSpace Z] (z : Z) (s : ℝ) (hs : 0 < s),
    ENNReal.ofReal (η * s) ≤
      pghEDist (EBall y s) (EBall (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), z)) s)
        (EBall.center y hs) (EBall.center _ hs)}

theorem quantStratumInf_subset_quantStratumAt {C : Type w} [MetricSpace C] {k : ℕ} {η : ℝ}
    (r : ℝ) : quantStratumInf C k η ⊆ quantStratumAt C k η r :=
  fun _ hy Z _ z s hs _ _ => hy Z z s hs

theorem quantStratumInf_mono_eta {C : Type w} [MetricSpace C] {k : ℕ} {η η' : ℝ}
    (h : η ≤ η') : quantStratumInf C k η' ⊆ quantStratumInf C k η := by
  intro y hy Z _ z s hs
  exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hs.le)) (hy Z z s hs)

/-! ### G1: rescaling of products and of ball distances -/

theorem withLp2_dist_eq {A : Type u} {B : Type v} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (p q : WithLp 2 (A × B)) : dist p q = √(dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div, Real.sqrt_eq_rpow]

/-- Product of isometries on the two factors of an `ℓ²` product. -/
def withLpProdCongr {E E' : Type u} {Z Z' : Type v} [MetricSpace E] [MetricSpace E']
    [MetricSpace Z] [MetricSpace Z'] (f : E ≃ᵢ E') (g : Z ≃ᵢ Z') :
    WithLp 2 (E × Z) ≃ᵢ WithLp 2 (E' × Z') where
  toFun p := WithLp.toLp 2 (f p.fst, g p.snd)
  invFun q := WithLp.toLp 2 (f.symm q.fst, g.symm q.snd)
  left_inv p := by
    show WithLp.toLp 2 (f.symm (f p.fst), g.symm (g p.snd)) = p
    simp only [IsometryEquiv.symm_apply_apply]
    rfl
  right_inv q := by
    show WithLp.toLp 2 (f (f.symm q.fst), g (g.symm q.snd)) = q
    simp only [IsometryEquiv.apply_symm_apply]
    rfl
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [withLp2_dist_eq, withLp2_dist_eq]
    simp [f.dist_eq, g.dist_eq]

/-- `Rescaled r (Rescaled r⁻¹ Z) ≃ᵢ Z`. -/
def rescaledInvEquiv {r : ℝ} (hr : 0 < r) (Z : Type v) [MetricSpace Z] :
    Rescaled r (Rescaled r⁻¹ Z) ≃ᵢ Z where
  toFun p := ofRescaled (ofRescaled p)
  invFun z := toRescaled r (toRescaled r⁻¹ z)
  left_inv p := rfl
  right_inv z := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [dist_rescaled hr, dist_rescaled (inv_pos.2 hr), inv_inv, ← mul_assoc,
      inv_mul_cancel₀ hr.ne', one_mul]

/-- **G1** (dilation of the Euclidean factor): `Rescaled r (𝔼 m × Z) ≃ᵢ 𝔼 m × Rescaled r Z`,
`(v, z) ↦ (r⁻¹ v, z)`. -/
def rescaledWithLpEquiv (m : ℕ) {r : ℝ} (hr : 0 < r) (Z : Type v) [MetricSpace Z] :
    Rescaled r (WithLp 2 ((𝔼 m) × Z)) ≃ᵢ WithLp 2 ((𝔼 m) × Rescaled r Z) where
  toFun p := WithLp.toLp 2 (r⁻¹ • (ofRescaled p).fst, toRescaled r (ofRescaled p).snd)
  invFun q := toRescaled r (WithLp.toLp 2 (r • q.fst, ofRescaled q.snd))
  left_inv p := by
    show toRescaled r (WithLp.toLp 2 (r • r⁻¹ • (ofRescaled p).fst, (ofRescaled p).snd)) = p
    rw [smul_inv_smul₀ hr.ne']
    rfl
  right_inv q := by
    show WithLp.toLp 2 (r⁻¹ • r • q.fst, q.snd) = q
    rw [inv_smul_smul₀ hr.ne']
    rfl
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    refine (withLp2_dist_eq _ _).trans ?_
    rw [dist_rescaled hr p q, withLp2_dist_eq]
    have h1 : dist (r⁻¹ • (ofRescaled p).fst) (r⁻¹ • (ofRescaled q).fst) =
        r⁻¹ * dist (ofRescaled p).fst (ofRescaled q).fst := by
      rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.2 hr).le]
    have h2 : dist (toRescaled r (ofRescaled p).snd) (toRescaled r (ofRescaled q).snd) =
        r⁻¹ * dist (ofRescaled p).snd (ofRescaled q).snd := dist_toRescaled hr _ _
    show √(dist (r⁻¹ • (ofRescaled p).fst) (r⁻¹ • (ofRescaled q).fst) ^ 2 +
      dist (toRescaled r (ofRescaled p).snd) (toRescaled r (ofRescaled q).snd) ^ 2) = _
    rw [h1, h2, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (inv_pos.2 hr).le]

/-- The ball-dilation data: `B_{sR}(x) → B_R(toRescaled s x)`. -/
theorem exists_eball_scale {X : Type u} [MetricSpace X] (x : X) {s R : ℝ} (hs : 0 < s)
    (hR : 0 < R) :
    ∃ φ : EBall x (s * R) → EBall (toRescaled s x) R, Function.Surjective φ ∧
      (∀ a b, dist a b = s * dist (φ a) (φ b)) ∧
      φ (EBall.center x (mul_pos hs hR)) = EBall.center _ hR := by
  have hmem : ∀ a : EBall x (s * R),
      toRescaled s a.1 ∈ eball (toRescaled s x) (ENNReal.ofReal R) := by
    intro a
    have ha : dist x a.1 < s * R := mem_eball_ofReal_iff.1 a.2
    rw [mem_eball_ofReal_iff, dist_toRescaled hs, inv_mul_lt_iff₀ hs]
    exact ha
  let φ : EBall x (s * R) → EBall (toRescaled s x) R := fun a ↦ ⟨toRescaled s a.1, hmem a⟩
  refine ⟨φ, ?_, ?_, rfl⟩
  · intro b
    have hb : dist (toRescaled s x) b.1 < R := mem_eball_ofReal_iff.1 b.2
    refine ⟨⟨ofRescaled b.1, ?_⟩, rfl⟩
    rw [mem_eball_ofReal_iff]
    have := dist_toRescaled hs x (ofRescaled b.1)
    rw [toRescaled_ofRescaled] at this
    rw [this, inv_mul_lt_iff₀ hs] at hb
    exact hb
  · intro a b
    rw [EBall.dist_eq, EBall.dist_eq]
    show dist a.1 b.1 = s * dist (toRescaled s a.1) (toRescaled s b.1)
    rw [dist_toRescaled hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

/-- **G1, scaling of ball distances**: the pointed GH distance of the balls of radius `s R` about
`x ∈ X` and `w ∈ W` is `s` times that of the balls of radius `R` about the same points in
`(X, s⁻¹ d)` and `(W, s⁻¹ d)`. -/
theorem pghEDist_eball_toRescaled_general {X : Type u} {W : Type v} [MetricSpace X]
    [MetricSpace W] (x : X) (w : W) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    pghEDist (EBall x (s * R)) (EBall w (s * R)) (EBall.center x (mul_pos hs hR))
      (EBall.center w (mul_pos hs hR)) =
      ENNReal.ofReal s * pghEDist (EBall (toRescaled s x) R) (EBall (toRescaled s w) R)
        (EBall.center _ hR) (EBall.center _ hR) := by
  obtain ⟨φ, hφs, hφd, hφc⟩ := exists_eball_scale x hs hR
  obtain ⟨ψ, hψs, hψd, hψc⟩ := exists_eball_scale w hs hR
  have h := pghEDist_eq_of_scale hs φ hφs hφd ψ hψs hψd (EBall.center x (mul_pos hs hR))
    (EBall.center w (mul_pos hs hR))
  rw [h, hφc, hψc]

/-- Approximate segments pass to `(X, r⁻¹ d)`. -/
theorem hasApproxSegments_rescaled {X : Type u} [MetricSpace X] (hX : HasApproxSegments X)
    {r : ℝ} (hr : 0 < r) : HasApproxSegments (Rescaled r X) := by
  intro x y a ha hay η hη
  have hxy := dist_rescaled hr x y
  have hay' : r * a ≤ dist (ofRescaled x) (ofRescaled y) := by
    rw [hxy] at hay
    exact (le_inv_mul_iff₀ hr).1 hay
  obtain ⟨z, hz1, hz2⟩ := hX (ofRescaled x) (ofRescaled y) (r * a) (by positivity) hay'
    (r * η) (by positivity)
  refine ⟨toRescaled r z, ?_, ?_⟩
  · rw [dist_rescaled hr]
    show r⁻¹ * dist (ofRescaled x) z ≤ a
    rw [inv_mul_le_iff₀ hr]
    exact hz1
  · rw [dist_rescaled hr, hxy]
    show r⁻¹ * dist z (ofRescaled y) ≤ r⁻¹ * dist (ofRescaled x) (ofRescaled y) - a + η
    calc r⁻¹ * dist z (ofRescaled y)
        ≤ r⁻¹ * (dist (ofRescaled x) (ofRescaled y) - r * a + r * η) :=
          mul_le_mul_of_nonneg_left hz2 (inv_pos.2 hr).le
      _ = r⁻¹ * dist (ofRescaled x) (ofRescaled y) - a + η := by field_simp

/-! ### G2: blow-up -/

/-- **G2.** Let `X`, `C` have approximate segments, `r_j > 0`, `r_j → 0`, `ρ_j / r_j → 0`, and
`y_j ∈ S^k_{η, ρ_j}(X)`. If `(X, r_j⁻¹ d, y_j) → (C, y)` weakly, then `y ∈ Q^∞_η(C)`.
(For `y_j ∈ ⋂_{ρ>0} S^k_{η,ρ}(X)` take `ρ_j = r_j²`, see `mem_quantStratumInf_of_blowup'`;
`y_j ∈ Q^∞_η(X)` also qualifies, by `quantStratumInf_subset_quantStratumAt`, so the same statement
covers iterated blow-ups of cones.) -/
theorem mem_quantStratumInf_of_blowup {X : Type w} {C : Type w} [MetricSpace X] [MetricSpace C]
    (hX : HasApproxSegments X) (hC : HasApproxSegments C) {k : ℕ} {η : ℝ} {r ρ : ℕ → ℝ}
    (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hρ : Tendsto (fun j ↦ ρ j / r j) atTop (𝓝 0)) {y : ℕ → X}
    (hy : ∀ j, y j ∈ quantStratumAt X k η (ρ j)) {y' : C}
    (h : PointedGHCloseConverges (X := fun j ↦ Rescaled (r j) X) (fun j ↦ toRescaled (r j) (y j))
      y') : y' ∈ quantStratumInf C k η := by
  intro Z _ z s hs
  by_contra hlt
  rw [not_le] at hlt
  set p0 : WithLp 2 ((𝔼 (k + 1)) × Z) := WithLp.toLp 2 (0, z) with hp0
  set b := pghEDist (EBall y' s) (EBall p0 s) (EBall.center y' hs) (EBall.center _ hs) with hb
  set a : ℕ → ℝ≥0∞ := fun j ↦ pghEDist (EBall (toRescaled (r j) (y j)) s) (EBall y' s)
    (EBall.center _ hs) (EBall.center _ hs) with ha
  have ha0 : Tendsto a atTop (𝓝 0) :=
    tendsto_pghEDist_eball_of_weak h (fun j ↦ hasApproxSegments_rescaled hX (hr j)) hC hs
  have hab : Tendsto (fun j ↦ a j + b) atTop (𝓝 (0 + b)) := ha0.add_const b
  rw [zero_add] at hab
  have h1 : ∀ᶠ j in atTop, a j + b < ENNReal.ofReal (η * s) :=
    hab.eventually (gt_mem_nhds hlt)
  have h2 : ∀ᶠ j in atTop, r j * s ≤ 1 := by
    filter_upwards [hr0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / s by positivity))] with j hj
    rw [le_div_iff₀ hs] at hj
    linarith
  have h3 : ∀ᶠ j in atTop, ρ j ≤ r j * s := by
    filter_upwards [hρ.eventually (ge_mem_nhds hs)] with j hj
    rw [div_le_iff₀ (hr j)] at hj
    linarith
  obtain ⟨j, hj1, hj2, hj3⟩ := (h1.and (h2.and h3)).exists
  have hrs : 0 < r j * s := mul_pos (hr j) hs
  set Z' : Type w := Rescaled (r j)⁻¹ Z with hZ'
  set z' : Z' := toRescaled (r j)⁻¹ z with hz'
  have key := hy j Z' z' (r j * s) hrs hj3 hj2
  rw [pghEDist_eball_toRescaled_general (y j) _ (hr j) hs] at key
  -- identify the second ball with the ball about `p0`
  set E : Rescaled (r j) (WithLp 2 ((𝔼 (k + 1)) × Z')) ≃ᵢ WithLp 2 ((𝔼 (k + 1)) × Z) :=
    (rescaledWithLpEquiv (k + 1) (hr j) Z').trans
      (withLpProdCongr (IsometryEquiv.refl _) (rescaledInvEquiv (hr j) Z)) with hE
  have hEp : E (toRescaled (r j) (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), z'))) = p0 := by
    simp [hE, hp0, rescaledWithLpEquiv, withLpProdCongr, rescaledInvEquiv, hz']
    exact ⟨rfl, rfl⟩
  have hcongr := pghEDist_congr (IsometryEquiv.refl (EBall (toRescaled (r j) (y j)) s))
    (EBall.isometryEquiv E hEp s) (EBall.center _ hs) (EBall.center _ hs)
  rw [EBall.isometryEquiv_center E hEp hs] at hcongr
  have hD : pghEDist (EBall (toRescaled (r j) (y j)) s)
      (EBall (toRescaled (r j) (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), z'))) s)
      (EBall.center _ hs) (EBall.center _ hs) < ENNReal.ofReal (η * s) := by
    rw [← hcongr]
    exact lt_of_le_of_lt (pghEDist_triangle _ (EBall.center y' hs) _) hj1
  have hlt2 := lt_of_le_of_lt key
    ((ENNReal.mul_lt_mul_iff_right (by simp [hr j]) ENNReal.ofReal_ne_top).2 hD)
  rw [← ENNReal.ofReal_mul (hr j).le] at hlt2
  refine lt_irrefl _ (lt_of_lt_of_le hlt2 (le_of_eq ?_))
  congr 1
  ring

/-- `G2` for blow-ups of points of `⋂_{ρ>0} S^k_{η,ρ}(X)` (`ρ_j = r_j²`). -/
theorem mem_quantStratumInf_of_blowup' {X : Type w} {C : Type w} [MetricSpace X] [MetricSpace C]
    (hX : HasApproxSegments X) (hC : HasApproxSegments C) {k : ℕ} {η : ℝ} {r : ℕ → ℝ}
    (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0)) {y : ℕ → X}
    (hy : ∀ j, y j ∈ ⋂ ρ > (0 : ℝ), quantStratumAt X k η ρ) {y' : C}
    (h : PointedGHCloseConverges (X := fun j ↦ Rescaled (r j) X) (fun j ↦ toRescaled (r j) (y j))
      y') : y' ∈ quantStratumInf C k η := by
  refine mem_quantStratumInf_of_blowup hX hC hr hr0 (ρ := fun j ↦ r j ^ 2) ?_
    (fun j ↦ mem_iInter₂.1 (hy j) _ (pow_pos (hr j) 2)) h
  refine (hr0.congr' (Eventually.of_forall fun j ↦ ?_))
  field_simp [(hr j).ne']

/-! ### G3: split cones have empty `Q^∞` -/

/-- **G3.** If `C ≃ᵢ 𝔼 (k+1) × W` then `Q^∞_η(C) = ∅` for `η > 0`. -/
theorem quantStratumInf_eq_empty_of_isometryEquiv {C W : Type w} [MetricSpace C] [MetricSpace W]
    {k : ℕ} {η : ℝ} (hη : 0 < η) (e : C ≃ᵢ WithLp 2 ((𝔼 (k + 1)) × W)) :
    quantStratumInf C k η = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
  have h1 := hy W (e y).snd 1 one_pos
  set F : C ≃ᵢ WithLp 2 ((𝔼 (k + 1)) × W) :=
    e.trans (withLpProdCongr (IsometryEquiv.addRight (-(e y).fst)) (IsometryEquiv.refl W)) with hF
  have hFy : F y = WithLp.toLp 2 ((0 : 𝔼 (k + 1)), (e y).snd) := by
    simp [hF, withLpProdCongr]; rfl
  have hc := pghEDist_congr (EBall.isometryEquiv F hFy 1)
    (IsometryEquiv.refl (EBall (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), (e y).snd)) 1))
    (EBall.center y one_pos) (EBall.center _ one_pos)
  rw [EBall.isometryEquiv_center F hFy one_pos] at hc
  have h0 : pghEDist (EBall y 1) (EBall (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), (e y).snd)) 1)
      (EBall.center y one_pos) (EBall.center _ one_pos) = 0 :=
    hc.symm.trans (pghEDist_self _)
  rw [h0, mul_one] at h1
  exact absurd h1 (not_le.2 (ENNReal.ofReal_pos.2 hη))

/-- G3 in terms of `SplitsEuclidean (k+1)`. -/
theorem quantStratumInf_eq_empty_of_splitsEuclidean {C : Type w} [MetricSpace C] {k : ℕ}
    {η : ℝ} (hη : 0 < η) (h : SplitsEuclidean (k + 1) C) : quantStratumInf C k η = ∅ := by
  obtain ⟨W, _, ⟨e⟩⟩ := h
  exact quantStratumInf_eq_empty_of_isometryEquiv hη e

end RicciGeometry
