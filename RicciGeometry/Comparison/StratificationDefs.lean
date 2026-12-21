module

public import RicciGeometry.Comparison.Corollary1621
public import RicciGeometry.Cone.TangentCone
public import RicciGeometry.GromovHausdorff.PointedBridge
public import RicciGeometry.GromovHausdorff.LimitProduct

/-!
# Stratification: definitions (Definitions 16.4, 16.8, regular points, `S_k` of Theorem 16.3)

Lecture notes, p. 96-97:
* `SplitsEuclidean m Y` — `Y` splits off `ℝᵐ` isometrically (`ℓ²` product, `Z : Type w`);
* `regularSet X k` — Definition 16.4, `R_k`;
* `IsRegularPoint n X x` — regular point (p. 96, "`1 ≤ k ≤ n`");
* `singularStratum n X k` — `S_k` of Theorem 16.3 (no tangent cone splits `ℝ^{k+1}`);
* `quantStratumAt X k η r` — `S^k_{η,r}` of Definition 16.8 (open balls, `pghEDist`, `r ≤ s ≤ 1`);
* `quantStratum X k` — `S^k = ⋃_η ⋂_r S^k_{η,r}` (p. 98).

The statement Props (`Theorem163Statement`, `QuantStratumDimStatement`) are `∀`-closed `Prop`s
only; they are not theorems.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Real Topology

universe u v w

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- `Y` splits off `ℝᵐ` isometrically (ℓ² product). -/
def SplitsEuclidean (m : ℕ) (Y : Type w) [MetricSpace Y] : Prop :=
  ∃ (Z : Type w) (_ : MetricSpace Z), Nonempty (Y ≃ᵢ WithLp 2 ((𝔼 m) × Z))

/-- **Definition 16.4**: `R_k`. -/
def regularSet (X : Type w) [MetricSpace X] [ProperSpace X] (k : ℕ) : Set X :=
  {x | ∀ (Y : Type w) [MetricSpace Y] [ProperSpace Y] (y : Y), IsTangentCone X x Y y →
    Nonempty (Y ≃ᵢ 𝔼 k)}

/-- Regular point (p. 96). -/
def IsRegularPoint (n : ℕ) (X : Type w) [MetricSpace X] [ProperSpace X] (x : X) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ n ∧ x ∈ regularSet X k

/-- `S_k` of **Theorem 16.3** (reading R1). -/
def singularStratum (n : ℕ) (X : Type w) [MetricSpace X] [ProperSpace X] (k : ℕ) : Set X :=
  {y | ¬ IsRegularPoint n X y ∧ ∀ (Y : Type w) [MetricSpace Y] [ProperSpace Y] (o : Y),
    IsTangentCone X y Y o → ¬ SplitsEuclidean (k + 1) Y}

/-- **Definition 16.8**: `S^k_{η,r}` (reading R6). -/
def quantStratumAt (X : Type w) [MetricSpace X] (k : ℕ) (η r : ℝ) : Set X :=
  {y | ∀ (Z : Type w) [MetricSpace Z] (z : Z) (s : ℝ) (hs : 0 < s), r ≤ s → s ≤ 1 →
    ENNReal.ofReal (η * s) ≤
      pghEDist (EBall y s) (EBall (WithLp.toLp 2 ((0 : 𝔼 (k + 1)), z)) s)
        (EBall.center y hs) (EBall.center _ hs)}

/-- `S^k = ⋃_η ⋂_r S^k_{η,r}` (p. 98). -/
def quantStratum (X : Type w) [MetricSpace X] (k : ℕ) : Set X :=
  ⋃ η > (0 : ℝ), ⋂ r > (0 : ℝ), quantStratumAt X k η r

/-! ### `SplitsEuclidean` API -/

theorem SplitsEuclidean.of_isometryEquiv {m : ℕ} {Y Y' : Type w} [MetricSpace Y] [MetricSpace Y']
    (e : Y ≃ᵢ Y') (h : SplitsEuclidean m Y) : SplitsEuclidean m Y' := by
  obtain ⟨Z, hZ, ⟨f⟩⟩ := h
  exact ⟨Z, hZ, ⟨e.symm.trans f⟩⟩

theorem splitsEuclidean_congr {m : ℕ} {Y Y' : Type w} [MetricSpace Y] [MetricSpace Y']
    (e : Y ≃ᵢ Y') : SplitsEuclidean m Y ↔ SplitsEuclidean m Y' :=
  ⟨SplitsEuclidean.of_isometryEquiv e, SplitsEuclidean.of_isometryEquiv e.symm⟩

/-- `ℝ^{m+j} ≅ ℝᵐ × ℝʲ` (ℓ² product). -/
def euclideanAddIsometryEquiv (m j : ℕ) : (𝔼 (m + j)) ≃ᵢ WithLp 2 ((𝔼 m) × (𝔼 j)) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin m ⊕ Fin j ↦ ℝ))).toIsometryEquiv

/-- Lifting the second factor of an `ℓ²` product along `ULift`. -/
def withLpUliftIsometryEquiv (m : ℕ) (Z : Type v) [MetricSpace Z] :
    WithLp 2 ((𝔼 m) × Z) ≃ᵢ WithLp 2 ((𝔼 m) × ULift.{w} Z) where
  toFun p := WithLp.toLp 2 (p.fst, ULift.up p.snd)
  invFun p := WithLp.toLp 2 (p.fst, p.snd.down)
  left_inv p := rfl
  right_inv p := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num) p q,
      WithLp.prod_dist_eq_add (p := 2) (by norm_num) (WithLp.toLp 2 (p.fst, ULift.up p.snd))
        (WithLp.toLp 2 (q.fst, ULift.up q.snd))]
    simp [ULift.dist_eq]

/-- `ℝⁿ` (any copy `Y ≃ᵢ 𝔼 n`) splits off `ℝ^m` for `m ≤ n`: the `ℝ^{k+1} × ℝ^{n-k-1}`
decomposition. -/
theorem splitsEuclidean_of_isometryEquiv_euclidean {m n : ℕ} (hmn : m ≤ n) {Y : Type w}
    [MetricSpace Y] (e : Y ≃ᵢ 𝔼 n) : SplitsEuclidean m Y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine ⟨ULift.{w} (𝔼 j), inferInstance, ⟨e.trans ((euclideanAddIsometryEquiv m j).trans
    (withLpUliftIsometryEquiv.{0, w} m (𝔼 j)))⟩⟩

/-! ### Monotonicity and the union formula -/

theorem quantStratumAt_mono_eta {X : Type w} [MetricSpace X] {k : ℕ} {η η' r : ℝ}
    (h : η ≤ η') : quantStratumAt X k η' r ⊆ quantStratumAt X k η r := by
  intro y hy Z _ z s hs hr hs1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hy Z z s hs hr hs1)
  exact mul_le_mul_of_nonneg_right h hs.le

theorem quantStratumAt_mono_r {X : Type w} [MetricSpace X] {k : ℕ} {η r r' : ℝ}
    (h : r ≤ r') : quantStratumAt X k η r ⊆ quantStratumAt X k η r' := by
  intro y hy Z _ z s hs hr hs1
  exact hy Z z s hs (h.trans hr) hs1

theorem quantStratumAt_nonpos_eta {X : Type w} [MetricSpace X] {k : ℕ} {η r : ℝ}
    (hη : η ≤ 0) : quantStratumAt X k η r = univ := by
  refine eq_univ_of_forall fun y Z _ z s hs _ _ => ?_
  rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hη hs.le)]
  exact zero_le

theorem mem_quantStratum_iff {X : Type w} [MetricSpace X] {k : ℕ} {y : X} :
    y ∈ quantStratum X k ↔ ∃ η > (0 : ℝ), ∀ r > (0 : ℝ), y ∈ quantStratumAt X k η r := by
  simp [quantStratum]

/-- `S^k = ⋃_m ⋂_{r>0} S^k_{1/(m+1), r}`. -/
theorem quantStratum_eq_iUnion_nat {X : Type w} [MetricSpace X] (k : ℕ) :
    quantStratum X k = ⋃ m : ℕ, ⋂ r > (0 : ℝ), quantStratumAt X k (1 / ((m : ℝ) + 1)) r := by
  ext y
  simp only [mem_quantStratum_iff, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨η, hη, h⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    exact ⟨m, fun r hr => quantStratumAt_mono_eta hm.le (h r hr)⟩
  · rintro ⟨m, h⟩
    exact ⟨1 / ((m : ℝ) + 1), by positivity, h⟩

/-! ### Statement Props (not theorems) -/

/-- Theorem 16.3, `∀`-closed statement. -/
def Theorem163Statement : Prop :=
  ∀ {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (_ : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (_ : ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (_ : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) (k : ℕ),
    dimH (singularStratum n X k) ≤ k

/-- `dim_H S^k ≤ k` (Remark 16.10), `∀`-closed statement. -/
def QuantStratumDimStatement : Prop :=
  ∀ {n : ℕ} {M : ℕ → Type u} [∀ i, EMetricSpace (M i)] [∀ i, ChartedSpace (𝔼 n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, 𝔼 n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n)
      (fun x : M i ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, 𝔼 n) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (_ : ∀ i, RicciGE n (M i) (-1)) (p : ∀ i, M i)
    (_ : ∃ v > 0, ∀ i, v ≤ (notesVolume n (M i) (eball (p i) (ENNReal.ofReal 1))).toReal)
    {X : Type w} [MetricSpace X] [ProperSpace X] {x : X}
    (_ : PointedGHConverges (fun i ↦ PointedComponent.base n (p i)) x) (k : ℕ),
    dimH (quantStratum X k) ≤ k

end RicciGeometry
