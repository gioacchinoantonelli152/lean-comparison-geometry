module

public import IntermediateCurvature.Paper.Split
public import IntermediateCurvature.Statement.VolumeGrowthBound

/-!
# CONDITIONAL: named inputs of the paper's §4–§5 argument

**Everything in `IntermediateCurvature/Conditional/` is CONDITIONAL**:
the paper's Proposition 4.5 and the §5 proof of Theorem 1.2 are proved in Lean *from the named
`Prop`-valued inputs below*, which are faithful transcriptions of results the paper cites or
proves elsewhere. None of these inputs is an
axiom or a hypothesis of a statement; they appear only as explicit hypotheses of the
`*_of_inputs` theorems, and the conditional results are never the completed Theorem 1.2.

Constants are universe-free functions of the integer parameters (and of the real parameters
`ε`, `A`, `η`, `Λ` of the statements), bundled in `InputConstants`; each input asserts the
positivity/range properties of its constants claimed by the paper and the geometric statement
for every manifold `M : Type u` (instance package of `VolumeGrowthBound`, plus
connectedness and completeness, which the paper assumes implicitly).

Conventions (see `Metric/GHApprox.lean`, `Paper/Split.lean`):
* "`(k,ε)`-split" is `IsSplitBall` (Definition 2.1, strong `IsPointedApprox` reading);
* a pointed bound "`d_GH(B̄_T(a), B̄_T(b)) ≤ ε`" is read as `∃ f, GHClose f a b T ε` (weak reading;
  in hypotheses this makes the input stronger, in conclusions weaker; every standard reading
  converts with a universal factor, absorbed by the existential constants);
* `Ric ≥ -κ` is `RicciGE n M (-κ)`; volumes are the `IsRiemannianVolume` measure;
  open balls are `Metric.eball`, closed balls `Metric.closedEBall`; GH maps are defined on
  `MetricOf M` (same distance).

Inputs (exact statements below):
* `Lemma41Input L δs` — Lemma 4.1;
* `Prop44Input δc c c₀ C` — Proposition 4.4 (critical package), in the scaled form
  at an arbitrary scale `r` (the paper states `r = 1`; the general form is its rescaling by
  `g ↦ r⁻²g`, exactly as the paper's "it is enough to prove … `r = 1`");
* `Cor32Input εH CH` — Corollary 3.2 (bounded splitting; Prop 2.2 + Prop 3.1);
* `BGCompareInput D` — Bishop–Gromov at comparable radii;
* `BishopInput CB` — absolute Bishop volume bound (`ρ₁ → 0`).
-/

@[expose] public section

open Set Metric Bundle Manifold MeasureTheory
open scoped ENNReal Manifold ContDiff

noncomputable section

universe u

namespace IntermediateCurvature.Conditional

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- CONDITIONAL INPUT — **Lemma 4.1** (finite segment ⇒ one more splitting direction). For
`n ≥ 2` (the PDF states `n ≥ 1`; every consumer has `n ≥ 2`), `0 ≤ k < n`, `0 < ε < 1`: `L(n,k,ε) > ε⁻¹`, `0 < δ_s(n,k,ε) < 1`, and: if `(M,g)` is
complete (connected), `q ∈ M`, `s > 0`, `Ric ≥ -δ_s s⁻²`, `(Z, z₀)` is a pointed proper geodesic
space, `d_GH(B̄_{Ls}(q), B̄_{Ls}((0,z₀))) ≤ δ_s s` (pointed, `ℝᵏ × Z`), and `z₀` is the midpoint of a
unit-speed minimizing segment `γ : [-Ls, Ls] → Z`, then `B_s(q)` is `(k+1,ε)`-split. -/
def Lemma41Input (L δs : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ n k : ℕ, 2 ≤ n → k < n → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ε⁻¹ < L n k ε ∧ 0 < δs n k ε ∧ δs n k ε < 1 ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M],
      ∀ (q : M) (s : ℝ), 0 < s → RicciGE n M (-(δs n k ε / s ^ 2)) →
      ∀ (Z : Type u) [MetricSpace Z], ProperSpace Z → IsGeodesicSpace Z → ∀ z₀ : Z,
      (∃ f : MetricOf M → WithLp 2 ((𝔼 k) × Z),
          GHClose f (toMetricOf q) (WithLp.toLp 2 (0, z₀)) (L n k ε * s) (δs n k ε * s)) →
      (∃ γ : ℝ → Z, γ 0 = z₀ ∧ ∀ a ∈ Icc (-(L n k ε * s)) (L n k ε * s),
          ∀ b ∈ Icc (-(L n k ε * s)) (L n k ε * s), dist (γ a) (γ b) = |a - b|) →
      IsSplitBall (k + 1) ε s q

/-- CONDITIONAL INPUT — **Proposition 4.4** (critical package), at scale `r` (the paper's
statement is the case `r = 1`, `Prop44InputUnit`; the general case is its rescaling,
`prop44Input_of_unit`). For `n ≥ 2` (the PDF states `n ≥ 1`; every consumer has `n ≥ 2`), `0 ≤ k < n`,
`A > 0`, `0 < η < 1` there are `0 < δ_c(n,k,A,η) < 1`, `c(n) > 0`, `C(n,k) > 0`, `c₀(n) > 0` such
that: if `(M,g,p)` is complete (connected), `Ric ≥ -δ_c r⁻²` and
`d_GH(B̄_{δ_c⁻¹ r}(p), B̄^{ℝᵏ}_{δ_c⁻¹ r}(0)) ≤ δ_c r`, then there are a measurable
`G ⊆ B_{r/4}(p)` and `N ≥ 1`, and for `j < N` points `q_j ∈ B_{r/4}(p)`, scales `0 < t_j ≤ r`,
pairwise disjoint measurable `E_j ⊆ G`, pointed proper geodesic spaces `(Y_j, y_j)` and `a_j ∈ Y_j`
with (i) `G = ⊔ E_j`, `Vol G ≥ c Vol B_r(p)`; (ii) `∑ t_jᵏ ≤ C rᵏ`, `E_j ⊆ B_{C t_j}(q_j)`;
(iii) `d(y_j, a_j) ≥ c₀ t_j` and `d_GH(B̄_{A t_j}(q_j), B̄_{A t_j}((0,y_j))) ≤ η t_j`.

*Measurability*: `MeasurableSet` is Borel measurability, while the paper's
"measurable" may refer to the completed volume measure; the two readings are equivalent here by
inner regularity (replace each `E_j` by a Borel `E_j' ⊆ E_j` of equal measure and `G` by
`⋃ E_j'`; all other clauses are preserved under shrinking). -/
def Prop44Input (δc : ℕ → ℕ → ℝ → ℝ → ℝ) (c c₀ : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ n k : ℕ, 2 ≤ n → k < n → ∀ A η : ℝ, 0 < A → 0 < η → η < 1 →
    0 < δc n k A η ∧ δc n k A η < 1 ∧ 0 < c n ∧ 0 < C n k ∧ 0 < c₀ n ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
      [CompleteSpace M],
      ∀ μ : Measure M, IsRiemannianVolume n M μ →
      ∀ (p : M) (r : ℝ), 0 < r → RicciGE n M (-(δc n k A η / r ^ 2)) →
      (∃ f : MetricOf M → 𝔼 k,
          GHClose f (toMetricOf p) 0 ((δc n k A η)⁻¹ * r) (δc n k A η * r)) →
      ∃ (N : ℕ) (G : Set M) (q : Fin N → M) (t : Fin N → ℝ) (E : Fin N → Set M),
        1 ≤ N ∧ MeasurableSet G ∧ G ⊆ Metric.eball p (ENNReal.ofReal (r / 4)) ∧
        (∀ j, MeasurableSet (E j)) ∧ Pairwise (Function.onFun Disjoint E) ∧ G = ⋃ j, E j ∧
        ENNReal.ofReal (c n) * μ (Metric.eball p (ENNReal.ofReal r)) ≤ μ G ∧
        ∑ j, t j ^ k ≤ C n k * r ^ k ∧
        ∀ j, q j ∈ Metric.eball p (ENNReal.ofReal (r / 4)) ∧ 0 < t j ∧ t j ≤ r ∧
          E j ⊆ Metric.eball (q j) (ENNReal.ofReal (C n k * t j)) ∧
          ∃ (Y : Type u) (_ : MetricSpace Y), ProperSpace Y ∧ IsGeodesicSpace Y ∧
            ∃ y a : Y, c₀ n * t j ≤ dist y a ∧
              ∃ f : MetricOf M → WithLp 2 ((𝔼 k) × Y),
                GHClose f (toMetricOf (q j)) (WithLp.toLp 2 (0, y)) (A * t j) (η * t j)

/-- CONDITIONAL INPUT — **Proposition 4.4 at scale `r = 1`** (the paper's own statement, PDF
pp. 9–11): exactly `Prop44Input` with `r = 1` (same constants; `δ_c / 1² = δ_c`, `δ_c⁻¹ · 1 = δ_c⁻¹`,
`B_{1/4}`, `B_1`, `t_j ≤ 1`, `∑ t_jᵏ ≤ C`). `prop44Input_of_unit` (`Conditional/Prop44Rescale.lean`)
recovers `Prop44Input` by the rescaling `g ↦ r⁻²g` ("it is enough to prove `r = 1`");
`prop44InputUnit_of_prop44Input` is the trivial converse. -/
def Prop44InputUnit (δc : ℕ → ℕ → ℝ → ℝ → ℝ) (c c₀ : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ n k : ℕ, 2 ≤ n → k < n → ∀ A η : ℝ, 0 < A → 0 < η → η < 1 →
    0 < δc n k A η ∧ δc n k A η < 1 ∧ 0 < c n ∧ 0 < C n k ∧ 0 < c₀ n ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
      [CompleteSpace M],
      ∀ μ : Measure M, IsRiemannianVolume n M μ →
      ∀ p : M, RicciGE n M (-δc n k A η) →
      (∃ f : MetricOf M → 𝔼 k, GHClose f (toMetricOf p) 0 (δc n k A η)⁻¹ (δc n k A η)) →
      ∃ (N : ℕ) (G : Set M) (q : Fin N → M) (t : Fin N → ℝ) (E : Fin N → Set M),
        1 ≤ N ∧ MeasurableSet G ∧ G ⊆ Metric.eball p (ENNReal.ofReal (1 / 4)) ∧
        (∀ j, MeasurableSet (E j)) ∧ Pairwise (Function.onFun Disjoint E) ∧ G = ⋃ j, E j ∧
        ENNReal.ofReal (c n) * μ (Metric.eball p 1) ≤ μ G ∧
        ∑ j, t j ^ k ≤ C n k ∧
        ∀ j, q j ∈ Metric.eball p (ENNReal.ofReal (1 / 4)) ∧ 0 < t j ∧ t j ≤ 1 ∧
          E j ⊆ Metric.eball (q j) (ENNReal.ofReal (C n k * t j)) ∧
          ∃ (Y : Type u) (_ : MetricSpace Y), ProperSpace Y ∧ IsGeodesicSpace Y ∧
            ∃ y a : Y, c₀ n * t j ≤ dist y a ∧
              ∃ f : MetricOf M → WithLp 2 ((𝔼 k) × Y),
                GHClose f (toMetricOf (q j)) (WithLp.toLp 2 (0, y)) (A * t j) (η * t j)

/-- CONDITIONAL INPUT — **Corollary 3.2** (bounded splitting). For `n ≥ 2`, `0 ≤ m ≤ n - 2` there
are `0 < ε_H(n,m) < 1` and `C(n,m) > 0` such that: if `(M,g)` is complete (connected), `x ∈ M`,
`r, σ > 0`, `Ric ≥ -ε_H r⁻²`, `C_{m+1} ≥ σ²` and `B_r(x)` is `(m+1, ε_H)`-split, then
`r ≤ C(n,m) σ⁻¹`. -/
def Cor32Input (εH CH : ℕ → ℕ → ℝ) : Prop :=
  ∀ n m : ℕ, 2 ≤ n → m ≤ n - 2 →
    0 < εH n m ∧ εH n m < 1 ∧ 0 < CH n m ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [ConnectedSpace M] [CompleteSpace M],
      ∀ (x : M) (r σ : ℝ), 0 < r → 0 < σ →
        RicciGE n M (-(εH n m / r ^ 2)) → IntermediateCurvatureGE n M (m + 1) (σ ^ 2) →
        IsSplitBall (m + 1) (εH n m) r x → r ≤ CH n m * σ⁻¹

/-- CONDITIONAL INPUT — **Bishop–Gromov at comparable radii** (consequence of E-BG and BG-1):
for `n ≥ 2` and `Λ ≥ 0` there is `D(n,Λ) > 0` such that on a complete (connected) Riemannian
`n`-manifold with `Ric ≥ -κ` (`κ ≥ 0`), for `0 < ρ₁ ≤ ρ₂` with `κ ρ₂² ≤ Λ`,
`Vol B̄_{ρ₂}(x) ≤ D(n,Λ) (ρ₂/ρ₁)ⁿ Vol B_{ρ₁}(x)`. -/
def BGCompareInput (D : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Λ : ℝ, 0 ≤ Λ → 0 < D n Λ ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
      [CompleteSpace M],
      ∀ μ : Measure M, IsRiemannianVolume n M μ → ∀ κ : ℝ, 0 ≤ κ → RicciGE n M (-κ) →
      ∀ (x : M) (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → ρ₁ ≤ ρ₂ → κ * ρ₂ ^ 2 ≤ Λ →
        μ (Metric.closedEBall x (ENNReal.ofReal ρ₂)) ≤
          ENNReal.ofReal (D n Λ * (ρ₂ / ρ₁) ^ n) * μ (Metric.eball x (ENNReal.ofReal ρ₁))

/-- CONDITIONAL INPUT — **absolute Bishop bound** (E-BG): for `n ≥ 2` there is `C_B(n) > 0` such
that on a complete (connected) Riemannian `n`-manifold with `Ric ≥ -δ²`, `δ ≥ 0`, for `r > 0` with
`δ r ≤ 1`, `Vol B̄_r(x) ≤ C_B(n) rⁿ`. -/
def BishopInput (CB : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 < CB n ∧
    ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
      [CompleteSpace M],
      ∀ μ : Measure M, IsRiemannianVolume n M μ → ∀ δ : ℝ, 0 ≤ δ → RicciGE n M (-δ ^ 2) →
      ∀ (x : M) (r : ℝ), 0 < r → δ * r ≤ 1 →
        μ (Metric.closedEBall x (ENNReal.ofReal r)) ≤ ENNReal.ofReal (CB n * r ^ n)

/-- The (universe-free) constants of the named inputs. -/
structure InputConstants where
  /-- `L(n,k,ε)` of Lemma 4.1. -/
  L : ℕ → ℕ → ℝ → ℝ
  /-- `δ_s(n,k,ε)` of Lemma 4.1. -/
  δs : ℕ → ℕ → ℝ → ℝ
  /-- `δ_c(n,k,A,η)` of Proposition 4.4. -/
  δc : ℕ → ℕ → ℝ → ℝ → ℝ
  /-- `c(n)` of Proposition 4.4. -/
  c : ℕ → ℝ
  /-- `c₀(n)` of Proposition 4.4. -/
  c₀ : ℕ → ℝ
  /-- `C(n,k)` of Proposition 4.4 (the paper writes `C(k,n)`). -/
  C : ℕ → ℕ → ℝ
  /-- `ε_H(n,m)` of Corollary 3.2. -/
  εH : ℕ → ℕ → ℝ
  /-- `C(n,m)` of Corollary 3.2. -/
  CH : ℕ → ℕ → ℝ
  /-- `D(n,Λ)` of the comparable-radii Bishop–Gromov input. -/
  D : ℕ → ℝ → ℝ
  /-- `C_B(n)` of the absolute Bishop input. -/
  CB : ℕ → ℝ

/-- CONDITIONAL: all named inputs, for the constants `K`, in universe `u`. -/
def Inputs (K : InputConstants) : Prop :=
  Lemma41Input.{u} K.L K.δs ∧ Prop44Input.{u} K.δc K.c K.c₀ K.C ∧ Cor32Input.{u} K.εH K.CH ∧
    BGCompareInput.{u} K.D ∧ BishopInput.{u} K.CB

/-- The `m`-volume ratio `Ex_m(x,r) = Vol B̄_r(x) / r^m` (paper eq. (2), with closed balls, the
closed-ball form of Theorem 1.2 being the target), as an extended real. -/
def volRatio {M : Type*} [EMetricSpace M] [MeasurableSpace M] (μ : Measure M) (m : ℕ) (x : M)
    (r : ℝ) : ℝ≥0∞ :=
  μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal ((r ^ m)⁻¹)

namespace InputConstants

variable (K : InputConstants)

/-! ### The constants (24)–(25) of Proposition 4.5 (universe-free) -/

/-- `ϑ = min(c₀/(32L), 1)` (paper (24): `0 < ϑ ≤ c₀/(32L)`; also `ϑ ≤ 1` so that `s ≤ r`). -/
def theta (n k : ℕ) (ε : ℝ) : ℝ := min (K.c₀ n / (32 * K.L n k ε)) 1

/-- `η = min(1/2, δ_s ϑ / C₁)` (paper (24)), `C₁ = recenterConst = 6`. -/
def eta (n k : ℕ) (ε : ℝ) : ℝ := min (1 / 2) (K.δs n k ε * K.theta n k ε / recenterConst)

/-- `A = c₀/4 + Lϑ + 3` (paper (24): `A > c₀/4 + Lϑ + 2`). -/
def bigA (n k : ℕ) (ε : ℝ) : ℝ := K.c₀ n / 4 + K.L n k ε * K.theta n k ε + 3

/-- `δ_c = δ_c(n,k,A,η)` of Proposition 4.4 at the parameters (24). -/
def deltaC (n k : ℕ) (ε : ℝ) : ℝ := K.δc n k (K.bigA n k ε) (K.eta n k ε)

/-- `d₀ = δ_c/20` (paper (24)). -/
def d₀ (n k : ℕ) (ε : ℝ) : ℝ := K.deltaC n k ε / 20

/-- `R₀ = 4 δ_c⁻¹` (paper (24)). -/
def R₀ (n k : ℕ) (ε : ℝ) : ℝ := 4 * (K.deltaC n k ε)⁻¹

/-- `s₀ = d₀/(4L)` (Case 1). -/
def s₀ (n k : ℕ) (ε : ℝ) : ℝ := K.d₀ n k ε / (4 * K.L n k ε)

/-- `δ(n,m,k,ε)` of Proposition 4.5: the largest of the explicit choices satisfying (25),
`δ = min{δ_s d₀/(4 L C₁), δ_c/(2C₁), δ_c/10, 1/2}` (this gives `δ ≤ min{1, δ_s, δ_c}`,
`1 + 3d₀/4 ≤ δ⁻¹`, `C₁δ ≤ δ_s d₀/(4L)`, `δ_c⁻¹ < (δ⁻¹+1)/10`, `C₁δ ≤ δ_c/2`). -/
def delta45 (n k : ℕ) (ε : ℝ) : ℝ :=
  min (min (K.δs n k ε * K.d₀ n k ε / (4 * K.L n k ε * recenterConst))
    (K.deltaC n k ε / (2 * recenterConst))) (min (K.deltaC n k ε / 10) (1 / 2))

/-- Radius factor of Case 2: `ρ₂ = (C + c₀/4 + 3η + 1) t_j`. -/
def rho2 (n k : ℕ) (ε : ℝ) : ℝ := K.C n k + K.c₀ n / 4 + 3 * K.eta n k ε + 1

/-- `c(n,m,k,ε)` of Proposition 4.5: `min(c_{Case 1}, c_{Case 2})`. -/
def c45 (n k : ℕ) (ε : ℝ) : ℝ :=
  min (K.s₀ n k ε ^ n / (K.D n 4 * 2 ^ n))
    (K.c n / (K.D n 1 * K.C n k * K.D n (K.rho2 n k ε ^ 2) *
      (K.rho2 n k ε / K.theta n k ε) ^ n))

end InputConstants

end IntermediateCurvature.Conditional
