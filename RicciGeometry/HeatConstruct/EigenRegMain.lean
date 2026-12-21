module

public import RicciGeometry.HeatConstruct.EigenRegLocal
public import RicciGeometry.HeatConstruct.SpectralBasis
public import RicciGeometry.HeatConstruct.CountingBasic

/-!
# Sup bound for eigenfunctions of the Green operator (heat-kernel construction)

* `heatEigT`: the linear map `L²₀ → C(M, ℝ)`, `g ↦` the continuous representative of `G^{n+1} g`.
* `heatEigT_continuous`, `heatEigT_bound`: it is bounded (closed graph theorem), `‖T g‖ ≤ C ‖g‖`.
* `heatEigFun`: the continuous eigenfunction `φ_i = ν_i^{-(n+1)} T b_i` (a representative of `b_i`).
* `heatEig_countSup`: the sup interface `heatCountSup φ (1/ν) C (n+1)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

universe u

namespace RicciGeometry

open IntermediateCurvature IntermediateCurvature.PDE

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M] {μ : Measure M}

/-- The continuous representative of `G^{n+1} g` (chosen). -/
def heatEigFn (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (g : heatL2Zero hμ) : C(M, ℝ) :=
  Classical.choose (heatEig_exists_continuous hn hμ g)

theorem heatEigFn_toL2 (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (g : heatL2Zero hμ) :
    heatL2ToL2 hμ (heatEigFn hn hμ g) =
      ((((heatGreenOp hn hμ) ^ (n + 1)) g : heatL2Zero hμ) : Lp ℝ 2 μ) := by
  have := Classical.choose_spec (heatEig_exists_continuous hn hμ g)
  exact Lp.ext ((heatL2ToL2_ae hμ _).trans this)

/-- `T : L²₀ → C(M, ℝ)`, `g ↦` the continuous representative of `G^{n+1} g`. -/
def heatEigT (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) : heatL2Zero hμ →ₗ[ℝ] C(M, ℝ) where
  toFun := heatEigFn hn hμ
  map_add' a b := heatL2ToL2_injective hμ (by
    simp only [map_add, heatEigFn_toL2, Submodule.coe_add])
  map_smul' c a := heatL2ToL2_injective hμ (by
    simp only [map_smul, heatEigFn_toL2, Submodule.coe_smul, RingHom.id_apply])

theorem heatEigT_toL2 (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (g : heatL2Zero hμ) :
    heatL2ToL2 hμ (heatEigT hn hμ g) =
      ((((heatGreenOp hn hμ) ^ (n + 1)) g : heatL2Zero hμ) : Lp ℝ 2 μ) :=
  heatEigFn_toL2 hn hμ g

/-- **Closed graph:** `T` is continuous. -/
theorem heatEigT_continuous (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    Continuous (heatEigT hn hμ) := by
  have := heatGreen_completeZero hμ
  refine LinearMap.continuous_of_seq_closed_graph _ ?_
  intro u x y hu hTu
  apply heatL2ToL2_injective hμ
  have h1 : Tendsto (fun k ↦ heatL2ToL2 hμ (heatEigT hn hμ (u k))) atTop
      (𝓝 (heatL2ToL2 hμ y)) := ((heatL2ToL2 hμ).continuous.tendsto y).comp hTu
  have h2 : Tendsto (fun k ↦ ((((heatGreenOp hn hμ) ^ (n + 1)) (u k) : heatL2Zero hμ) :
      Lp ℝ 2 μ)) atTop (𝓝 ((((heatGreenOp hn hμ) ^ (n + 1)) x : heatL2Zero hμ) : Lp ℝ 2 μ)) :=
    (continuous_subtype_val.tendsto _).comp
      (((heatGreenOp hn hμ ^ (n + 1)).continuous.tendsto x).comp hu)
  rw [heatEigT_toL2]
  exact tendsto_nhds_unique (h1.congr fun k ↦ heatEigT_toL2 hn hμ _) h2

/-- **Bound:** `sup |T g| ≤ C ‖g‖₂`. -/
theorem heatEigT_bound (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : heatL2Zero hμ, ∀ x, |heatEigT hn hμ g x| ≤ C * ‖g‖ := by
  let Tc : heatL2Zero hμ →L[ℝ] C(M, ℝ) :=
    { toLinearMap := heatEigT hn hμ, cont := heatEigT_continuous hn hμ }
  refine ⟨‖Tc‖, ContinuousLinearMap.opNorm_nonneg _, fun g x ↦ ?_⟩
  calc |heatEigT hn hμ g x| = ‖Tc g x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Tc g‖ := (Tc g).norm_coe_le_norm x
    _ ≤ ‖Tc‖ * ‖g‖ := Tc.le_opNorm g

theorem heatEig_pow_eigen (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {b : heatL2Zero hμ} {ν : ℝ}
    (h : heatGreenOp hn hμ b = ν • b) (k : ℕ) : ((heatGreenOp hn hμ) ^ k) b = ν ^ k • b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    show heatGreenOp hn hμ (((heatGreenOp hn hμ) ^ k) b) = _
    rw [ih, map_smul, h, smul_smul, pow_succ]

variable {ι : Type*}

/-- The continuous eigenfunction `φ_i = ν_i^{-(n+1)} T b_i`. -/
def heatEigFun (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) (b : HilbertBasis ι ℝ (heatL2Zero hμ))
    (ν : ι → ℝ) (i : ι) : C(M, ℝ) :=
  ((ν i ^ (n + 1))⁻¹) • heatEigT hn hμ (b i)

/-- `φ_i` is a representative of `b_i`. -/
theorem heatEigFun_toL2 (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (heig : ∀ i, heatGreenOp hn hμ (b i) = ν i • b i) (i : ι) :
    heatL2ToL2 hμ (heatEigFun hn hμ b ν i) = ((b i : heatL2Zero hμ) : Lp ℝ 2 μ) := by
  have hp : ν i ^ (n + 1) ≠ 0 := (pow_pos (hν i) _).ne'
  rw [heatEigFun, map_smul, heatEigT_toL2, heatEig_pow_eigen hn hμ (heig i), Submodule.coe_smul,
    smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- **Sup interface for the eigenfunctions** (`heatCountSup`, exponent `n + 1`, `λ_i = 1/ν_i`). -/
theorem heatEig_countSup (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    (b : HilbertBasis ι ℝ (heatL2Zero hμ)) (ν : ι → ℝ) (hν : ∀ i, 0 < ν i) :
    ∃ C : ℝ, 0 ≤ C ∧
      heatCountSup (fun i x ↦ heatEigFun hn hμ b ν i x) (fun i ↦ (ν i)⁻¹) C (n + 1) := by
  obtain ⟨C, hC, hCb⟩ := heatEigT_bound hn hμ
  refine ⟨C, hC, fun Λ hΛ S hS a x ↦ ?_⟩
  set v : heatL2Zero hμ := ∑ i ∈ S, (a i * ((ν i)⁻¹) ^ (n + 1)) • b i with hv
  have hTv : heatEigT hn hμ v = ∑ i ∈ S, a i • heatEigFun hn hμ b ν i := by
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, heatEigFun, smul_smul, inv_pow]
  have hval : ∑ i ∈ S, a i * heatEigFun hn hμ b ν i x = heatEigT hn hμ v x := by
    rw [hTv]
    simp [ContinuousMap.sum_apply]
  have hsq : ‖v‖ ^ 2 = ∑ i ∈ S, (a i * ((ν i)⁻¹) ^ (n + 1)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv]
    have := (b.orthonormal).inner_sum (fun i ↦ a i * ((ν i)⁻¹) ^ (n + 1))
      (fun i ↦ a i * ((ν i)⁻¹) ^ (n + 1)) S
    simp only [conj_trivial] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hle : ‖v‖ ≤ Λ ^ (n + 1) * Real.sqrt (∑ i ∈ S, a i ^ 2) := by
    have h0 : 0 ≤ Λ ^ (n + 1) * Real.sqrt (∑ i ∈ S, a i ^ 2) := by positivity
    refine le_of_sq_le_sq ?_ h0
    rw [hsq, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hl : ((ν i)⁻¹) ^ (n + 1) ≤ Λ ^ (n + 1) :=
      pow_le_pow_left₀ (inv_pos.2 (hν i)).le (hS i hi) _
    have h1 : (((ν i)⁻¹) ^ (n + 1)) ^ 2 ≤ (Λ ^ (n + 1)) ^ 2 :=
      pow_le_pow_left₀ (by have := hν i; positivity) hl 2
    calc (a i * ((ν i)⁻¹) ^ (n + 1)) ^ 2 = a i ^ 2 * (((ν i)⁻¹) ^ (n + 1)) ^ 2 := by ring
      _ ≤ a i ^ 2 * (Λ ^ (n + 1)) ^ 2 := by gcongr
      _ = _ := by ring
  have hS' : Λ ^ (n + 1) ≤ (1 + Λ) ^ (n + 1) := pow_le_pow_left₀ hΛ (by linarith) _
  rw [hval]
  calc |heatEigT hn hμ v x| ≤ C * ‖v‖ := hCb v x
    _ ≤ C * (Λ ^ (n + 1) * Real.sqrt (∑ i ∈ S, a i ^ 2)) := by gcongr
    _ ≤ C * ((1 + Λ) ^ (n + 1) * Real.sqrt (∑ i ∈ S, a i ^ 2)) := by gcongr
    _ = _ := by ring

end RicciGeometry
