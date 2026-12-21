module

public import RicciGeometry.Analysis.ChengYauLocalCore
public import RicciGeometry.Analysis.ChengYauGeneral

/-!
# General Cheng–Yau (Theorem 11.1, Corollary 11.2), reading (A): the cores with a barrier hypothesis

Second file (continuation of `ChengYauLocalCore.lean`): copies of the (B) proofs of
`ChengYauGeneral.lean` with compactness from `hcpt`, finiteness of `edist` from ball membership,
and Calabi's barrier family (written out) as a hypothesis.  No `[CompleteSpace M]`, no
`[ConnectedSpace M]`, no `[IsRiemannianManifold]`, no component reduction.

* `chengYau_general_on_of_barrier`: the estimate on `B̄_{R/2}(p)`;
* `chengYau_general_closedEBall_of_barrier`: the bound on `B̄_R(p)` (Theorem 11.1, `K ∈ C¹((0,∞))`);
* **`chengYau_general_of_barrier`**: the literal conclusion of `chengYau_general_of_isCompact`;
* **`gradient_estimate_eigen_general_of_barrier`**: the literal conclusion of
  `gradient_estimate_eigen_general_of_isCompact`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric Matrix VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **General Cheng–Yau on `B̄_{R/2}(p)`, reading (A) core.** `chengYau_general_on_of_connected`
with `hcpt : IsCompact B̄_R(p)` and Calabi's barrier family (`ρ = R`) as hypotheses instead of
`[CompleteSpace M] [ConnectedSpace M]`. -/
theorem chengYau_general_on_of_barrier (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) {p : M} {R : ℝ}
    (hR : 0 < R) (hcpt : IsCompact (closedEBall p (ENNReal.ofReal R)))
    (hbar : ∀ x, x ≠ p → edist p x < ENNReal.ofReal R → ∀ η : ℝ, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧
        (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
        ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
        rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal + √(((n : ℝ) - 1) * lam) + η)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal R)) (-lam)) {K : ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K (Ioi 0))
    {v : M → ℝ} (hv : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ v (eball p (ENNReal.ofReal R)))
    (hvpos : ∀ y ∈ eball p (ENNReal.ofReal R), 0 < v y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal R), rlap (𝔼 n) v y = K (v y)) {A B : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∀ y ∈ eball p (ENNReal.ofReal R), K (v y) / v y ≤ A)
    (hB : ∀ y ∈ eball p (ENNReal.ofReal R), K (v y) / v y - deriv K (v y) ≤ B)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal (R / 2))) :
    cyQ n v y ≤ max (2 * A) (4 * n * (4 * n * cyC1 + 2 * cyC1 + cyC4 n (lam * R ^ 2) +
      2 * ((B + lam) * R ^ 2)) / R ^ 2) := by
  set U := eball p (ENNReal.ofReal R) with hUdef
  have hU : IsOpen U := Metric.isOpen_eball
  have hvx : ∀ z ∈ U, CMDiffAt ∞ v z := fun z hz ↦ (hv z hz).contMDiffAt (hU.mem_nhds hz)
  set Mx := max (2 * A) (4 * n * (4 * n * cyC1 + 2 * cyC1 + cyC4 n (lam * R ^ 2) +
      2 * ((B + lam) * R ^ 2)) / R ^ 2) with hMx
  have hMx0 : 0 ≤ Mx := le_max_of_le_left (by linarith)
  set D : M → ℝ := fun z ↦ (edist p z).toReal with hD
  set Q := cyQ n v with hQdef
  have hQc : ∀ z ∈ U, ContinuousAt Q z := fun z hz ↦ by
    have hf : CMDiffAt 3 (fun w ↦ Real.log (v w)) z :=
      (Real.contDiffAt_log.mpr (hvpos z hz).ne').comp_contMDiffAt
        ((hvx z hz).of_le (by simp))
    have hg := contMDiffAt_rgrad (E := 𝔼 n) (k := 2) (by norm_num) hf
    exact (contMDiffAt_inner_two hg hg).continuousAt
  set φ : M → ℝ := fun z ↦ cyCutR R (D z) with hφdef
  set G : M → ℝ := fun z ↦ φ z * Q z with hGdef
  set Kb := closedEBall p (ENNReal.ofReal (3 * R / 4)) with hKdef
  have h34 : ENNReal.ofReal (3 * R / 4) < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith)
  have hK' : IsCompact Kb :=
    hcpt.of_isClosed_subset isClosed_closedEBall
      (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by linarith)))
  have hKU : Kb ⊆ U := fun z hz ↦ mem_eball'.mpr (lt_of_le_of_lt (mem_closedEBall'.mp hz) h34)
  have hKtop : ∀ z ∈ Kb, edist p z ≠ ⊤ := fun z hz ↦
    ((mem_eball'.mp (hKU hz)).trans ENNReal.ofReal_lt_top).ne
  have hDc : ∀ z ∈ Kb, ContinuousAt D z := fun z hz ↦ continuousAt_edist_toReal (hKtop z hz)
  have hGc : ContinuousOn G Kb := fun z hz ↦
    (((contDiff_cyCutR R).continuous.continuousAt.comp (hDc z hz)).mul
      (hQc z (hKU hz))).continuousWithinAt
  obtain ⟨x₀, hx₀K, hmaxOn⟩ := hK'.exists_isMaxOn ⟨p, mem_closedEBall_self⟩ hGc
  have hGx₀ : G x₀ ≤ Mx := by
    by_cases hpos : 0 < G x₀
    · have hφ₀ : 0 < φ x₀ := by
        by_contra h
        have : φ x₀ = 0 := le_antisymm (not_lt.mp h) (cyCut_nonneg _)
        simp [hGdef, this] at hpos
      have hD₀ : D x₀ < 3 * R / 4 := by
        have := cyCut_pos_lt hφ₀
        rw [div_lt_iff₀ hR] at this
        linarith
      have hloc : ∀ᶠ z in 𝓝 x₀, z ∈ Kb := by
        filter_upwards [(hDc x₀ hx₀K).eventually (Iio_mem_nhds hD₀),
          eventually_edist_ne_top (hKtop x₀ hx₀K)] with z hz hzt
        rw [hKdef, mem_closedEBall', ← ENNReal.ofReal_toReal hzt]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
      have hx₀U : edist p x₀ < ENNReal.ofReal R := mem_eball'.mp (hKU hx₀K)
      obtain ⟨φ', hφ'2, hφ'x, hφ'le, hφ'g, hφ'Δ⟩ :=
        exists_cy_barrier_cutoff_of_barrier hn hlam hR hbar hx₀U
      have hφ'x' : φ' x₀ = φ x₀ := hφ'x
      have hmax' : IsLocalMax (fun z ↦ φ' z * Q z) x₀ := by
        refine Filter.Eventually.mono (hloc.and hφ'le) fun z hz ↦ ?_
        have h1 : φ' z * Q z ≤ φ z * Q z := mul_le_mul_of_nonneg_right hz.2 (cyQ_nonneg v z)
        have h2 : φ z * Q z ≤ φ x₀ * Q x₀ := hmaxOn hz.1
        show φ' z * Q z ≤ φ' x₀ * Q x₀
        rw [hφ'x']
        linarith
      have hφ'pos : 0 < φ' x₀ := by rw [hφ'x']; exact hφ₀
      have hφ'1 : φ' x₀ ≤ 1 := by rw [hφ'x']; exact cyCut_le_one _
      have key := cyK_maxPoint (by omega) hlam hU hRic hK hv hvpos hΔ hA0 hB0 hA hB
        (hKU hx₀K) hφ'2 hφ'pos hφ'1 hR cyC1_nonneg (cyC4_nonneg n (by positivity)) hφ'g hφ'Δ
        hmax'
      rw [hφ'x'] at key
      exact key
    · exact (not_lt.mp hpos).trans hMx0
  have hyK : y ∈ Kb :=
    mem_closedEBall'.mpr ((mem_closedEBall'.mp hy).trans
      (ENNReal.ofReal_le_ofReal (by linarith)))
  have hφy : φ y = 1 := by
    refine cyCut_eq_one ?_
    have h1 : D y ≤ R / 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_closedEBall'.mp hy)
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    rw [div_le_iff₀ hR]; linarith
  have := (hmaxOn hyK).trans hGx₀
  simpa [hGdef, hφy] using this

/-- **General Cheng–Yau on the closed ball, reading (A) core** (`K ∈ C¹((0, ∞))`): `hcpt` at
radius `2R` and the barrier family at `ρ = 2R`, `lam = (n - 1) k`. -/
theorem chengYau_general_closedEBall_of_barrier (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M}
    {R : ℝ} (hR : 0 < R) (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hbar : ∀ x, x ≠ p → edist p x < ENNReal.ofReal (2 * R) → ∀ η : ℝ, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧
        (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
        ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
        rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal +
          √(((n : ℝ) - 1) * (((n : ℝ) - 1) * k)) + η)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {K : ℝ → ℝ} (hK : ContDiffOn ℝ 1 K (Ioi 0)) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = K (u y)) {A B : ℝ}
    (hA : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y) 0 ≤ A)
    (hB : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y - deriv K (u y)) 0 ≤ B)
    {y : M} (hy : y ∈ closedEBall p (ENNReal.ofReal R)) :
    ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ cyGenConst n * (1 / R + √k + √A + √B) := by
  have hpU : p ∈ eball p (ENNReal.ofReal (2 * R)) :=
    mem_eball_self (ENNReal.ofReal_pos.mpr (by linarith))
  have hA0 : 0 ≤ A := (le_max_right _ _).trans (hA p hpU)
  have hB0 : 0 ≤ B := (le_max_right _ _).trans (hB p hpU)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hy' : y ∈ closedEBall p (ENNReal.ofReal (2 * R / 2)) := by
    rwa [show 2 * R / 2 = R by ring]
  have key := chengYau_general_on_of_barrier hn (mul_nonneg hn1 hk) (by linarith) hcpt hbar hRic
    hK hu hpos hΔ hA0 hB0 (fun z hz ↦ (le_max_left _ _).trans (hA z hz))
    (fun z hz ↦ (le_max_left _ _).trans (hB z hz)) hy'
  have hbound := cyGen_bound n hn hk hA0 hB0 hR
  have hyU : y ∈ eball p (ENNReal.ofReal (2 * R)) :=
    mem_eball'.mpr (lt_of_le_of_lt (mem_closedEBall'.mp hy)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  have hy0 := hpos y hyU
  have hWo : IsOpen (eball p (ENNReal.ofReal (2 * R))) := isOpen_eball
  have hmd : MDiffAt u y :=
    ((hu y hyU).contMDiffAt (hWo.mem_nhds hyU)).mdifferentiableAt (by simp)
  have hQ : cyQ n u y = ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ^ 2 := by
    rw [cyQ, real_inner_self_eq_norm_sq]
  rw [hQ] at key
  have hX : 0 ≤ cyGenConst n * (1 / R + √k + √A + √B) := by
    have := cyGenConst_pos n
    positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hX two_ne_zero).mp ?_
  exact key.trans hbound

/-- **Theorem 11.1, reading (A) core** (the literal conclusion of `chengYau_general_of_isCompact`,
`u ∈ C^∞(M)` as printed, `K ∈ C¹([0, ∞))`). -/
theorem chengYau_general_of_barrier (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ}
    (hR : 0 < R) (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hbar : ∀ x, x ≠ p → edist p x < ENNReal.ofReal (2 * R) → ∀ η : ℝ, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧
        (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
        ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
        rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal +
          √(((n : ℝ) - 1) * (((n : ℝ) - 1) * k)) + η)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {K : ℝ → ℝ} (hK : ContDiffOn ℝ 1 K (Ici 0)) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = K (u y))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y) {A B : ℝ}
    (hA : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y) 0 ≤ A)
    (hB : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), max (K (u y) / u y - deriv K (u y)) 0 ≤ B) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤ cyGenConst n * (1 / R + √k + √A + √B) :=
  fun _ hy ↦ chengYau_general_closedEBall_of_barrier hn hk hR hcpt hbar hRic
    (hK.mono Ioi_subset_Ici_self) hu.contMDiffOn hpos hΔ hA hB (eball_subset_closedEBall hy)

/-- **Corollary 11.2, every `λ`, reading (A) core** (the literal conclusion of
`gradient_estimate_eigen_general_of_isCompact`). -/
theorem gradient_estimate_eigen_general_of_barrier (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M}
    {R : ℝ} (hR : 0 < R) (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hbar : ∀ x, x ≠ p → edist p x < ENNReal.ofReal (2 * R) → ∀ η : ℝ, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧
        (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
        ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
        rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal +
          √(((n : ℝ) - 1) * (((n : ℝ) - 1) * k)) + η)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {lam : ℝ} {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hΔ : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = lam * u y) :
    ∀ y ∈ eball p (ENNReal.ofReal R),
      ‖rgrad (E := 𝔼 n) (fun z ↦ Real.log (u z)) y‖ ≤
        cyGenConst n * (1 / R + √k + √(max lam 0)) := by
  intro y hy
  have hK : ContDiffOn ℝ 1 (fun s : ℝ ↦ lam * s) (Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hA : ∀ z ∈ eball p (ENNReal.ofReal (2 * R)), max (lam * u z / u z) 0 ≤ max lam 0 :=
    fun z hz ↦ by rw [mul_div_assoc, div_self (hpos z hz).ne', mul_one]
  have hB : ∀ z ∈ eball p (ENNReal.ofReal (2 * R)),
      max (lam * u z / u z - deriv (fun s : ℝ ↦ lam * s) (u z)) 0 ≤ 0 := fun z hz ↦ by
    rw [mul_div_assoc, div_self (hpos z hz).ne', mul_one]
    simp
  have key := chengYau_general_closedEBall_of_barrier hn hk hR hcpt hbar hRic hK hu hpos hΔ hA hB
    (eball_subset_closedEBall hy)
  simpa using key

end RicciGeometry
