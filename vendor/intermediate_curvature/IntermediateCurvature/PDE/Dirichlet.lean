module

public import IntermediateCurvature.PDE.Sobolev

/-!
# The Dirichlet problem: variational part

* `exists_minimizing_seq` (abstract): for a positive semidefinite symmetric bilinear form `B` and
  a linear form `ℓ` on a real vector space with `F(a) = B(a,a) + 2ℓ(a)` bounded below, a
  minimising sequence of `F` is fast Cauchy for `B` and satisfies the Euler–Lagrange equation in
  the limit: `ℓ(ψ) + B(φ_k, ψ) → 0` for every `ψ`. No completion is used: the proof is the
  parallelogram law and the first-variation inequality `β² ≤ (B(ψ,ψ) + 1)(F(φ_k) - inf F)`.
* `exists_dirichlet_seq`: for `h` smooth and `U` open with compact closure, there are test
  functions `φ_k` on `U`, fast Cauchy in the Dirichlet energy, with
  `∫⟪∇h + ∇φ_k, ∇ψ⟫ → 0` for every test function `ψ` on `U` (minimise `∫_U ‖∇(h + φ)‖²`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace IntermediateCurvature.PDE

/-! ### Abstract variational lemma -/

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The first-variation inequality: if `m ≤ δ' + 2 t β + t² γ` for all `t` with `0 ≤ γ`, then
`β² ≤ (γ + 1) (δ' - m)`. -/
theorem sq_le_of_forall_quadratic {m F β γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ t : ℝ, m ≤ F + 2 * t * β + t ^ 2 * γ) : β ^ 2 ≤ (γ + 1) * (F - m) := by
  set s := γ + 1 with hs
  have hs0 : 0 < s := by linarith
  set t := -β / s with ht
  have hts : t * s = -β := by rw [ht]; field_simp
  have h1 := h t
  have h2 : t ^ 2 * γ ≤ t ^ 2 * s := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
  have h3 : t ^ 2 * s = -(t * β) := by rw [sq, mul_assoc, hts]; ring
  have h4 : t * β = -(β ^ 2 / s) := by rw [ht]; ring
  have h5 : β ^ 2 / s ≤ F - m := by nlinarith
  rwa [div_le_iff₀ hs0, mul_comm] at h5

theorem exists_minimizing_seq (B : V → V → ℝ) (ℓ : V → ℝ)
    (hBadd : ∀ a b c, B (a + b) c = B a c + B b c)
    (hBsmul : ∀ (t : ℝ) a b, B (t • a) b = t * B a b)
    (hBsymm : ∀ a b, B a b = B b a) (hBnn : ∀ a, 0 ≤ B a a)
    (hℓadd : ∀ a b, ℓ (a + b) = ℓ a + ℓ b) (hℓsmul : ∀ (t : ℝ) a, ℓ (t • a) = t * ℓ a)
    {c : ℝ} (hc : ∀ a, -c ≤ B a a + 2 * ℓ a) :
    ∃ φ : ℕ → V, (∀ N k l, N ≤ k → N ≤ l → B (φ k - φ l) (φ k - φ l) ≤ (1 / 4 : ℝ) ^ N) ∧
      ∀ ψ, Tendsto (fun k ↦ ℓ ψ + B (φ k) ψ) atTop (𝓝 0) := by
  have hadd2 : ∀ a b c, B a (b + c) = B a b + B a c := by
    intro a b c; rw [hBsymm, hBadd, hBsymm b, hBsymm c]
  have hsmul2 : ∀ (t : ℝ) a b, B a (t • b) = t * B a b := by
    intro t a b; rw [hBsymm, hBsmul, hBsymm]
  set F : V → ℝ := fun a ↦ B a a + 2 * ℓ a with hF
  set S := range F with hS
  have hSne : S.Nonempty := range_nonempty F
  have hSbdd : BddBelow S := ⟨-c, by rintro _ ⟨a, rfl⟩; exact hc a⟩
  set m := sInf S with hm
  have hmle : ∀ a, m ≤ F a := fun a ↦ csInf_le hSbdd ⟨a, rfl⟩
  set δ : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ k / 4 with hδ
  have hδpos : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hex : ∀ k, ∃ a, F a < m + δ k := by
    intro k
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right m (hδpos k))
    exact ⟨a, ha⟩
  choose φ hφ using hex
  -- quadratic expansion along a line
  have hline : ∀ a ψ (t : ℝ), F (a + t • ψ) = F a + 2 * t * (ℓ ψ + B a ψ) + t ^ 2 * B ψ ψ := by
    intro a ψ t
    simp only [hF, hBadd, hadd2, hBsmul, hsmul2, hℓadd, hℓsmul, hBsymm ψ a]
    ring
  -- parallelogram law
  have hpar : ∀ a b, B (a - b) (a - b) = 2 * F a + 2 * F b - 4 * F ((1 / 2 : ℝ) • (a + b)) := by
    intro a b
    have hab : a - b = a + (-1 : ℝ) • b := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hab]
    simp only [hF, hBadd, hadd2, hBsmul, hsmul2, hℓadd, hℓsmul, smul_add, hBsymm b a]
    ring
  refine ⟨φ, fun N k l hk hl ↦ ?_, fun ψ ↦ ?_⟩
  · have h1 := hpar (φ k) (φ l)
    have h2 := hmle ((1 / 2 : ℝ) • (φ k + φ l))
    have h3 := hφ k
    have h4 := hφ l
    have h5 : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h6 : (1 / 4 : ℝ) ^ l ≤ (1 / 4 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
    simp only [hδ] at h3 h4
    linarith
  · have hsq : ∀ k, (ℓ ψ + B (φ k) ψ) ^ 2 ≤ (B ψ ψ + 1) * δ k := by
      intro k
      have h := sq_le_of_forall_quadratic (m := m) (F := F (φ k)) (hBnn ψ) fun t ↦ by
        rw [← hline]; exact hmle _
      have h' : (B ψ ψ + 1) * (F (φ k) - m) ≤ (B ψ ψ + 1) * δ k :=
        mul_le_mul_of_nonneg_left (by linarith [hφ k]) (by linarith [hBnn ψ])
      linarith
    have hδlim : Tendsto (fun k ↦ (B ψ ψ + 1) * δ k) atTop (𝓝 0) := by
      have : Tendsto δ atTop (𝓝 0) := by
        simpa [hδ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num)).div_const 4
      simpa using this.const_mul (B ψ ψ + 1)
    have hsq0 : Tendsto (fun k ↦ (ℓ ψ + B (φ k) ψ) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ sq_nonneg _) hsq hδlim
    have habs : Tendsto (fun k ↦ |ℓ ψ + B (φ k) ψ|) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq0
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr habs

end Abstract

/-! ### Application: minimising the Dirichlet energy -/

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Variational solution of the Dirichlet problem** (sequence form). For `h` smooth and `U`
open with compact closure, there are test functions `φ_k` on `U`, fast Cauchy for the Dirichlet
energy, with `∫⟪∇h, ∇ψ⟫ + ∫⟪∇φ_k, ∇ψ⟫ → 0` for every test function `ψ` on `U`. -/
theorem exists_dirichlet_seq (hμ : IsRiemannianVolume n M μ) {U : Set M} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ h) :
    ∃ φ : ℕ → M → ℝ, (∀ k, IsTestFnOn (𝔼 n) U (φ k)) ∧
      (∀ N k l, N ≤ k → N ≤ l → dirE (n := n) μ (φ k - φ l) (φ k - φ l) ≤ (1 / 4 : ℝ) ^ N) ∧
      ∀ ψ, IsTestFnOn (𝔼 n) U ψ →
        Tendsto (fun k ↦ dirE (n := n) μ h ψ + dirE (n := n) μ (φ k) ψ) atTop (𝓝 0) := by
  have := isLocallyFiniteMeasure_of_isRiemannianVolume hμ
  set T := mTestSubmodule (𝔼 n) U with hT
  set B : T → T → ℝ := fun a b ↦ dirE (n := n) μ (a : M → ℝ) (b : M → ℝ) with hB
  set ℓ : T → ℝ := fun b ↦ dirE (n := n) μ h (b : M → ℝ) with hℓ
  have hTe : ∀ a : T, IsTestFnOn (𝔼 n) U (a : M → ℝ) := fun a ↦ mem_mTestSubmodule.mp a.2
  have hBadd : ∀ a b c : T, B (a + b) c = B a c + B b c := fun a b c ↦
    dirE_add_left hμ (hTe a).1 (hTe b).1 (hTe c)
  have hBsmul : ∀ (t : ℝ) (a b : T), B (t • a) b = t * B a b := fun t a b ↦
    dirE_smul_left (hTe a).1 t
  have hℓadd : ∀ a b : T, ℓ (a + b) = ℓ a + ℓ b := fun a b ↦
    dirE_add_right hμ hh (hTe a) (hTe b)
  have hℓsmul : ∀ (t : ℝ) (a : T), ℓ (t • a) = t * ℓ a := fun t a ↦
    dirE_smul_right (hTe a).1 t
  set c := ∫ x in U, ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) h x⟫ ∂μ with hc_def
  have hc : ∀ a : T, -c ≤ B a a + 2 * ℓ a := by
    intro a
    have ha := hTe a
    have hint1 := integrable_inner_rgrad hμ ha.1 ha.1 ha.2.1
    have hint2 := integrable_inner_rgrad hμ hh ha.1 ha.2.1
    have hgh : IntegrableOn (fun x ↦ ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) h x⟫) U μ :=
      ((continuous_inner_rgrad hh hh).continuousOn.integrableOn_compact hUc).mono_set
        subset_closure
    have hind := hgh.integrable_indicator hU.measurableSet
    have hle : (fun x ↦ -(U.indicator
        (fun x ↦ ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) h x⟫) x)) ≤
        fun x ↦ ⟪rgrad (E := 𝔼 n) (a : M → ℝ) x, rgrad (E := 𝔼 n) (a : M → ℝ) x⟫ +
          2 * ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) (a : M → ℝ) x⟫ := by
      intro x
      dsimp only
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        have h0 := real_inner_self_nonneg
          (x := rgrad (E := 𝔼 n) h x + rgrad (E := 𝔼 n) (a : M → ℝ) x)
        rw [real_inner_add_add_self] at h0
        linarith
      · rw [indicator_of_notMem hx]
        have hx' : x ∉ tsupport (a : M → ℝ) := fun h' ↦ hx (ha.2.2 h')
        rw [rgrad_eq_zero_of_notMem_tsupport (E := 𝔼 n) hx']
        simp
    have hmono : ∫ x, -(U.indicator
        (fun x ↦ ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) h x⟫) x) ∂μ ≤
        ∫ x, (⟪rgrad (E := 𝔼 n) (a : M → ℝ) x, rgrad (E := 𝔼 n) (a : M → ℝ) x⟫ +
          2 * ⟪rgrad (E := 𝔼 n) h x, rgrad (E := 𝔼 n) (a : M → ℝ) x⟫) ∂μ :=
      integral_mono hind.neg (hint1.add (hint2.const_mul 2)) hle
    rw [integral_neg, integral_indicator hU.measurableSet, integral_add hint1 (hint2.const_mul 2),
      integral_const_mul] at hmono
    exact hmono
  obtain ⟨φ, hφ1, hφ2⟩ := exists_minimizing_seq B ℓ hBadd hBsmul (fun a b ↦ dirE_comm _ _)
    (fun a ↦ dirE_self_nonneg _) hℓadd hℓsmul hc
  refine ⟨fun k ↦ (φ k : M → ℝ), fun k ↦ hTe (φ k), fun N k l hk hl ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have := hφ1 N k l hk hl
    simpa [hB] using this
  · have := hφ2 ⟨ψ, mem_mTestSubmodule.mpr hψ⟩
    simpa [hB, hℓ] using this

end IntermediateCurvature.PDE
