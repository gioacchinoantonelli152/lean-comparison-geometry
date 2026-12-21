module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Eigenbasis of an abstract compact symmetric operator

Generic version of `RicciGeometry/HeatConstruct/SpectralBasis.lean` and `SpectralCountable.lean`.
For a real separable Hilbert space `H` and a compact, symmetric, injective, positive operator `G`
with `‖G‖ ≤ 1`, `hmSpec_exists_basis` gives a countable Hilbert basis of eigenvectors with
eigenvalues in `(0, 1]` such that `{i | c ≤ ν i}` is finite for each `c > 0`.

Hypothesis note: separability of `H` (needed for countability of the index) and completeness are
instance arguments.
-/

@[expose] public section

noncomputable section

open Set Filter Module
open scoped RealInnerProductSpace Topology

set_option linter.unusedSectionVars false

namespace RicciGeometry

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The eigenspace of `G` for the eigenvalue `ν`. -/
def hmSpecEig (G : H →L[ℝ] H) (ν : ℝ) : Submodule ℝ H :=
  Module.End.eigenspace (G : H →ₗ[ℝ] H) ν

theorem mem_hmSpecEig {G : H →L[ℝ] H} {ν : ℝ} {x : H} :
    x ∈ hmSpecEig G ν ↔ G x = ν • x :=
  Module.End.mem_eigenspace_iff

theorem hmSpec_finiteDimensional {G : H →L[ℝ] H} (hc : IsCompactOperator G) {ν : ℝ}
    (hν : ν ≠ 0) : FiniteDimensional ℝ (hmSpecEig G ν) :=
  ContinuousLinearMap.finite_dimensional_eigenspace hc ν hν

theorem hmSpecEig_zero {G : H →L[ℝ] H} (hi : Function.Injective G) :
    hmSpecEig G 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_hmSpecEig, zero_smul] at hx
  rw [Submodule.mem_bot]
  exact hi (hx.trans (map_zero G).symm)

theorem hmSpec_eigenvalue_pos {G : H →L[ℝ] H} (hi : Function.Injective G)
    (hp : ∀ x, 0 ≤ ⟪G x, x⟫) {ν : ℝ} {x : H} (hx : x ∈ hmSpecEig G ν) (hx0 : x ≠ 0) :
    0 < ν := by
  have h := hp x
  rw [mem_hmSpecEig.1 hx] at h
  have e : ⟪ν • x, x⟫ = ν * ‖x‖ ^ 2 :=
    (real_inner_smul_left x x ν).trans (by rw [real_inner_self_eq_norm_sq])
  rw [e] at h
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have hν : 0 ≤ ν := (mul_nonneg_iff_of_pos_right hpos).1 h
  rcases hν.lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    apply hx0
    have := hmSpecEig_zero hi
    rw [← h1, this] at hx
    exact (Submodule.mem_bot ℝ).1 hx

/-- The orthonormal bases of the eigenspaces `E_ν`, `ν ≠ 0`. -/
def hmSpecBasisFam {G : H →L[ℝ] H} (hc : IsCompactOperator G) (ν : {ν : ℝ // ν ≠ 0}) :
    OrthonormalBasis (Fin (finrank ℝ (hmSpecEig G ν.1))) ℝ (hmSpecEig G ν.1) :=
  haveI := hmSpec_finiteDimensional hc ν.2
  stdOrthonormalBasis ℝ (hmSpecEig G ν.1)

/-- The index type of the eigenbasis. -/
abbrev HmSpecIndex {G : H →L[ℝ] H} (_hc : IsCompactOperator G) : Type _ :=
  Σ ν : {ν : ℝ // ν ≠ 0}, Fin (finrank ℝ (hmSpecEig G ν.1))

/-- The eigenvectors. -/
def hmSpecVec {G : H →L[ℝ] H} (hc : IsCompactOperator G) (i : HmSpecIndex hc) : H :=
  (hmSpecBasisFam hc i.1 i.2 : hmSpecEig G i.1.1)

theorem hmSpecVec_orthonormal {G : H →L[ℝ] H} (hc : IsCompactOperator G)
    (hs : (G : H →ₗ[ℝ] H).IsSymmetric) : Orthonormal ℝ (hmSpecVec hc) := by
  have hV : OrthogonalFamily ℝ (fun ν : {ν : ℝ // ν ≠ 0} ↦ hmSpecEig G ν.1)
      fun ν ↦ (hmSpecEig G ν.1).subtypeₗᵢ :=
    (LinearMap.IsSymmetric.orthogonalFamily_eigenspaces hs).comp
      (f := fun ν : {ν : ℝ // ν ≠ 0} ↦ ν.1) Subtype.coe_injective
  exact hV.orthonormal_sigma_orthonormal
    (v_family := fun ν j ↦ hmSpecBasisFam hc ν j)
    (fun ν ↦ (hmSpecBasisFam hc ν).orthonormal)

theorem hmSpecVec_eigen {G : H →L[ℝ] H} (hc : IsCompactOperator G) (i : HmSpecIndex hc) :
    G (hmSpecVec hc i) = i.1.1 • hmSpecVec hc i :=
  mem_hmSpecEig.1 (hmSpecBasisFam hc i.1 i.2).2

theorem hmSpecEig_le_span {G : H →L[ℝ] H} (hc : IsCompactOperator G)
    (hi : Function.Injective G) :
    (⨆ ν, hmSpecEig G ν) ≤ Submodule.span ℝ (Set.range (hmSpecVec hc)) := by
  refine iSup_le fun ν ↦ ?_
  by_cases h0 : ν = 0
  · subst h0; rw [hmSpecEig_zero hi]; exact bot_le
  intro y hy
  have := hmSpec_finiteDimensional hc h0
  set b := hmSpecBasisFam hc ⟨ν, h0⟩ with hb
  have h := b.sum_repr' (⟨y, hy⟩ : hmSpecEig G ν)
  have h2 : y = ∑ j, ⟪b j, (⟨y, hy⟩ : hmSpecEig G ν)⟫ • (b j : H) := by
    have := congrArg (fun z : hmSpecEig G ν ↦ (z : H)) h
    simpa using this.symm
  rw [h2]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨⟨ν, h0⟩, j⟩, rfl⟩

theorem hmSpecVec_span {G : H →L[ℝ] H} (hc : IsCompactOperator G)
    (hs : (G : H →ₗ[ℝ] H).IsSymmetric) (hi : Function.Injective G) :
    (Submodule.span ℝ (Set.range (hmSpecVec hc)))ᗮ = ⊥ := by
  have h1 : (⨆ ν, hmSpecEig G ν)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs
  rw [eq_bot_iff, ← h1]
  exact Submodule.orthogonal_le (hmSpecEig_le_span hc hi)

/-- An orthonormal family of eigenvectors of a compact operator has only finitely many
eigenvalues `≥ c > 0`. -/
theorem hmSpec_finite_ge {G : H →L[ℝ] H} (hc : IsCompactOperator G) {ι : Type*} {v : ι → H}
    (hv : Orthonormal ℝ v) {ν : ι → ℝ} (hG : ∀ i, G (v i) = ν i • v i) {c : ℝ} (hc0 : 0 < c) :
    {i | c ≤ ν i}.Finite := by
  by_contra hinf
  have hinf' : {i | c ≤ ν i}.Infinite := hinf
  let e := hinf'.natEmbedding
  have hK := hc.isCompact_closure_image_closedBall (1 : ℝ)
  have hmem : ∀ n, G (v (e n)) ∈ closure (G '' Metric.closedBall (0 : H) 1) := fun n ↦
    subset_closure ⟨v (e n), by simp [hv.1 (e n)], rfl⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hcau := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hcau
  obtain ⟨N, hN⟩ := hcau c hc0
  have key : ∀ p q : ι, p ≠ q → c ≤ ν p → c ≤ ν q → c ≤ dist (G (v p)) (G (v q)) := by
    intro p q hpq hp hq
    have hd : dist (G (v p)) (G (v q)) ^ 2 = ν p ^ 2 + ν q ^ 2 := by
      rw [dist_eq_norm, hG, hG, norm_sub_sq_real, norm_smul, norm_smul, hv.1, hv.1,
        real_inner_smul_left, real_inner_smul_right, hv.2 hpq]
      have h1 := abs_of_pos (lt_of_lt_of_le hc0 hp)
      have h2 := abs_of_pos (lt_of_lt_of_le hc0 hq)
      simp only [Real.norm_eq_abs, h1, h2]
      ring
    have h3 : c ^ 2 ≤ dist (G (v p)) (G (v q)) ^ 2 := by
      rw [hd]; nlinarith
    exact le_of_sq_le_sq (by simpa using h3) dist_nonneg
  have h1 := hN (N + 1) (Nat.le_succ N)
  have hne : ((e (φ (N + 1)) : {i | c ≤ ν i}) : ι) ≠ (e (φ N) : ι) := by
    intro h
    have := hφ.injective (e.injective (Subtype.ext h))
    omega
  have := key _ _ hne (e (φ (N + 1))).2 (e (φ N)).2
  exact absurd h1 (not_lt.2 this)

end Spectral

/-- An orthonormal family in a separable inner product space has countable index. -/
theorem hmSpec_orthonormal_countable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] {ι : Type*} {v : ι → E} (hv : Orthonormal ℝ v) :
    Countable ι := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense E
  have : ∀ i, ∃ d ∈ D, dist (v i) d < 1 / 2 := fun i ↦ by
    obtain ⟨d, hd, h⟩ := hD.exists_dist_lt (v i) (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨d, hd, h⟩
  choose d hdD hd using this
  have hinj : Function.Injective fun i ↦ (⟨d i, hdD i⟩ : D) := by
    intro i j hij
    by_contra hne
    have hdij : d i = d j := congrArg Subtype.val hij
    have h2 : dist (v i) (v j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hne]
      norm_num
    have h3 : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j) ≤ dist (v i) (d i) + dist (d i) (v j) := dist_triangle _ _ _
        _ = dist (v i) (d i) + dist (v j) (d j) := by rw [hdij, dist_comm (d j) (v j)]
        _ < 1 := by linarith [hd i, hd j]
    have h5 := dist_nonneg (x := v i) (y := v j)
    nlinarith
  have := hDc.to_subtype
  exact hinj.countable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- **Eigenbasis of a compact symmetric injective positive contraction.** -/
theorem hmSpec_exists_basis (G : H →L[ℝ] H) (hc : IsCompactOperator G)
    (hs : (G : H →ₗ[ℝ] H).IsSymmetric) (hi : Function.Injective G) (hp : ∀ x, 0 ≤ ⟪G x, x⟫)
    (h1 : ‖G‖ ≤ 1) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℝ H) (ν : ι → ℝ),
      (∀ i, 0 < ν i ∧ ν i ≤ 1) ∧ (∀ i, G (b i) = ν i • b i) ∧
        ∀ c > 0, {i | c ≤ ν i}.Finite := by
  have hon := hmSpecVec_orthonormal hc hs
  have hcount : Countable (HmSpecIndex hc) := hmSpec_orthonormal_countable hon
  have hb := HilbertBasis.coe_mkOfOrthogonalEqBot hon (hmSpecVec_span hc hs hi)
  have heig : ∀ i, G ((HilbertBasis.mkOfOrthogonalEqBot hon (hmSpecVec_span hc hs hi)) i) =
      i.1.1 • (HilbertBasis.mkOfOrthogonalEqBot hon (hmSpecVec_span hc hs hi)) i := by
    intro i
    rw [hb]
    exact hmSpecVec_eigen hc i
  have hpos : ∀ i : HmSpecIndex hc, 0 < i.1.1 := fun i ↦ by
    refine hmSpec_eigenvalue_pos hi hp (x := hmSpecVec hc i)
      (mem_hmSpecEig.2 (hmSpecVec_eigen hc i)) ?_
    intro h0
    have := hon.1 i
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  refine ⟨HmSpecIndex hc, hcount, HilbertBasis.mkOfOrthogonalEqBot hon (hmSpecVec_span hc hs hi),
    fun i ↦ i.1.1, fun i ↦ ⟨hpos i, ?_⟩, heig, fun c hc0 ↦ ?_⟩
  · have e1 := hon.1 i
    have : ‖G (hmSpecVec hc i)‖ ≤ ‖G‖ * ‖hmSpecVec hc i‖ := G.le_opNorm _
    rw [hmSpecVec_eigen hc i, norm_smul, e1, Real.norm_eq_abs, abs_of_pos (hpos i)] at this
    linarith
  · have hon' : Orthonormal ℝ (fun i ↦ (HilbertBasis.mkOfOrthogonalEqBot hon
        (hmSpecVec_span hc hs hi)) i) := HilbertBasis.orthonormal _
    exact hmSpec_finite_ge hc hon' (ν := fun i ↦ i.1.1) heig hc0

end RicciGeometry
