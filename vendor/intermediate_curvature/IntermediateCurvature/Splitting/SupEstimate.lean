module

public import IntermediateCurvature.Splitting.Excess3

/-!
# The Cheeger–Colding sup estimate for the harmonic replacement

`U = B_{16r}(x)`, `b = halfDiffFn q₁ q₂ x`, `e = excessFn q₁ q₂`, far points `q₁, q₂`
(`d(x, q_i) ≥ L r / 2`, `L ≥ 128`), `e ≤ Ψ r` on `B̄_{40r}`, and a harmonic replacement `u` of
data `β` with `|β - b| ≤ δ` on `B̄_{16r}`. Then on `U`
`|u - b| ≤ Ψ r / 2 + δ + τ' · supQ n · r`, `τ' = splitTau n ε L`
(**`abs_sub_halfDiffFn_le_of_repl`**).

Proof (two-sided comparison):
* `b + e/2 = d_{q₂} + c₂` and `b - e/2 = -d_{q₁} + c₁` (constants `c_i`);
  `Δ d_{q_i} ≤ τ := τ'/r` weakly on `B_{32r}` (`isDistSubsolOn_neg_distFn_of_far`);
* the torsion function `P` (`ΔP = 1` on `U`, `P ∈ H¹₀(U)`) satisfies `P ≥ -supQ n · r²`
  (**`exists_torsion`**: exterior radial sub-barrier `A max(16r, d_p)^{-n} + C` centred at a point `p`
  with `d(x, p) = 32 r`, *not* at `q₁`; the same `p ∉ closure U` gives `closure U ≠ univ`);
* `u + τP` (`Δ = τ`) lies below `d_{q₂} + c₂ + δ` and `u - τP` (`Δ = -τ`) above
  `-d_{q₁} + c₁ - δ` by the Poisson comparison principles of `Analysis/GoodCutoff.lean`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The torsion constant `supQ n = 48^{n+2} / (n 16ⁿ) = 2304 · 3ⁿ / n`. -/
def supQ (n : ℕ) : ℝ := 2304 * 3 ^ n / n

lemma supQ_nonneg (n : ℕ) : 0 ≤ supQ n := by unfold supQ; positivity

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Adding a constant to a Lipschitz weak subsolution. -/
theorem IsDistSubsolOn.add_const (hμ : IsRiemannianVolume n M μ) {Ω : Set M} {F : M → ℝ}
    {c : ℝ} (h : IsDistSubsolOn (n := n) μ Ω F c) {K : ℝ≥0} (hF : LipschitzWith K F) (a : ℝ) :
    IsDistSubsolOn (n := n) μ Ω (fun y ↦ F y + a) c := by
  have h0 : IsDistSubsolOn (n := n) μ Ω (fun _ ↦ a) 0 := fun ψ _ _ _ _ ↦ by
    simp only [rgrad_const, inner_zero_left, integral_zero, zero_mul, neg_zero, le_refl]
  simpa only [add_zero] using h.add_lipschitz hμ h0 hF (LipschitzWith.const a)

/-- **The torsion function of `B_{16r}(x)`** and its lower bound by the exterior radial barrier
centred at a point `p` with `d(x, p) = 32 r`. -/
theorem exists_torsion (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ) {ε r : ℝ} (hε : 0 ≤ ε)
    (hεn : 2304 * ((n : ℝ) - 1) * ε ≤ 1) (hr : 0 < r) (hRic : RicciGE n M (-(ε / r ^ 2)))
    {x p : M} (hp : distFn x p = 32 * r) :
    ∃ P : M → ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ P (eball x (ENNReal.ofReal (16 * r))) ∧
      (∀ y ∈ eball x (ENNReal.ofReal (16 * r)), rlap (𝔼 n) P y = 1) ∧
      PDE.IsH10Limit (n := n) μ (eball x (ENNReal.ofReal (16 * r))) P ∧
      ∀ y ∈ eball x (ENNReal.ofReal (16 * r)), -(supQ n * r ^ 2) ≤ P y := by
  set U := eball x (ENNReal.ofReal (16 * r)) with hU
  set S := closedEBall x (ENNReal.ofReal (16 * r)) with hS
  have hUo : IsOpen U := isOpen_eball
  have hSc : IsCompact S := isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x
    ENNReal.ofReal_ne_top
  have hUS : closure U ⊆ S := closure_minimal eball_subset_closedEBall isClosed_closedEBall
  have hUc : IsCompact (closure U) := hSc.of_isClosed_subset isClosed_closure hUS
  have hUM : closure U ≠ univ := fun h ↦ by
    have hpS : p ∈ S := hUS (h ▸ mem_univ p)
    have := distFn_le_of_mem_closedEBall (by positivity) hpS
    linarith
  obtain ⟨P, hP, hΔ, hH⟩ := PDE.exists_poisson_dirichlet hμ hUo hUc hUM
    (contMDiff_const (c := (0 : ℝ))) 1
  have hH0 : PDE.IsH10Limit (n := n) μ U P := by
    have e : (P - fun _ : M ↦ (0 : ℝ)) = P := funext fun y ↦ by simp
    rwa [e] at hH
  refine ⟨P, hP, hΔ, hH0, ?_⟩
  set A := (48 * r) ^ (n + 2) / n with hA
  have hA0 : 0 ≤ A := by positivity
  set C := -(A / (16 * r) ^ n) with hC
  set W : M → ℝ := fun y ↦ radialBarrier n A C (max (16 * r) (distFn p y)) with hW
  have hκ : 0 ≤ ε / r ^ 2 := by positivity
  have hΩ : ∀ y ∈ U, 16 * r ≤ distFn p y ∧ distFn p y ≤ 48 * r := fun y hy ↦ by
    have hy' : distFn x y < 16 * r := mem_eball_ofReal_iff.1 hy
    have t1 := distFn_triangle x y p
    have t2 := distFn_triangle p x y
    rw [distFn_symm y p] at t1
    rw [distFn_symm p x] at t2
    constructor <;> linarith
  have hκb : ((n : ℝ) - 1) * (ε / r ^ 2) * (48 * r) ^ 2 ≤ 1 := by
    have e : ((n : ℝ) - 1) * (ε / r ^ 2) * (48 * r) ^ 2 = 2304 * ((n : ℝ) - 1) * ε := by
      field_simp; ring
    rw [e]; exact hεn
  have hAn : (1 : ℝ) * (48 * r) ^ (n + 2) ≤ n * A := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have e : (n : ℝ) * ((48 * r) ^ (n + 2) / n) = (48 * r) ^ (n + 2) := by field_simp
    rw [hA, e, one_mul]
  have hsub : IsDistSubsolOn (n := n) μ U W 1 :=
    isDistSubsolOn_radialBarrier (p := p) (A := A) (C := C) (a := 16 * r) (b := 48 * r) hn hμ hκ
      hRic (by positivity) (by linarith) hκb hAn zero_le_one hUo hΩ
  obtain ⟨LW, hLW⟩ := lipschitzWith_radialBarrier hn (by positivity : (0 : ℝ) < 16 * r) A C p
  have hWle : ∀ y, W y ≤ 0 := fun y ↦ by
    have h1 : (16 * r) ^ n ≤ (max (16 * r) (distFn p y)) ^ n :=
      pow_le_pow_left₀ (by positivity) (le_max_left _ _) n
    have h2 : A / (max (16 * r) (distFn p y)) ^ n ≤ A / (16 * r) ^ n :=
      div_le_div_of_nonneg_left hA0 (by positivity) h1
    simp only [hW, radialBarrier, hC]
    linarith
  have hcmp := le_of_isDistSubsolOn_of_poisson hμ hUo hUc hUM hP hΔ hH contMDiff_const
    (LipschitzWith.const (0 : ℝ)) hLW hsub fun y _ ↦ hWle y
  intro y hy
  refine le_trans ?_ (hcmp y hy)
  have hWge : C ≤ W y := by
    simp only [hW, radialBarrier]
    have : 0 ≤ A / (max (16 * r) (distFn p y)) ^ n := div_nonneg hA0 (by positivity)
    linarith
  refine le_trans (le_of_eq ?_) hWge
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have e48 : (48 * r) ^ (n + 2) = 3 ^ n * (16 * r) ^ n * (2304 * r ^ 2) := by
    rw [show 48 * r = 3 * (16 * r) by ring, mul_pow, pow_add, pow_add]; ring
  rw [hC, hA, e48, supQ]
  field_simp

/-- **Sup estimate for the harmonic replacement of a half difference** (P0b):
`|u - b| ≤ Ψ r / 2 + δ + splitTau n ε L · supQ n · r` on `B_{16r}(x)`. -/
theorem abs_sub_halfDiffFn_le_of_repl (hn : 1 ≤ n) (hμ : IsRiemannianVolume n M μ)
    {ε r L Ψ δ : ℝ} (hε : 0 ≤ ε) (hεn : 2304 * ((n : ℝ) - 1) * ε ≤ 1) (hr : 0 < r)
    (hL : 128 ≤ L) (hRic : RicciGE n M (-(ε / r ^ 2))) {x q₁ q₂ : M}
    (hq₁ : L * r / 2 ≤ distFn x q₁) (hq₂ : L * r / 2 ≤ distFn x q₂)
    (he : ∀ y ∈ closedEBall x (ENNReal.ofReal (40 * r)), excessFn q₁ q₂ y ≤ Ψ * r)
    {β u : M → ℝ} (hR : IsHarmonicRepl (n := n) μ (eball x (ENNReal.ofReal (16 * r))) β u)
    (hβ : ∀ y ∈ closedEBall x (ENNReal.ofReal (16 * r)), |β y - halfDiffFn q₁ q₂ x y| ≤ δ) :
    ∀ y ∈ eball x (ENNReal.ofReal (16 * r)),
      |u y - halfDiffFn q₁ q₂ x y| ≤ Ψ * r / 2 + δ + splitTau n ε L * supQ n * r := by
  set U := eball x (ENNReal.ofReal (16 * r)) with hU
  set S := closedEBall x (ENNReal.ofReal (16 * r)) with hS
  have hUo : IsOpen U := isOpen_eball
  have hSc : IsCompact S := isCompact_closedEBall_of_isRiemannianManifold 𝓘(ℝ, 𝔼 n) x
    ENNReal.ofReal_ne_top
  have hUS : closure U ⊆ S := closure_minimal eball_subset_closedEBall isClosed_closedEBall
  have hUc : IsCompact (closure U) := hSc.of_isClosed_subset isClosed_closure hUS
  obtain ⟨p, hp, -⟩ := exists_point_on_segment n x q₁ (t := 32 * r) (by positivity)
    (by nlinarith)
  have hUM : closure U ≠ univ := fun h ↦ by
    have hpS : p ∈ S := hUS (h ▸ mem_univ p)
    have := distFn_le_of_mem_closedEBall (by positivity) hpS
    linarith
  obtain ⟨P, hP, hΔP, hHP, hPlow⟩ := exists_torsion hn hμ hε hεn hr hRic hp
  set τ := splitTau n ε L / r with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (splitTau_nonneg hn ε (by linarith)) hr.le
  have hU32 : U ⊆ eball x (ENNReal.ofReal (32 * r)) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hd₁ := (isDistSubsolOn_neg_distFn_of_far (μ := μ) hn hμ hε hr hL hRic hq₁).mono_set hU32
  have hd₂ := (isDistSubsolOn_neg_distFn_of_far (μ := μ) hn hμ hε hr hL hRic hq₂).mono_set hU32
  obtain ⟨Kβ, hKβ⟩ := exists_lipschitzWith_of_contMDiff hR.smooth_data hR.supp_data
  have hβ1 : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) 1 (u - β) U :=
    (hR.smooth.sub hR.smooth_data.contMDiffOn).of_le (by simp)
  -- the Poisson combinations `u + a P`
  have hcomb : ∀ a : ℝ, ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ (u + fun y ↦ a * P y) U ∧
      (∀ y ∈ U, rlap (𝔼 n) (u + fun y ↦ a * P y) y = a) ∧
      PDE.IsH10Limit (n := n) μ U ((u + fun y ↦ a * P y) - β) := fun a ↦ by
    refine ⟨hR.smooth.add (contMDiffOn_const.mul hP), fun y hy ↦ ?_, ?_⟩
    · have a₁ : CMDiffAt 2 u y := (hR.smooth.contMDiffAt (hUo.mem_nhds hy)).of_le (by simp)
      have a₂ : CMDiffAt 2 P y := (hP.contMDiffAt (hUo.mem_nhds hy)).of_le (by simp)
      have b₂ : CMDiffAt 2 (fun z ↦ a * P z) y := contMDiffAt_const.mul a₂
      rw [PDE.rlap_add_apply a₁ b₂, rlap_const_mul_apply _ a₂,
        hR.harm y hy, hΔP y hy]
      ring
    · have h := hR.h10.add hUo (hHP.const_smul a) hβ1
        ((contMDiffOn_const.mul hP).of_le (by simp))
      convert h using 1
      funext y
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
  have hfr : ∀ y ∈ frontier U, y ∈ S := fun y hy ↦ hUS (frontier_subset_closure hy)
  -- upper comparison: `u + τ P ≤ b + e/2 + δ`
  set c₂ : ℝ := -(distFn q₁ q₂) / 2 - (distFn q₂ x - distFn q₁ x) / 2 with hc₂
  have hbU : ∀ y, halfDiffFn q₁ q₂ x y + excessFn q₁ q₂ y / 2 = distFn q₂ y + c₂ := fun y ↦ by
    simp only [halfDiffFn, excessFn, hc₂, distFn]; ring
  set V : M → ℝ := fun y ↦ distFn q₂ y + (c₂ + δ) with hV
  have hVL : LipschitzWith (1 + 0) V := (lipschitzWith_distFn q₂).add (LipschitzWith.const _)
  have hVsub : IsDistSubsolOn (n := n) μ U (fun y ↦ -V y) (-τ) := by
    have h := hd₂.add_const hμ (lipschitzWith_distFn q₂).neg (-(c₂ + δ))
    have e : (fun y ↦ -V y) = fun y ↦ -distFn q₂ y + -(c₂ + δ) :=
      funext fun y ↦ by simp only [hV]; ring
    rw [e]; exact h
  have hup := le_of_isDistSubsolOn_neg_of_poisson hμ hUo hUc hUM (hcomb τ).1 (hcomb τ).2.1
    (hcomb τ).2.2 hR.smooth_data hKβ hVL hVsub fun y hy ↦ by
      have h1 := (abs_le.1 (hβ y (hfr y hy))).2
      have h2 := excessFn_nonneg q₁ q₂ y
      have h3 := hbU y
      simp only [hV]; linarith
  -- lower comparison: `b - e/2 - δ ≤ u - τ P`
  set c₁ : ℝ := distFn q₁ q₂ / 2 - (distFn q₂ x - distFn q₁ x) / 2 with hc₁
  have hbL : ∀ y, halfDiffFn q₁ q₂ x y - excessFn q₁ q₂ y / 2 = -distFn q₁ y + c₁ := fun y ↦ by
    simp only [halfDiffFn, excessFn, hc₁, distFn]; ring
  set W : M → ℝ := fun y ↦ -distFn q₁ y + (c₁ - δ) with hW
  have hWL : LipschitzWith (1 + 0) W :=
    (lipschitzWith_distFn q₁).neg.add (LipschitzWith.const _)
  have hWsub : IsDistSubsolOn (n := n) μ U W (-τ) :=
    hd₁.add_const hμ (lipschitzWith_distFn q₁).neg (c₁ - δ)
  have hlow := le_of_isDistSubsolOn_of_poisson hμ hUo hUc hUM (hcomb (-τ)).1 (hcomb (-τ)).2.1
    (hcomb (-τ)).2.2 hR.smooth_data hKβ hWL hWsub fun y hy ↦ by
      have h1 := (abs_le.1 (hβ y (hfr y hy))).1
      have h2 := excessFn_nonneg q₁ q₂ y
      have h3 := hbL y
      simp only [hW]; linarith
  -- conclusion
  intro y hy
  have hyS : y ∈ S := eball_subset_closedEBall hy
  have h1 := hup y hy
  have h2 := hlow y hy
  simp only [Pi.add_apply, hV, hW] at h1 h2
  have hP' := hPlow y hy
  have hτP : -(τ * P y) ≤ τ * (supQ n * r ^ 2) := by nlinarith
  have he' := he y (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal (by linarith)) hyS)
  have he0 := excessFn_nonneg q₁ q₂ y
  have hbU' := hbU y
  have hbL' := hbL y
  have hτr : τ * (supQ n * r ^ 2) = splitTau n ε L * supQ n * r := by
    rw [hτ]; field_simp
  rw [abs_le]
  constructor <;> nlinarith

end IntermediateCurvature
