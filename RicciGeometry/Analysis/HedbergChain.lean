module

public import RicciGeometry.Analysis.HedbergChainBasic
public import RicciGeometry.Analysis.HedbergChainGeom

/-!
# The Hedberg chain and telescoping bound

Abstract metric-measure level. Setting: `X` pseudo-extended-metric, `μ` a measure, `p ∈ X`,
`R > 0`, `B = B_R(p)`, balls `B_r(z) = eball z (ofReal r)`.

Hypotheses (all theorem-free data about the space and the pair `(u, g)`):
* `HedbergSegments p R`: unit-speed segments from points of `B` to `p`;
* `HedbergFinite μ p R`: balls centred in `B` of radius `≤ R` have measure in `(0, ∞)`;
* `HedbergMass μ p R K`: non-concentric doubling `μ(B_{2σ}(z)) ≤ K μ(B_r(w))` for `z, w ∈ B`,
  `d(z,w) ≤ σ ≤ min(R, 16 r)`, `r ≤ σ` (Bishop–Gromov, supplied later);
* `HedbergPoincare μ p R u g C`: `u` integrable on `B_r(z)` and
  `⨍_{B_r(z)} |u − u_{B_r(z)}| ≤ C r ⨍_{B_{2r}(z)} g` whenever `r ≤ R` and `B_{2r}(z) ⊆ B`;
* `u` continuous at `x`.

Conclusion `hedberg_chain_bound`: there is a chain `(s₀, z)` (`IsHedbergChain`, `s_i = (3/4)^i s₀`)
with
`|u(x) − u_{B_{R/8}(p)}| ≤ ∑_i K C s_i ⨍_{B(z_i, s_i)} g + K C R ⨍_B g`
(in `[0, ∞]`; no summability and no sign condition is needed).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology NNReal

namespace RicciGeometry

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- Positivity and finiteness of balls centred in `B_R(p)` of radius `≤ R`. -/
def HedbergFinite (μ : Measure X) (p : X) (R : ℝ) : Prop :=
  ∀ z ∈ eball p (ENNReal.ofReal R), ∀ r : ℝ, 0 < r → r ≤ R →
    μ (eball z (ENNReal.ofReal r)) ≠ 0 ∧ μ (eball z (ENNReal.ofReal r)) ≠ ∞

/-- Non-concentric doubling at the scales of the chain (one constant `K`). -/
def HedbergMass (μ : Measure X) (p : X) (R : ℝ) (K : ℝ≥0) : Prop :=
  ∀ z ∈ eball p (ENNReal.ofReal R), ∀ w ∈ eball p (ENNReal.ofReal R), ∀ σ r : ℝ,
    0 < r → r ≤ σ → σ ≤ 16 * r → σ ≤ R → edist z w ≤ ENNReal.ofReal σ →
      μ (eball z (ENNReal.ofReal (2 * σ))) ≤ (K : ℝ≥0∞) * μ (eball w (ENNReal.ofReal r))

/-- The local `(1,1)`-Poincaré inequality on balls whose double lies in `B_R(p)`. -/
def HedbergPoincare (μ : Measure X) (p : X) (R : ℝ) (u g : X → ℝ) (C : ℝ) : Prop :=
  ∀ (z : X) (r : ℝ), 0 < r → r ≤ R → eball z (ENNReal.ofReal (2 * r)) ⊆ eball p (ENNReal.ofReal R) →
    IntegrableOn u (eball z (ENNReal.ofReal r)) μ ∧
      ⨍ y in eball z (ENNReal.ofReal r),
          |u y - ⨍ w in eball z (ENNReal.ofReal r), u w ∂μ| ∂μ ≤
        C * r * ⨍ y in eball z (ENNReal.ofReal (2 * r)), g y ∂μ

variable {μ : Measure X} {p : X} {R : ℝ} {u g : X → ℝ} {C : ℝ}
  {K : ℝ≥0}

/-- One link of the chain: `S ⊆ B_{s/2}(c)`, `μ(B_{s/2}(c)) ≤ K μ(S)`, `B_s(c) ⊆ B_R(p)`. -/
theorem link_ball (hfin : HedbergFinite μ p R) (hP : HedbergPoincare μ p R u g C)
    {c : X} {s : ℝ} {S : Set X} (hs : 0 < s) (hsR : s ≤ R) (hc : c ∈ eball p (ENNReal.ofReal R))
    (hB : eball c (ENNReal.ofReal s) ⊆ eball p (ENNReal.ofReal R))
    (hS : S ⊆ eball c (ENNReal.ofReal (s / 2))) (hS0 : μ S ≠ 0)
    (hK : μ (eball c (ENNReal.ofReal (s / 2))) ≤ (K : ℝ≥0∞) * μ S) :
    |⨍ y in S, u y ∂μ - ⨍ y in eball c (ENNReal.ofReal (s / 2)), u y ∂μ| ≤
      K * (C * (s / 2) * ⨍ y in eball c (ENNReal.ofReal s), g y ∂μ) := by
  have h2 : 2 * (s / 2) = s := by ring
  obtain ⟨hint, hbd⟩ := hP c (s / 2) (by positivity) (by linarith) (by rw [h2]; exact hB)
  rw [h2] at hbd
  refine (abs_setAverage_sub_le_mul hS hS0
    (hfin c hc (s / 2) (by positivity) (by linarith)).2 hint hK).trans ?_
  gcongr

/-- **B3 (Hedberg chain bound).** -/
theorem hedberg_chain_bound (hR : 0 < R) (hseg : HedbergSegments p R) (hfin : HedbergFinite μ p R)
    (hmass : HedbergMass μ p R K) (hP : HedbergPoincare μ p R u g C) {x : X}
    (hx : x ∈ eball p (ENNReal.ofReal R)) (hu : ContinuousAt u x) :
    ∃ (s₀ : ℝ) (z : ℕ → X), IsHedbergChain p x R s₀ z ∧
      ENNReal.ofReal |u x - ⨍ y in eball p (ENNReal.ofReal (R / 8)), u y ∂μ| ≤
        ∑' i : ℕ, ENNReal.ofReal (K * C * ((3 / 4) ^ i * s₀) *
            ⨍ y in eball (z i) (ENNReal.ofReal ((3 / 4) ^ i * s₀)), g y ∂μ) +
          ENNReal.ofReal (K * C * R * ⨍ y in eball p (ENNReal.ofReal R), g y ∂μ) := by
  obtain ⟨s₀, z, hch⟩ := exists_hedbergChain hR hseg hx
  refine ⟨s₀, z, hch, ?_⟩
  obtain ⟨hs8, hs₀R, hz0, hzp, hxz, hzz⟩ := hch
  have hs₀ : 0 < s₀ := by linarith
  set s : ℕ → ℝ := fun i ↦ (3 / 4) ^ i * s₀ with hs
  have hs0 : ∀ i, 0 < s i := fun i ↦ by simp only [hs]; positivity
  have hsle : ∀ i, s i ≤ s₀ := fun i ↦ by
    have := pow_le_one₀ (n := i) (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    simp only [hs]; nlinarith
  have hsR : ∀ i, s i ≤ R := fun i ↦ by linarith [hsle i]
  have hs1 : ∀ i, s (i + 1) = 3 / 4 * s i := fun i ↦ by simp only [hs]; ring
  have hzB : ∀ i, z i ∈ eball p (ENNReal.ofReal R) := fun i ↦ by
    rw [mem_eball]
    exact lt_of_le_of_lt (hzp i) ((ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith [hs0 i]))
  have hbig : ∀ i, eball (z i) (ENNReal.ofReal (s i)) ⊆ eball p (ENNReal.ofReal R) := fun i ↦
    eball_subset_eball_of_edist_le (hzp i) (by linarith [hsR i]) (hs0 i).le
      (by simp only [hs]; linarith)
  have hp : p ∈ eball p (ENNReal.ofReal R) := mem_eball_self (ENNReal.ofReal_pos.2 hR)
  -- the balls
  set S : ℕ → Set X := fun i ↦ eball (z i) (ENNReal.ofReal (s i / 8)) with hS
  set T : ℕ → Set X := fun i ↦ eball (z i) (ENNReal.ofReal (s i / 2)) with hT
  have hST : ∀ i, S i ⊆ T i := fun i ↦
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith [hs0 i]))
  have hSfin : ∀ i, μ (S i) ≠ 0 ∧ μ (S i) ≠ ∞ := fun i ↦
    hfin (z i) (hzB i) _ (by linarith [hs0 i]) (by linarith [hsR i, hs0 i])
  have hSnext : ∀ i, S (i + 1) ⊆ T i := fun i ↦
    eball_subset_eball_of_edist_le (by rw [edist_comm]; exact hzz i) (a := s i / 4) (b := s (i + 1) / 8)
      (c := s i / 2) (by linarith [hs0 i]) (by linarith [hs0 (i + 1)])
      (by rw [hs1]; linarith [hs0 i])
  -- masses
  have hm1 : ∀ i, μ (T i) ≤ (K : ℝ≥0∞) * μ (S i) := fun i ↦ by
    have := hmass (z i) (hzB i) (z i) (hzB i) (s i / 4) (s i / 8) (by linarith [hs0 i])
      (by linarith [hs0 i]) (by linarith [hs0 i]) (by linarith [hsR i, hs0 i]) (by simp)
    have h2 : 2 * (s i / 4) = s i / 2 := by ring
    rwa [h2] at this
  have hm2 : ∀ i, μ (T i) ≤ (K : ℝ≥0∞) * μ (S (i + 1)) := fun i ↦ by
    have := hmass (z i) (hzB i) (z (i + 1)) (hzB (i + 1)) (s i / 4) (s (i + 1) / 8)
      (by linarith [hs0 (i + 1)]) (by rw [hs1]; linarith [hs0 i]) (by rw [hs1]; linarith [hs0 i])
      (by linarith [hsR i, hs0 i]) (hzz i)
    have h2 : 2 * (s i / 4) = s i / 2 := by ring
    rwa [h2] at this
  -- links along the chain
  set v : ℕ → ℝ := fun i ↦ ⨍ y in S i, u y ∂μ with hv
  set w : ℕ → ℝ := fun i ↦ ⨍ y in T i, u y ∂μ with hw
  set a : ℕ → ℝ := fun i ↦
    K * (C * (s i / 2) * ⨍ y in eball (z i) (ENNReal.ofReal (s i)), g y ∂μ) with ha
  have h1 : ∀ i, |v i - w i| ≤ a i := fun i ↦
    link_ball hfin hP (hs0 i) (hsR i) (hzB i) (hbig i) (hST i) (hSfin i).1 (hm1 i)
  have h2 : ∀ i, |v (i + 1) - w i| ≤ a i := fun i ↦
    link_ball hfin hP (hs0 i) (hsR i) (hzB i) (hbig i) (hSnext i) (hSfin (i + 1)).1 (hm2 i)
  -- the endpoint
  have hst : Tendsto s atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
      (by norm_num)).mul_const s₀
  have hS2 : ∀ i, S i ⊆ eball x (ENNReal.ofReal (2 * s i)) := fun i ↦
    eball_subset_eball_of_edist_le (by rw [edist_comm]; exact hxz i) (hs0 i).le
      (by linarith [hs0 i]) (by linarith [hs0 i])
  have hvx : Tendsto v atTop (𝓝 (u x)) :=
    tendsto_setAverage_of_continuousAt hu (by simpa using hst.const_mul 2) hS2
      (fun i ↦ (hSfin i).1) (fun i ↦ (hSfin i).2)
      (fun i ↦ (((hP (z i) (s i / 2) (by linarith [hs0 i]) (by linarith [hsR i]) (by
        have h2 : 2 * (s i / 2) = s i := by ring
        rw [h2]; exact hbig i)).1).mono_set (hST i)))
  have htel := ofReal_abs_sub_le_tsum h1 h2 hvx
  -- the start
  have hm3 : μ (eball p (ENNReal.ofReal (R / 2))) ≤ (K : ℝ≥0∞) * μ (S 0) := by
    have := hmass p hp (z 0) (hzB 0) (R / 4) (s 0 / 8) (by linarith [hs0 0])
      (by simp only [hs, pow_zero, one_mul]; linarith)
      (by simp only [hs, pow_zero, one_mul]; linarith) (by linarith)
      (by rw [edist_comm]; exact hz0)
    have h2 : 2 * (R / 4) = R / 2 := by ring
    rwa [h2] at this
  have hm4 : μ (eball p (ENNReal.ofReal (R / 2))) ≤
      (K : ℝ≥0∞) * μ (eball p (ENNReal.ofReal (R / 8))) := by
    have := hmass p hp p hp (R / 4) (R / 8) (by linarith) (by linarith) (by linarith)
      (by linarith) (by simp)
    have h2 : 2 * (R / 4) = R / 2 := by ring
    rwa [h2] at this
  have hS0sub : S 0 ⊆ eball p (ENNReal.ofReal (R / 2)) :=
    eball_subset_eball_of_edist_le hz0 (by linarith) (by linarith [hs0 0])
      (by have := hsle 0; simp only [hs, pow_zero, one_mul] at this ⊢; linarith)
  have hB'sub : eball p (ENNReal.ofReal (R / 8)) ⊆ eball p (ENNReal.ofReal (R / 2)) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal (by linarith))
  have hB'0 := (hfin p hp (R / 8) (by linarith) (by linarith)).1
  have e1 := link_ball (K := K) hfin hP (c := p) (s := R) (S := S 0) hR le_rfl hp subset_rfl
    hS0sub (hSfin 0).1 hm3
  have e2 := link_ball (K := K) hfin hP (c := p) (s := R)
    (S := eball p (ENNReal.ofReal (R / 8))) hR le_rfl hp subset_rfl hB'sub hB'0 hm4
  set A := ⨍ y in eball p (ENNReal.ofReal R), g y ∂μ with hA
  set W := ⨍ y in eball p (ENNReal.ofReal (R / 2)), u y ∂μ with hW
  set U := ⨍ y in eball p (ENNReal.ofReal (R / 8)), u y ∂μ with hU
  have hbound : |u x - U| ≤ |u x - v 0| + K * C * R * A := by
    have e3 : |v 0 - W| ≤ K * (C * (R / 2) * A) := e1
    have e4 : |U - W| ≤ K * (C * (R / 2) * A) := e2
    calc |u x - U| = |(u x - v 0) + ((v 0 - W) + (W - U))| := by ring_nf
      _ ≤ |u x - v 0| + (|v 0 - W| + |W - U|) :=
          (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ |u x - v 0| + (K * (C * (R / 2) * A) + K * (C * (R / 2) * A)) := by
          rw [abs_sub_comm W U]; gcongr
      _ = _ := by ring
  calc ENNReal.ofReal |u x - U| ≤ ENNReal.ofReal (|u x - v 0| + K * C * R * A) :=
        ENNReal.ofReal_le_ofReal hbound
    _ ≤ ENNReal.ofReal |u x - v 0| + ENNReal.ofReal (K * C * R * A) := ENNReal.ofReal_add_le
    _ ≤ _ := by
        gcongr
        refine htel.trans (le_of_eq (tsum_congr fun i ↦ ?_))
        congr 1
        simp only [ha, hs]
        ring

end RicciGeometry
