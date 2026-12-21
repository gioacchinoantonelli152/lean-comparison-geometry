module

public import IntermediateCurvature.Metric.HopfRinow
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Complete spaces with approximate midpoints are length spaces

Used for the length property of the cross-section `Z` in Theorem 17.1: `Z` is the
completion of the level set `u_∞⁻¹(0)` with its chain (intrinsic) metric.

* `isLengthSpace_of_approxMidpoint` — a complete metric space in which every pair has
  `η`-approximate midpoints for every `η > 0` is a length space (`IsLengthSpace`): dyadic
  approximate-midpoint chains with errors `θ / 4^{n+1}` give a `(d(x, y) + θ)`-Lipschitz curve;
* `HasApproxMidpoints.completion` — approximate midpoints pass to the completion.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal NNReal

universe u

namespace RicciGeometry

open IntermediateCurvature

/-- Approximate midpoints: for all `a b` and `η > 0` there is `m` with `d(a, m), d(m, b) ≤
d(a, b)/2 + η`. -/
def HasApproxMidpoints (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ a b : X, ∀ η : ℝ, 0 < η → ∃ m, dist a m ≤ dist a b / 2 + η ∧ dist m b ≤ dist a b / 2 + η

section Chain

variable {X : Type*} [PseudoMetricSpace X]

/-- The dyadic chain built from level-dependent approximate midpoints `m n`. -/
def approxChain (m : ℕ → X → X → X) (x y : X) : ℕ → ℕ → X
  | 0, k => if k = 0 then x else y
  | n + 1, k => if k % 2 = 0 then approxChain m x y n (k / 2)
      else m n (approxChain m x y n (k / 2)) (approxChain m x y n (k / 2 + 1))

namespace approxChain

variable (m : ℕ → X → X → X) (x y : X)

omit [PseudoMetricSpace X] in
theorem succ_two_mul (n i : ℕ) : approxChain m x y (n + 1) (2 * i) = approxChain m x y n i := by
  simp [approxChain]

omit [PseudoMetricSpace X] in
theorem succ_two_mul_add_one (n i : ℕ) :
    approxChain m x y (n + 1) (2 * i + 1) =
      m n (approxChain m x y n i) (approxChain m x y n (i + 1)) := by
  rw [approxChain, ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]

omit [PseudoMetricSpace X] in
theorem zero_right (n : ℕ) : approxChain m x y n 0 = x := by
  induction n with
  | zero => simp [approxChain]
  | succ n ih => simpa using (succ_two_mul m x y n 0).trans ih

omit [PseudoMetricSpace X] in
theorem two_pow (n : ℕ) : approxChain m x y n (2 ^ n) = y := by
  induction n with
  | zero => simp [approxChain]
  | succ n ih => rw [pow_succ, mul_comm, succ_two_mul, ih]

variable {m}

/-- Consecutive points of the chain at level `n` are `≤ (d + θ)/2ⁿ - θ/4ⁿ` apart. -/
theorem dist_succ_le {θ : ℝ}
    (hm : ∀ n, ∀ a b : X, dist a (m n a b) ≤ dist a b / 2 + θ / 4 ^ (n + 1) ∧
      dist (m n a b) b ≤ dist a b / 2 + θ / 4 ^ (n + 1)) (n : ℕ) :
    ∀ k < 2 ^ n, dist (approxChain m x y n k) (approxChain m x y n (k + 1)) ≤
      (dist x y + θ) / 2 ^ n - θ / 4 ^ n := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    simp [approxChain]
  | succ n ih =>
    intro k hk
    have e : ((dist x y + θ) / 2 ^ n - θ / 4 ^ n) / 2 + θ / 4 ^ (n + 1) =
        (dist x y + θ) / 2 ^ (n + 1) - θ / 4 ^ (n + 1) := by
      rw [pow_succ, pow_succ]; field_simp; ring
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hi : i < 2 ^ n := by rw [pow_succ] at hk; omega
      rw [succ_two_mul, succ_two_mul_add_one]
      refine ((hm n _ _).1).trans ?_
      rw [← e]
      gcongr
      exact ih i hi
    · have hi : i < 2 ^ n := by rw [pow_succ] at hk; omega
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, succ_two_mul, succ_two_mul_add_one]
      refine ((hm n _ _).2).trans ?_
      rw [← e]
      gcongr
      exact ih i hi

theorem dist_le {θ : ℝ} (hθ : 0 ≤ θ)
    (hm : ∀ n, ∀ a b : X, dist a (m n a b) ≤ dist a b / 2 + θ / 4 ^ (n + 1) ∧
      dist (m n a b) b ≤ dist a b / 2 + θ / 4 ^ (n + 1)) (n : ℕ) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ 2 ^ n) :
    dist (approxChain m x y n i) (approxChain m x y n j) ≤
      ((j : ℝ) - i) * ((dist x y + θ) / 2 ^ n) := by
  calc dist (approxChain m x y n i) (approxChain m x y n j)
      ≤ ∑ k ∈ Finset.Ico i j, dist (approxChain m x y n k) (approxChain m x y n (k + 1)) :=
        dist_le_Ico_sum_dist _ hij
    _ ≤ ∑ _k ∈ Finset.Ico i j, (dist x y + θ) / 2 ^ n := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have := dist_succ_le x y hm n k (by omega)
        have : 0 ≤ θ / 4 ^ n := by positivity
        linarith
    _ = ((j : ℝ) - i) * ((dist x y + θ) / 2 ^ n) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij]

end approxChain

/-- **Approximately Lipschitz curves from approximate midpoints.** In a complete space with
approximate midpoints, for `θ > 0` any two points are joined by a `(d(x, y) + θ)`-Lipschitz
curve `γ : [0, 1] → X`. -/
theorem exists_lipschitz_curve_of_approxMidpoint [CompleteSpace X] (hmid : HasApproxMidpoints X)
    (x y : X) {θ : ℝ} (hθ : 0 < θ) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ |s - t| * (dist x y + θ) := by
  have hmid' : ∀ n : ℕ, ∀ a b : X, ∃ c, dist a c ≤ dist a b / 2 + θ / 4 ^ (n + 1) ∧
      dist c b ≤ dist a b / 2 + θ / 4 ^ (n + 1) := fun n a b ↦ hmid a b _ (by positivity)
  choose m hm using hmid'
  set C := dist x y + θ with hC
  have hC0 : 0 ≤ C := by positivity
  let c := approxChain m x y
  let u : ℝ → ℕ → X := fun t n ↦ c n ⌊t * 2 ^ n⌋₊
  have hidx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, ⌊t * 2 ^ n⌋₊ ≤ 2 ^ n := by
    intro t ht n
    have : t * 2 ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
      push_cast; exact mul_le_of_le_one_left (by positivity) ht.2
    exact (Nat.floor_le_floor this).trans (by rw [Nat.floor_natCast])
  have hcd : ∀ n {i j : ℕ}, i ≤ 2 ^ n → j ≤ 2 ^ n →
      dist (c n i) (c n j) ≤ |(j : ℝ) - i| * (C / 2 ^ n) := by
    intro n i j hi hj
    rcases le_total i j with hij | hji
    · rw [abs_of_nonneg (by simp [hij])]
      exact approxChain.dist_le x y hθ.le hm n hij hj
    · rw [dist_comm, abs_of_nonpos (by simp [hji]), neg_sub]
      exact approxChain.dist_le x y hθ.le hm n hji hi
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) 1, CauchySeq (u t) := by
    intro t ht
    refine cauchySeq_of_le_geometric_two (C := C) fun n ↦ ?_
    set k := ⌊t * 2 ^ n⌋₊
    have hk1 : 2 * k ≤ ⌊t * 2 ^ (n + 1)⌋₊ := by
      apply Nat.le_floor
      have := Nat.floor_le (show 0 ≤ t * 2 ^ n by have := ht.1; positivity)
      push_cast; rw [pow_succ]; linarith
    have hk2 : ⌊t * 2 ^ (n + 1)⌋₊ ≤ 2 * k + 1 := by
      have : ⌊t * 2 ^ (n + 1)⌋₊ < 2 * k + 2 := by
        rw [Nat.floor_lt (by have := ht.1; positivity)]
        have := Nat.lt_floor_add_one (t * 2 ^ n)
        push_cast; rw [pow_succ]; linarith
      omega
    have hu : u t n = c (n + 1) (2 * k) := (approxChain.succ_two_mul m x y n k).symm
    rw [hu]
    show dist (c (n + 1) (2 * k)) (c (n + 1) ⌊t * 2 ^ (n + 1)⌋₊) ≤ C / 2 / 2 ^ n
    refine (hcd (n + 1) (hk1.trans (hidx t ht _)) (hidx t ht _)).trans ?_
    have habs : |((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor
      · have : ((2 * k : ℕ) : ℝ) ≤ ((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hk1
        linarith
      · have : ((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
          exact_mod_cast hk2
        push_cast at this ⊢; linarith
    have hD : 0 ≤ C / 2 ^ (n + 1) := by positivity
    calc |((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ)| * (C / 2 ^ (n + 1))
        ≤ 1 * (C / 2 ^ (n + 1)) := mul_le_mul_of_nonneg_right habs hD
      _ = C / 2 / 2 ^ n := by rw [one_mul, pow_succ, mul_comm, ← div_div]
  let γ : ℝ → X := fun t ↦ if t = 0 then x else if t = 1 then y else
    if ht : t ∈ Icc (0 : ℝ) 1 then (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose else x
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u t) atTop (𝓝 (γ t)) := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0
      have : u 0 = fun _ ↦ x := funext fun n ↦ by simp [u, c, approxChain.zero_right]
      rw [show γ 0 = x by simp [γ], this]; exact tendsto_const_nhds
    by_cases h1 : t = 1
    · subst h1
      have : u 1 = fun _ ↦ y := funext fun n ↦ by
        simp only [u, c, one_mul]
        rw [show ⌊(2 : ℝ) ^ n⌋₊ = 2 ^ n by exact_mod_cast Nat.floor_natCast (2 ^ n)]
        exact approxChain.two_pow m x y n
      rw [show γ 1 = y by simp [γ], this]; exact tendsto_const_nhds
    rw [show γ t = (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose by
      simp [γ, h0, h1, ht.1, ht.2]]
    exact (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose_spec
  refine ⟨γ, by simp [γ], by simp [γ], fun s hs t ht ↦ ?_⟩
  have hT : Tendsto (fun n ↦ dist (u s n) (u t n)) atTop (𝓝 (dist (γ s) (γ t))) :=
    (hlim s hs).dist (hlim t ht)
  have hE : ∀ n, dist (u s n) (u t n) ≤
      |(⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n - (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n| * C := by
    intro n
    refine (hcd n (hidx s hs n) (hidx t ht n)).trans (le_of_eq ?_)
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    ring
  have hT' : Tendsto (fun n ↦ |(⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n - (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n| * C)
      atTop (𝓝 (|t - s| * C)) :=
    (((tendsto_floor_mul_two_pow_div ht.1).sub (tendsto_floor_mul_two_pow_div hs.1)).abs).mul_const C
  rw [abs_sub_comm]
  exact le_of_tendsto_of_tendsto' hT hT' hE

/-- The variation of a `C`-Lipschitz curve on `[0, 1]` is at most `C`. -/
theorem eVariationOn_le_of_lipschitz {γ : ℝ → X} {C : ℝ} (hC : 0 ≤ C)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ |s - t| * C) :
    eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal C := by
  refine iSup_le fun p ↦ ?_
  obtain ⟨n, u, hu, hus⟩ := p
  have hterm : ∀ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) ≤
      ENNReal.ofReal ((u (i + 1) - u i) * C) := by
    intro i _
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ((hγ _ (hus _) _ (hus _)).trans (le_of_eq ?_))
    rw [abs_of_nonneg (sub_nonneg.2 (hu (Nat.le_succ i)))]
  simp only
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (sub_nonneg.2 (hu (Nat.le_succ i))) hC, ← Finset.sum_mul,
    Finset.sum_range_sub (fun i ↦ u i)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := (hus n).2
  have h2 := (hus 0).1
  nlinarith

/-- **A complete space with approximate midpoints is a length space.** -/
theorem isLengthSpace_of_approxMidpoint [CompleteSpace X] (hmid : HasApproxMidpoints X) :
    IsLengthSpace X := by
  refine IsLengthSpace.of_forall_exists_lt fun x y r hr ↦ ?_
  rw [edist_dist] at hr
  obtain ⟨C, hC1, hC2⟩ : ∃ C : ℝ, dist x y < C ∧ ENNReal.ofReal C < r := by
    rcases eq_or_ne r ⊤ with rfl | hne
    · exact ⟨dist x y + 1, by linarith, ENNReal.ofReal_lt_top⟩
    · have hr' : dist x y < r.toReal := by
        rwa [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, ENNReal.ofReal_toReal hne]
      refine ⟨(dist x y + r.toReal) / 2, by linarith, ?_⟩
      have hlt : (dist x y + r.toReal) / 2 < r.toReal := by linarith
      calc ENNReal.ofReal ((dist x y + r.toReal) / 2) < ENNReal.ofReal r.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := x) (y := y)])).2 hlt
        _ = r := ENNReal.ofReal_toReal hne
  obtain ⟨γ, h0, h1, hγ⟩ := exists_lipschitz_curve_of_approxMidpoint hmid x y
    (θ := (C - dist x y) / 2) (by linarith)
  have hC' : 0 ≤ dist x y + (C - dist x y) / 2 := by linarith [dist_nonneg (x := x) (y := y)]
  refine ⟨γ, ?_, h0, h1, ?_⟩
  · refine (LipschitzOnWith.of_dist_le_mul (K := ⟨_, hC'⟩) fun s hs t ht ↦ ?_).continuousOn
    rw [Real.dist_eq, mul_comm]
    exact hγ s hs t ht
  · refine (eVariationOn_le_of_lipschitz hC' hγ).trans_lt (lt_of_le_of_lt ?_ hC2)
    exact ENNReal.ofReal_le_ofReal (by linarith)

end Chain

/-- Approximate midpoints pass to the completion. -/
theorem HasApproxMidpoints.completion {X : Type*} [MetricSpace X] (h : HasApproxMidpoints X) :
    HasApproxMidpoints (UniformSpace.Completion X) := by
  intro ξ ζ η hη
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt ξ
    (by positivity : 0 < η / 4)
  obtain ⟨b, hb⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt ζ
    (by positivity : 0 < η / 4)
  obtain ⟨m, hm1, hm2⟩ := h a b (η / 4) (by positivity)
  have hab : dist a b ≤ dist ξ ζ + η / 2 := by
    rw [← UniformSpace.Completion.dist_eq]
    have := dist_triangle4 (a : UniformSpace.Completion X) ξ ζ b
    rw [dist_comm (a : UniformSpace.Completion X) ξ] at this
    linarith
  refine ⟨m, ?_, ?_⟩
  · have := dist_triangle ξ a m
    rw [UniformSpace.Completion.dist_eq] at this
    linarith
  · have := dist_triangle (m : UniformSpace.Completion X) b ζ
    rw [UniformSpace.Completion.dist_eq, dist_comm (b : UniformSpace.Completion X)] at this
    linarith

end RicciGeometry
