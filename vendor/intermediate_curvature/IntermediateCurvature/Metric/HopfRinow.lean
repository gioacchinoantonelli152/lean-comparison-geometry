module

public import IntermediateCurvature.Metric.LengthSpace
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The Hopf–Rinow–Cohn-Vossen theorem for length spaces

* `IsLengthSpace.properSpace` : a complete, locally compact length (pseudo)metric space is proper
  (Hopf–Rinow–Cohn-Vossen).
* `IsLengthSpace.exists_midpoint` : in a proper length space exact midpoints exist.
* `exists_constSpeed_geodesic_of_midpoints` : in a complete pseudometric space with exact midpoints
  any two points are joined by a constant-speed geodesic `γ : [0,1] → X`,
  `d(γ s, γ t) = |s - t| d(x,y)` (dyadic midpoint construction).
* `IsLengthSpace.exists_constSpeed_geodesic` (proper length spaces), with the length identity
  `eVariationOn γ (Icc 0 1) = edist x y` (`eVariationOn_eq_of_constSpeed`): the curve is a
  shortest path; `IsLengthSpace.exists_shortestPath` : unit-speed version in a metric space.
* EMetric forms (connected spaces, where distances are finite):
  `IsLengthSpace.isCompact_closedEBall`, `IsLengthSpace.exists_constSpeed_geodesic_edist`,
  `IsLengthSpace.exists_shortestPath_edist`.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace IntermediateCurvature

variable {X : Type*}

section Proper

variable [PseudoMetricSpace X]

/-- Hopf–Rinow–Cohn-Vossen: in a complete, locally compact length space, closed balls are
compact. -/
theorem IsLengthSpace.isCompact_closedBall [CompleteSpace X] [LocallyCompactSpace X]
    (h : IsLengthSpace X) (x : X) (r : ℝ) : IsCompact (closedBall x r) := by
  let T : Set ℝ := {r | IsCompact (closedBall x r)}
  have hmono : ∀ {r r'}, r ≤ r' → r' ∈ T → r ∈ T := fun hrr' hr' =>
    IsCompact.of_isClosed_subset hr' isClosed_closedBall (closedBall_subset_closedBall hrr')
  -- some positive radius is compact
  obtain ⟨δ₀, hδ₀, hK₀⟩ := (isCompact_singleton (x := x)).exists_isCompact_cthickening
  rw [cthickening_singleton x hδ₀.le] at hK₀
  have h0T : (0 : ℝ) ∈ T := hmono hδ₀.le hK₀
  -- Step A: compactness passes to the supremum
  have stepA : ∀ R, 0 ≤ R → (∀ r < R, r ∈ T) → R ∈ T := by
    intro R hR hlt
    show IsCompact (closedBall x R)
    rw [isCompact_iff_totallyBounded_isComplete]
    refine ⟨?_, isClosed_closedBall.isComplete⟩
    rw [Metric.totallyBounded_iff]
    intro ε hε
    have hK : IsCompact (closedBall x (R - ε / 2)) := hlt _ (by linarith)
    obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 4) (by positivity)
    refine ⟨insert x t, htf.insert x, fun z hz => ?_⟩
    have hzx : dist x z ≤ R := by rw [dist_comm]; exact hz
    simp only [mem_iUnion, mem_insert_iff, exists_prop]
    by_cases hz' : dist x z ≤ R - ε / 2
    · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht (show z ∈ closedBall x (R - ε / 2) by
        rw [mem_closedBall, dist_comm]; exact hz'))
      exact ⟨y, Or.inr hy, mem_ball.2 ((mem_ball.1 hzy).trans (by linarith))⟩
    · push Not at hz'
      by_cases hRε : R - ε / 2 < 0
      · exact ⟨x, Or.inl rfl, mem_ball.2 (by rw [dist_comm]; linarith)⟩
      push Not at hRε
      obtain ⟨w, hxw, hwz⟩ := h.exists_dist_eq_le x z hRε hz'.le (ε := ε / 4) (by positivity)
      obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (ht (show w ∈ closedBall x (R - ε / 2) by
        rw [mem_closedBall, dist_comm, hxw]))
      refine ⟨y, Or.inr hy, mem_ball.2 ?_⟩
      have := dist_triangle z w y
      rw [mem_ball] at hwy
      rw [dist_comm] at hwz
      linarith
  -- Step B: compactness propagates beyond a compact ball
  have stepB : ∀ R, 0 ≤ R → R ∈ T → ∃ δ > 0, R + δ ∈ T := by
    intro R hR hRT
    obtain ⟨δ, hδ, hKδ⟩ := (show IsCompact (closedBall x R) from hRT).exists_isCompact_cthickening
    refine ⟨δ / 2, by positivity, ?_⟩
    refine hKδ.of_isClosed_subset isClosed_closedBall fun z hz => ?_
    have hzx : dist x z ≤ R + δ / 2 := by rw [dist_comm]; exact hz
    by_cases hz' : dist x z ≤ R
    · exact self_subset_cthickening _ (by rw [mem_closedBall, dist_comm]; exact hz')
    · push Not at hz'
      obtain ⟨w, hxw, hwz⟩ := h.exists_dist_eq_le x z hR hz'.le (ε := δ / 2) (by positivity)
      refine mem_cthickening_of_dist_le z w δ _ (by rw [mem_closedBall, dist_comm, hxw]) ?_
      rw [dist_comm]; linarith
  -- conclude by a supremum argument
  by_contra hr
  have hbdd : BddAbove T := ⟨r, fun s hs => by
    by_contra hsr
    exact hr (hmono (le_of_not_ge hsr) hs)⟩
  have hne : T.Nonempty := ⟨0, h0T⟩
  set R := sSup T with hRdef
  have hR0 : 0 ≤ R := le_csSup hbdd h0T
  have hRT : R ∈ T := stepA R hR0 fun s hs => by
    obtain ⟨s', hs'T, hss'⟩ := exists_lt_of_lt_csSup hne hs
    exact hmono hss'.le hs'T
  obtain ⟨δ, hδ, hRδ⟩ := stepB R hR0 hRT
  have := le_csSup hbdd hRδ
  linarith

/-- **Hopf–Rinow–Cohn-Vossen theorem.** A complete, locally compact length (pseudo)metric space
is proper. -/
theorem IsLengthSpace.properSpace [CompleteSpace X] [LocallyCompactSpace X]
    (h : IsLengthSpace X) : ProperSpace X :=
  ⟨fun x r => h.isCompact_closedBall x r⟩

/-- In a proper length space exact midpoints exist. -/
theorem IsLengthSpace.exists_midpoint [ProperSpace X] (h : IsLengthSpace X) (x y : X) :
    ∃ z, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  have hz : ∀ n : ℕ, ∃ z, dist x z = dist x y / 2 ∧ dist z y ≤ dist x y / 2 + 1 / ((n : ℝ) + 1) :=
    fun n => h.exists_approx_midpoint x y (by positivity)
  choose zs hzx hzy using hz
  have hmem : ∀ n, zs n ∈ closedBall x (dist x y / 2) := fun n => by
    rw [mem_closedBall, dist_comm, hzx n]
  obtain ⟨z, hzK, φ, hφ, hlim⟩ := (ProperSpace.isCompact_closedBall x (dist x y / 2)).tendsto_subseq hmem
  have h1 : dist x z ≤ dist x y / 2 := by rw [dist_comm]; exact hzK
  have h2 : dist z y ≤ dist x y / 2 := by
    have hT : Tendsto (fun n => dist (zs (φ n)) y) atTop (𝓝 (dist z y)) :=
      hlim.dist tendsto_const_nhds
    have hB : Tendsto (fun n : ℕ => dist x y / 2 + 1 / ((φ n : ℝ) + 1)) atTop
        (𝓝 (dist x y / 2)) := by
      have := (tendsto_const_nhds (x := dist x y / 2) (f := (atTop : Filter ℕ))).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
      simpa using this
    exact le_of_tendsto_of_tendsto' hT hB fun n => hzy (φ n)
  have h3 := dist_triangle x z y
  exact ⟨z, by linarith, by linarith⟩

end Proper

section Geodesic

variable [PseudoMetricSpace X]

/-- If consecutive points of a chain are `s`-close and the endpoints are `N s` apart, the chain is
isometric to `{0, s, …, N s}`. -/
theorem dist_eq_of_chain {p : ℕ → X} {N : ℕ} {s : ℝ}
    (hstep : ∀ k < N, dist (p k) (p (k + 1)) ≤ s) (hend : N * s ≤ dist (p 0) (p N))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : dist (p i) (p j) = ((j : ℝ) - i) * s := by
  have up : ∀ a b, a ≤ b → b ≤ N → dist (p a) (p b) ≤ ((b : ℝ) - a) * s := by
    intro a b hab hb
    calc dist (p a) (p b) ≤ ∑ k ∈ Finset.Ico a b, dist (p k) (p (k + 1)) :=
          dist_le_Ico_sum_dist p hab
      _ ≤ ∑ _k ∈ Finset.Ico a b, s := Finset.sum_le_sum fun k hk => hstep k (by
          rw [Finset.mem_Ico] at hk; omega)
      _ = ((b : ℝ) - a) * s := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
  refine le_antisymm (up i j hij hj) ?_
  have h1 := up 0 i (Nat.zero_le i) (hij.trans hj)
  have h2 := up j N hj le_rfl
  have h3 := dist_triangle (p 0) (p i) (p N)
  have h4 := dist_triangle (p i) (p j) (p N)
  push_cast at h1
  nlinarith

/-- The dyadic chain built from a midpoint function `m`: at level `n` it has `2ⁿ + 1` points
`dyadicChain m x y n k`, `0 ≤ k ≤ 2ⁿ`; level `n + 1` keeps the points of level `n` at even indices
and inserts midpoints at odd indices. -/
def dyadicChain (m : X → X → X) (x y : X) : ℕ → ℕ → X
  | 0, k => if k = 0 then x else y
  | n + 1, k => if k % 2 = 0 then dyadicChain m x y n (k / 2)
      else m (dyadicChain m x y n (k / 2)) (dyadicChain m x y n (k / 2 + 1))

namespace dyadicChain

variable (m : X → X → X) (x y : X)

omit [PseudoMetricSpace X] in
theorem succ_two_mul (n i : ℕ) : dyadicChain m x y (n + 1) (2 * i) = dyadicChain m x y n i := by
  simp [dyadicChain]

omit [PseudoMetricSpace X] in
theorem succ_two_mul_add_one (n i : ℕ) :
    dyadicChain m x y (n + 1) (2 * i + 1) =
      m (dyadicChain m x y n i) (dyadicChain m x y n (i + 1)) := by
  rw [dyadicChain, ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]

omit [PseudoMetricSpace X] in
theorem zero_right (n : ℕ) : dyadicChain m x y n 0 = x := by
  induction n with
  | zero => simp [dyadicChain]
  | succ n ih => simpa using (succ_two_mul m x y n 0).trans ih

omit [PseudoMetricSpace X] in
theorem two_pow (n : ℕ) : dyadicChain m x y n (2 ^ n) = y := by
  induction n with
  | zero => simp [dyadicChain]
  | succ n ih => rw [pow_succ, mul_comm, succ_two_mul, ih]

variable {m}

/-- Consecutive points of the chain at level `n` are `d(x,y)/2ⁿ` apart. -/
theorem dist_succ (hm : ∀ a b : X, dist a (m a b) = dist a b / 2 ∧ dist (m a b) b = dist a b / 2)
    (n : ℕ) : ∀ k < 2 ^ n,
      dist (dyadicChain m x y n k) (dyadicChain m x y n (k + 1)) = dist x y / 2 ^ n := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    simp [dyadicChain]
  | succ n ih =>
    intro k hk
    have hdiv : dist x y / 2 ^ (n + 1) = dist x y / 2 ^ n / 2 := by rw [pow_succ, div_div]
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hi : i < 2 ^ n := by rw [pow_succ] at hk; omega
      rw [succ_two_mul, succ_two_mul_add_one, (hm _ _).1, ih i hi, hdiv]
    · have hi : i < 2 ^ n := by rw [pow_succ] at hk; omega
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, succ_two_mul, succ_two_mul_add_one,
        (hm _ _).2, ih i hi, hdiv]

/-- The chain at level `n` is isometric to `{0, d/2ⁿ, …, d}`. -/
theorem dist_eq (hm : ∀ a b : X, dist a (m a b) = dist a b / 2 ∧ dist (m a b) b = dist a b / 2)
    (n : ℕ) {i j : ℕ} (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ n) :
    dist (dyadicChain m x y n i) (dyadicChain m x y n j) =
      |(j : ℝ) - i| * (dist x y / 2 ^ n) := by
  have key : ∀ {i j : ℕ}, i ≤ j → j ≤ 2 ^ n →
      dist (dyadicChain m x y n i) (dyadicChain m x y n j) = ((j : ℝ) - i) * (dist x y / 2 ^ n) :=
    fun hij hj => dist_eq_of_chain (N := 2 ^ n) (fun k hk => (dist_succ x y hm n k hk).le)
      (by rw [zero_right, two_pow]; push_cast; field_simp; exact le_rfl) hij hj
  rcases le_total i j with hij | hji
  · rw [key hij hj, abs_of_nonneg (by simp [hij])]
  · rw [dist_comm, key hji hi, abs_of_nonpos (by simp [hji]), neg_sub]

end dyadicChain

/-- `⌊t 2ⁿ⌋₊ / 2ⁿ → t`. -/
theorem tendsto_floor_mul_two_pow_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n) atTop (𝓝 t) := by
  have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => t - ((1 : ℝ) / 2) ^ n)
    (h := fun _ => t) (by simpa using tendsto_const_nhds.sub hpow) tendsto_const_nhds
    (fun n => ?_) (fun n => ?_)
  · have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have := Nat.sub_one_lt_floor (t * 2 ^ n)
    simp only
    rw [le_div_iff₀ h2, sub_mul, one_div_pow, one_div, inv_mul_cancel₀ h2.ne']
    linarith
  · have h2 : (0 : ℝ) < 2 ^ n := by positivity
    simp only
    rw [div_le_iff₀ h2]
    exact Nat.floor_le (by positivity)

/-- **Geodesics from midpoints.** In a complete pseudometric space with exact midpoints, any two
points are joined by a constant-speed geodesic parametrized by `[0,1]`. -/
theorem exists_constSpeed_geodesic_of_midpoints [CompleteSpace X]
    (hmid : ∀ a b : X, ∃ z, dist a z = dist a b / 2 ∧ dist z b = dist a b / 2) (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y := by
  choose m hm using hmid
  have hm' : ∀ a b : X, dist a (m a b) = dist a b / 2 ∧ dist (m a b) b = dist a b / 2 :=
    fun a b => hm a b
  set D := dist x y
  let c := dyadicChain m x y
  let u : ℝ → ℕ → X := fun t n => c n ⌊t * 2 ^ n⌋₊
  have hidx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, ⌊t * 2 ^ n⌋₊ ≤ 2 ^ n := by
    intro t ht n
    have : t * 2 ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
      push_cast; exact mul_le_of_le_one_left (by positivity) ht.2
    exact (Nat.floor_le_floor this).trans (by rw [Nat.floor_natCast])
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) 1, CauchySeq (u t) := by
    intro t ht
    refine cauchySeq_of_le_geometric_two (C := D) fun n => ?_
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
    have hu : u t n = c (n + 1) (2 * k) := (dyadicChain.succ_two_mul m x y n k).symm
    rw [hu]
    show dist (c (n + 1) (2 * k)) (c (n + 1) ⌊t * 2 ^ (n + 1)⌋₊) ≤ D / 2 / 2 ^ n
    rw [dyadicChain.dist_eq x y hm' (n + 1) (hk1.trans (hidx t ht _)) (hidx t ht _)]
    have habs : |((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor
      · have : ((2 * k : ℕ) : ℝ) ≤ ((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hk1
        linarith
      · have : ((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hk2
        push_cast at this ⊢; linarith
    have hD : 0 ≤ D / 2 ^ (n + 1) := by positivity
    calc |((⌊t * 2 ^ (n + 1)⌋₊ : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ)| * (D / 2 ^ (n + 1))
        ≤ 1 * (D / 2 ^ (n + 1)) := mul_le_mul_of_nonneg_right habs hD
      _ = D / 2 / 2 ^ n := by rw [one_mul, pow_succ, mul_comm, ← div_div]
  -- the curve
  let γ : ℝ → X := fun t => if t = 0 then x else if t = 1 then y else
    if ht : t ∈ Icc (0 : ℝ) 1 then (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose else x
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (u t) atTop (𝓝 (γ t)) := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0
      have : u 0 = fun _ => x := funext fun n => by simp [u, c, dyadicChain.zero_right]
      rw [show γ 0 = x by simp [γ], this]; exact tendsto_const_nhds
    by_cases h1 : t = 1
    · subst h1
      have : u 1 = fun _ => y := funext fun n => by
        simp only [u, c, one_mul]
        rw [show ⌊(2 : ℝ) ^ n⌋₊ = 2 ^ n by exact_mod_cast Nat.floor_natCast (2 ^ n)]
        exact dyadicChain.two_pow m x y n
      rw [show γ 1 = y by simp [γ], this]; exact tendsto_const_nhds
    rw [show γ t = (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose by simp [γ, h0, h1, ht.1, ht.2]]
    exact (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose_spec
  refine ⟨γ, by simp [γ], by simp [γ], fun s hs t ht => ?_⟩
  have hT : Tendsto (fun n => dist (u s n) (u t n)) atTop (𝓝 (dist (γ s) (γ t))) :=
    (hlim s hs).dist (hlim t ht)
  have hE : ∀ n, dist (u s n) (u t n) =
      |(⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n - (⌊s * 2 ^ n⌋₊ : ℝ) / 2 ^ n| * D := by
    intro n
    simp only [u, c]
    rw [dyadicChain.dist_eq x y hm' n (hidx s hs n) (hidx t ht n), ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    ring
  have hT' : Tendsto (fun n => dist (u s n) (u t n)) atTop (𝓝 (|t - s| * D)) := by
    simp_rw [hE]
    exact (((tendsto_floor_mul_two_pow_div ht.1).sub
      (tendsto_floor_mul_two_pow_div hs.1)).abs).mul_const D
  rw [tendsto_nhds_unique hT hT', abs_sub_comm]

/-- A constant-speed geodesic `[0,1] → X` from `x` to `y` has length `d(x,y)`: it is a shortest
path. -/
theorem eVariationOn_eq_of_constSpeed {γ : ℝ → X} {x y : X} (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y) :
    eVariationOn γ (Icc 0 1) = edist x y := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p => ?_
    obtain ⟨n, u, hu, hus⟩ := p
    have hterm : ∀ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) =
        ENNReal.ofReal ((u (i + 1) - u i) * dist x y) := by
      intro i _
      rw [edist_dist, hγ _ (hus _) _ (hus _), abs_of_nonneg (sub_nonneg.2 (hu (Nat.le_succ i)))]
    simp only
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.2 (hu (Nat.le_succ i))) dist_nonneg, ← Finset.sum_mul,
      Finset.sum_range_sub (fun i => u i), edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hus n).2
    have h2 := (hus 0).1
    nlinarith [dist_nonneg (x := x) (y := y)]
  · rw [← h0, ← h1]
    exact eVariationOn.edist_le γ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- In a proper length space any two points are joined by a constant-speed geodesic
`γ : [0,1] → X`, which is a shortest path. -/
theorem IsLengthSpace.exists_constSpeed_geodesic [ProperSpace X] (h : IsLengthSpace X)
    (x y : X) : ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y) ∧
      ContinuousOn γ (Icc 0 1) ∧ eVariationOn γ (Icc 0 1) = edist x y := by
  obtain ⟨γ, h0, h1, hγ⟩ := exists_constSpeed_geodesic_of_midpoints h.exists_midpoint x y
  refine ⟨γ, h0, h1, hγ, ?_, eVariationOn_eq_of_constSpeed h0 h1 hγ⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨dist x y, dist_nonneg⟩) fun s hs t ht => ?_).continuousOn
  rw [hγ s hs t ht, Real.dist_eq]
  exact le_of_eq (mul_comm _ _)

/-- **Shortest paths** (metric spaces, unit speed). In a proper length metric space any two points
`x, y` are joined by an isometric embedding `γ : [0, d(x,y)] → X`. -/
theorem IsLengthSpace.exists_shortestPath {X : Type*} [MetricSpace X] [ProperSpace X]
    (h : IsLengthSpace X) (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t| := by
  obtain ⟨γ, h0, h1, hγ, -⟩ := h.exists_constSpeed_geodesic x y
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hD | hD
  · have hxy : x = y := dist_eq_zero.1 hD.symm
    refine ⟨fun _ => x, rfl, hxy, fun s hs t ht => ?_⟩
    rw [← hD] at hs ht
    have : s = t := by linarith [hs.1, hs.2, ht.1, ht.2]
    simp [this]
  · refine ⟨fun t => γ (t / dist x y), by simpa using h0, by
      show γ (dist x y / dist x y) = y; rw [div_self hD.ne']; exact h1,
      fun s hs t ht => ?_⟩
    have hmem : ∀ r ∈ Icc 0 (dist x y), r / dist x y ∈ Icc (0 : ℝ) 1 := fun r hr =>
      ⟨div_nonneg hr.1 hD.le, (div_le_one hD).2 hr.2⟩
    simp only
    rw [hγ _ (hmem s hs) _ (hmem t ht), ← sub_div, abs_div, abs_of_pos hD, div_mul_cancel₀ _ hD.ne']

/-- Corollary: complete, locally compact length spaces are geodesic. -/
theorem IsLengthSpace.exists_constSpeed_geodesic_of_complete [CompleteSpace X]
    [LocallyCompactSpace X] (h : IsLengthSpace X) (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y) ∧
      ContinuousOn γ (Icc 0 1) ∧ eVariationOn γ (Icc 0 1) = edist x y :=
  haveI := h.properSpace
  h.exists_constSpeed_geodesic x y

/-- Corollary: exact midpoints exist in complete, locally compact length spaces. -/
theorem IsLengthSpace.exists_midpoint_of_complete [CompleteSpace X] [LocallyCompactSpace X]
    (h : IsLengthSpace X) (x y : X) :
    ∃ z, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 :=
  haveI := h.properSpace
  h.exists_midpoint x y

end Geodesic

section EMetric

/-! ### EMetric forms (connected spaces) -/

/-- Hopf–Rinow–Cohn-Vossen, emetric form: in a connected, complete, locally compact length
pseudo-emetric space, closed balls of finite radius are compact. -/
theorem IsLengthSpace.isCompact_closedEBall [PseudoEMetricSpace X] [ConnectedSpace X]
    [CompleteSpace X] [LocallyCompactSpace X] (h : IsLengthSpace X) (x : X) {r : ℝ≥0∞}
    (hr : r ≠ ⊤) : IsCompact (closedEBall x r) := by
  let _ : PseudoMetricSpace X :=
    PseudoEMetricSpace.toPseudoMetricSpace edist_ne_top_of_connectedSpace
  have := (h : IsLengthSpace X).isCompact_closedBall x r.toReal
  rwa [← closedEBall_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr] at this

/-- Geodesics, emetric form: in a connected, complete, locally compact length pseudo-emetric
space any two points are joined by a constant-speed shortest path `γ : [0,1] → X`. -/
theorem IsLengthSpace.exists_constSpeed_geodesic_edist [PseudoEMetricSpace X] [ConnectedSpace X]
    [CompleteSpace X] [LocallyCompactSpace X] (h : IsLengthSpace X) (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        edist (γ s) (γ t) = ENNReal.ofReal |s - t| * edist x y) ∧
      ContinuousOn γ (Icc 0 1) ∧ eVariationOn γ (Icc 0 1) = edist x y := by
  let _ : PseudoMetricSpace X :=
    PseudoEMetricSpace.toPseudoMetricSpace edist_ne_top_of_connectedSpace
  obtain ⟨γ, h0, h1, hγ, hc, hv⟩ := (h : IsLengthSpace X).exists_constSpeed_geodesic_of_complete x y
  refine ⟨γ, h0, h1, fun s hs t ht => ?_, hc, hv⟩
  rw [edist_dist, edist_dist, hγ s hs t ht, ENNReal.ofReal_mul (abs_nonneg _)]

/-- Shortest paths, emetric form (unit speed): in a connected, complete, locally compact length
emetric space any two points `x, y` are joined by an isometric embedding of
`[0, (edist x y).toReal]`. -/
theorem IsLengthSpace.exists_shortestPath_edist [EMetricSpace X] [ConnectedSpace X]
    [CompleteSpace X] [LocallyCompactSpace X] (h : IsLengthSpace X) (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ (edist x y).toReal = y ∧
      ∀ s ∈ Icc 0 (edist x y).toReal, ∀ t ∈ Icc 0 (edist x y).toReal,
        edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  let _ : MetricSpace X := EMetricSpace.toMetricSpace edist_ne_top_of_connectedSpace
  have := (h : IsLengthSpace X).properSpace
  obtain ⟨γ, h0, h1, hγ⟩ := (h : IsLengthSpace X).exists_shortestPath x y
  refine ⟨γ, h0, h1, fun s hs t ht => ?_⟩
  rw [edist_dist, hγ s hs t ht]

end EMetric

end IntermediateCurvature
