module

public import RicciGeometry.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The isodiametric inequality

For every set `E ⊆ ℝⁿ` (`n ≥ 1`), `Lⁿ(E) ≤ ω_n (diam E / 2)ⁿ`
(`volume_le_unitBallVolume_mul_ediam_div_two_pow`), with `ω_n = unitBallVolume n` the volume of
the Euclidean unit ball (`unitBallVolume_natCast_eq`).

Proof (Evans–Gariepy, §2.2): Steiner symmetrization in each of the `n` coordinate directions.
The symmetrization `steiner j E` in direction `j` replaces each line parallel to `e_j` meeting `E`
in a set of length `ℓ` by the open interval of length `ℓ` centred on the hyperplane `x_j = 0`.
It preserves measurability and Lebesgue measure (Fubini, through the marginal integrals of
`Mathlib.MeasureTheory.Integral.Marginal`), does not increase the squared diameter, keeps the
symmetries in the other coordinate directions and creates the symmetry in direction `j`. After the
`n` symmetrizations the set is invariant under `x ↦ -x`, hence contained in the closed ball of
radius `diam E / 2`.

The symmetrization is carried out on `Fin n → ℝ` (product Lebesgue measure); the Euclidean
statement is transported along `WithLp.toLp 2`, which is measure preserving.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Function Metric
open scoped ENNReal

namespace RicciGeometry

namespace Steiner

variable {n : ℕ}

/-- The reflection `x ↦ (x₁, …, -xᵢ, …, xₙ)` in the coordinate hyperplane `xᵢ = 0`. -/
def refl (i : Fin n) (x : Fin n → ℝ) : Fin n → ℝ := update x i (-x i)

/-- `E` is invariant under the reflection in the hyperplane `xᵢ = 0`. -/
def IsReflInv (i : Fin n) (E : Set (Fin n → ℝ)) : Prop := ∀ x, refl i x ∈ E ↔ x ∈ E

/-- The length of the slice of `E` through `x` in direction `j`. -/
def sliceLength (j : Fin n) (E : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ≥0∞ :=
  volume (update x j ⁻¹' E)

/-- Steiner symmetrization in direction `j` (open-interval variant): the slice through `x` is
replaced by the open interval `|t| < ℓ / 2`, `ℓ` the length of the original slice. -/
def steiner (j : Fin n) (E : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ENNReal.ofReal (2 * |x j|) < sliceLength j E x}

theorem sliceLength_update (j : Fin n) (E : Set (Fin n → ℝ)) (x : Fin n → ℝ) (t : ℝ) :
    sliceLength j E (update x j t) = sliceLength j E x := by
  unfold sliceLength
  congr 1
  ext s
  simp [update_idem]

theorem update_preimage_steiner (j : Fin n) (E : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    update x j ⁻¹' steiner j E = {s : ℝ | ENNReal.ofReal (2 * |s|) < sliceLength j E x} := by
  ext s
  simp [steiner, sliceLength_update]

theorem volume_setOf_ofReal_lt (L : ℝ≥0∞) :
    volume {s : ℝ | ENNReal.ofReal (2 * |s|) < L} = L := by
  rcases eq_or_ne L ⊤ with rfl | hL
  · rw [show {s : ℝ | ENNReal.ofReal (2 * |s|) < ⊤} = univ from
      eq_univ_of_forall fun s ↦ ENNReal.ofReal_lt_top]
    simp
  · have hset : {s : ℝ | ENNReal.ofReal (2 * |s|) < L} =
        Ioo (-(L.toReal / 2)) (L.toReal / 2) := by
      ext s
      simp only [mem_ofPred_eq, mem_Ioo]
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hL, ← abs_lt]
      constructor
      · intro h
        linarith
      · intro h
        linarith
    rw [hset, Real.volume_Ioo, show L.toReal / 2 - -(L.toReal / 2) = L.toReal by ring,
      ENNReal.ofReal_toReal hL]

theorem lintegral_indicator_update {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) (j : Fin n)
    (x : Fin n → ℝ) : ∫⁻ s, E.indicator 1 (update x j s) = sliceLength j E x := by
  rw [sliceLength, ← lintegral_indicator_one (measurable_update x hE)]
  rfl

theorem measurable_sliceLength (j : Fin n) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    Measurable (sliceLength j E) := by
  have : sliceLength j E =
      ∫⋯∫⁻_{j}, E.indicator 1 ∂(fun _ ↦ (volume : Measure ℝ)) := by
    rw [lmarginal_singleton]
    ext x
    exact (lintegral_indicator_update hE j x).symm
  rw [this]
  exact (measurable_one.indicator hE).lmarginal _

theorem measurableSet_steiner (j : Fin n) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    MeasurableSet (steiner j E) :=
  measurableSet_lt (by fun_prop) (measurable_sliceLength j hE)

/-- Steiner symmetrization preserves Lebesgue measure. -/
theorem volume_steiner (j : Fin n) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    volume (steiner j E) = volume E := by
  have key : ∀ F : Set (Fin n → ℝ), MeasurableSet F → volume F =
      (∫⋯∫⁻_(Finset.univ.erase j), (fun x ↦ ∫⁻ s, F.indicator 1 (update x j s))
        ∂(fun _ ↦ (volume : Measure ℝ))) 0 := by
    intro F hF
    rw [← lintegral_indicator_one hF, volume_pi, lintegral_eq_lmarginal_univ 0,
      lmarginal_erase' _ (measurable_one.indicator hF) (Finset.mem_univ j)]
  rw [key _ (measurableSet_steiner j hE), key _ hE]
  congr 2
  ext x
  rw [lintegral_indicator_update (measurableSet_steiner j hE),
    lintegral_indicator_update hE, sliceLength, update_preimage_steiner,
    volume_setOf_ofReal_lt]

/-- One-dimensional core of the diameter estimate. -/
theorem exists_mem_abs_sub_le {A A' : Set ℝ} {s s' : ℝ}
    (h : ENNReal.ofReal (2 * |s|) < volume A) (h' : ENNReal.ofReal (2 * |s'|) < volume A') :
    ∃ a ∈ A, ∃ b ∈ A', |s - s'| ≤ |a - b| := by
  have key : ∀ {A : Set ℝ} {s : ℝ}, ENNReal.ofReal (2 * |s|) < volume A →
      ∃ u ∈ A, ∃ l ∈ A, 2 * |s| < u - l := by
    intro A s h
    have h2 := h.trans_le (Real.volume_le_diam A)
    simp only [ediam, lt_iSup_iff] at h2
    obtain ⟨a1, ha1, a2, ha2, h3⟩ := h2
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff'] at h3
    rcases lt_abs.1 h3.1 with h4 | h4
    · exact ⟨a1, ha1, a2, ha2, h4⟩
    · exact ⟨a2, ha2, a1, ha1, by linarith⟩
  obtain ⟨u, hu, l, hl, hul⟩ := key h
  obtain ⟨u', hu', l', hl', hul'⟩ := key h'
  have hss : |s - s'| ≤ |s| + |s'| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self s, neg_abs_le s, le_abs_self s', neg_abs_le s']
  by_cases hc : |s - s'| ≤ u - l'
  · exact ⟨u, hu, l', hl', hc.trans (le_abs_self _)⟩
  · refine ⟨l, hl, u', hu', ?_⟩
    have hc' := not_le.1 hc
    rw [abs_sub_comm l u']
    have := le_abs_self (u' - l)
    linarith

/-- Steiner symmetrization does not increase the (squared) diameter. -/
theorem steiner_sumSq_le (j : Fin n) {E : Set (Fin n → ℝ)} {D : ℝ}
    (hD : ∀ p ∈ E, ∀ q ∈ E, ∑ i, (p i - q i) ^ 2 ≤ D) :
    ∀ p ∈ steiner j E, ∀ q ∈ steiner j E, ∑ i, (p i - q i) ^ 2 ≤ D := by
  intro p hp q hq
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mem_abs_sub_le hp hq
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (hD (update p j a) ha (update q j b) hb)
  by_cases hij : i = j
  · subst hij
    simp only [update_self]
    exact sq_le_sq.2 hab
  · simp [update_of_ne hij]

theorem isReflInv_steiner_self (j : Fin n) (E : Set (Fin n → ℝ)) :
    IsReflInv j (steiner j E) := by
  intro x
  simp only [steiner, mem_ofPred_eq, refl, sliceLength_update, update_self, abs_neg]

theorem isReflInv_steiner_of_ne {i j : Fin n} (hij : i ≠ j) {E : Set (Fin n → ℝ)}
    (hE : IsReflInv i E) : IsReflInv i (steiner j E) := by
  intro x
  have h1 : (refl i x) j = x j := update_of_ne hij.symm _ _
  have h2 : sliceLength j E (refl i x) = sliceLength j E x := by
    unfold sliceLength
    congr 1
    ext s
    simp only [mem_preimage]
    have : update (refl i x) j s = refl i (update x j s) := by
      show update (update x i (-x i)) j s = update (update x j s) i (-(update x j s i))
      rw [update_of_ne hij]
      exact update_comm hij _ _ _
    rw [this, hE]
  simp only [steiner, mem_ofPred_eq, h1, h2]

/-- Iterated Steiner symmetrization in the directions `0, 1, …, k - 1`. -/
def iter (E : Set (Fin n → ℝ)) : ℕ → Set (Fin n → ℝ)
  | 0 => E
  | k + 1 => if h : k < n then steiner ⟨k, h⟩ (iter E k) else iter E k

theorem iter_props {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) {D : ℝ}
    (hD : ∀ p ∈ E, ∀ q ∈ E, ∑ i, (p i - q i) ^ 2 ≤ D) (k : ℕ) :
    MeasurableSet (iter E k) ∧ volume (iter E k) = volume E ∧
      (∀ p ∈ iter E k, ∀ q ∈ iter E k, ∑ i, (p i - q i) ^ 2 ≤ D) ∧
      ∀ i : Fin n, (i : ℕ) < k → IsReflInv i (iter E k) := by
  induction k with
  | zero => exact ⟨hE, rfl, hD, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    by_cases hk : k < n
    · simp only [iter, hk, ↓reduceDIte]
      refine ⟨measurableSet_steiner _ h1, (volume_steiner _ h1).trans h2,
        steiner_sumSq_le _ h3, fun i hi ↦ ?_⟩
      by_cases hik : (i : ℕ) = k
      · have : i = ⟨k, hk⟩ := Fin.ext hik
        subst this
        exact isReflInv_steiner_self _ _
      · exact isReflInv_steiner_of_ne (fun h ↦ hik (by simp [h])) (h4 i (by omega))
    · simp only [iter, hk, ↓reduceDIte]
      exact ⟨h1, h2, h3, fun i hi ↦ h4 i (by have := i.isLt; omega)⟩

theorem neg_mem_of_forall_isReflInv {T : Set (Fin n → ℝ)} (hT : ∀ i, IsReflInv i T)
    {x : Fin n → ℝ} (hx : x ∈ T) : -x ∈ T := by
  classical
  have key : ∀ s : Finset (Fin n), (fun i ↦ if i ∈ s then -x i else x i) ∈ T := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | insert a s ha ih =>
      have : (fun i ↦ if i ∈ insert a s then -x i else x i) =
          refl a (fun i ↦ if i ∈ s then -x i else x i) := by
        ext i
        by_cases hia : i = a
        · subst hia
          simp [refl, ha]
        · simp [refl, hia]
      rw [this, hT]
      exact ih
  have : -x = fun i ↦ if i ∈ (Finset.univ : Finset (Fin n)) then -x i else x i := by
    ext i
    simp
  rw [this]
  exact key _

/-- **Isodiametric inequality on `Fin n → ℝ`**, Euclidean form: a measurable set whose points
are at Euclidean distance `≤ d` has measure at most that of the closed Euclidean ball of radius
`d / 2`. -/
theorem volume_le_of_sumSq_le {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) {d : ℝ}
    (hD : ∀ p ∈ E, ∀ q ∈ E, ∑ i, (p i - q i) ^ 2 ≤ d ^ 2) :
    volume E ≤ volume {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ (d / 2) ^ 2} := by
  obtain ⟨-, h2, h3, h4⟩ := iter_props hE hD n
  rw [← h2]
  refine measure_mono fun x hx ↦ ?_
  have := h3 x hx (-x) (neg_mem_of_forall_isReflInv (fun i ↦ h4 i i.isLt) hx)
  simp only [Pi.neg_apply, sub_neg_eq_add] at this
  have h5 : ∑ i, (x i + x i) ^ 2 = 4 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  show _ ≤ _
  have h6 : (d / 2) ^ 2 = d ^ 2 / 4 := by ring
  rw [h6]
  linarith

end Steiner

/-- `ω_n = π^{n/2} / Γ(n/2 + 1)` is Mathlib's normalizing constant `√πⁿ / Γ(n/2 + 1)` of the
volume of the Euclidean ball. -/
theorem unitBallVolume_natCast_eq (n : ℕ) :
    unitBallVolume n = √Real.pi ^ n / Real.Gamma (n / 2 + 1) := by
  unfold unitBallVolume
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  congr 1
  ring

/-- The volume of a closed Euclidean ball: `Lⁿ(B̄_r(x)) = ω_n rⁿ`. -/
theorem volume_closedBall_eq_unitBallVolume {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (closedBall x r) = ENNReal.ofReal r ^ n * ENNReal.ofReal (unitBallVolume n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [EuclideanSpace.volume_closedBall, unitBallVolume_natCast_eq]
  simp

/-- **Isodiametric inequality.** For every `E ⊆ ℝⁿ` (`n ≥ 1`), `Lⁿ(E) ≤ ω_n (diam E / 2)ⁿ`. -/
theorem volume_le_unitBallVolume_mul_ediam_div_two_pow {n : ℕ} (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    volume E ≤ ENNReal.ofReal (unitBallVolume n) * (ediam E / 2) ^ n := by
  rcases eq_or_ne (ediam E) ⊤ with h | h
  · have hω : ENNReal.ofReal (unitBallVolume n) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (unitBallVolume_pos (Nat.cast_nonneg n))).ne'
    rw [h, ENNReal.top_div_of_ne_top (by simp), ENNReal.top_pow hn.ne', ENNReal.mul_top hω]
    exact le_top
  set d := (ediam E).toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  set K := closure E
  have hK : MeasurableSet K := isClosed_closure.measurableSet
  have hKd : ediam K = ediam E := ediam_closure E
  set F : Set (Fin n → ℝ) := WithLp.toLp 2 ⁻¹' K
  have hP := PiLp.volume_preserving_toLp (Fin n)
  have hF : MeasurableSet F := hP.measurable hK
  have hvF : volume F = volume K := hP.measure_preimage hK.nullMeasurableSet
  have hDF : ∀ p ∈ F, ∀ q ∈ F, ∑ i, (p i - q i) ^ 2 ≤ d ^ 2 := by
    intro p hp q hq
    have h1 := EuclideanSpace.dist_sq_eq (WithLp.toLp 2 p) (WithLp.toLp 2 q)
    simp only [Real.dist_eq, sq_abs] at h1
    rw [← h1]
    have h2 : dist (WithLp.toLp 2 p) (WithLp.toLp 2 q) ≤ d := by
      have := dist_le_diam_of_mem' (s := K) (x := WithLp.toLp 2 p) (y := WithLp.toLp 2 q)
        (by rwa [hKd]) hp hq
      rwa [Metric.diam, hKd] at this
    exact pow_le_pow_left₀ dist_nonneg h2 2
  have hball : volume {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ (d / 2) ^ 2} =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (d / 2)) := by
    rw [← hP.measure_preimage measurableSet_closedBall.nullMeasurableSet,
      EuclideanSpace.closedBall_zero_eq _ (by positivity)]
    rfl
  calc volume E ≤ volume K := measure_mono subset_closure
    _ = volume F := hvF.symm
    _ ≤ volume {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ (d / 2) ^ 2} :=
      Steiner.volume_le_of_sumSq_le hF hDF
    _ = ENNReal.ofReal (d / 2) ^ n * ENNReal.ofReal (unitBallVolume n) := by
      rw [hball, volume_closedBall_eq_unitBallVolume hn]
    _ = ENNReal.ofReal (unitBallVolume n) * (ediam E / 2) ^ n := by
      rw [mul_comm, ENNReal.ofReal_div_of_pos two_pos, hd, ENNReal.ofReal_toReal h,
        ENNReal.ofReal_ofNat]

end RicciGeometry
