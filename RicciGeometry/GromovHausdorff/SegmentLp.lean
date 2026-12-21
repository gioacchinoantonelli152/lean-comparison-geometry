module

public import RicciGeometry.GromovHausdorff.ProductLine

/-!
# Geodesic segments in `ℓ²` products

`exists_const_speed_of_isSegment`: a unit-speed geodesic segment `γ : [a, b] → V × W` in the `ℓ²`
product has components of constant speed: there is `c ∈ [0, 1]` with
`d(γ s .2, γ t .2) = c |s - t|` and `d(γ s .1, γ t .1) = √(1 - c²) |s - t|`.
This is the segment version of `exists_isLine_snd`, using `l2_triple`.
-/

@[expose] public section

noncomputable section

open Set Metric

universe u v

namespace RicciGeometry

variable {V : Type u} {W : Type v} [PseudoMetricSpace V] [MetricSpace W]
  {γ : ℝ → WithLp 2 (V × W)} {a b : ℝ}

section Seg

variable (hγ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) = |s - t|)
include hγ

private theorem seg_sq {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) :
    dist (γ p).fst (γ q).fst ^ 2 + dist (γ p).snd (γ q).snd ^ 2 = (p - q) ^ 2 := by
  rw [← withLp_dist_sq, hγ p hp q hq, sq_abs]

private theorem seg_triple {s t r : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hr : r ∈ Icc a b)
    (hst : s < t) (htr : t < r) :
    dist (γ s).snd (γ t).snd * (r - t) = dist (γ t).snd (γ r).snd * (t - s) ∧
      dist (γ s).snd (γ r).snd = dist (γ s).snd (γ t).snd + dist (γ t).snd (γ r).snd := by
  have h1 := seg_sq hγ hs ht
  have h2 := seg_sq hγ ht hr
  have h3 := seg_sq hγ hs hr
  have := l2_triple (x₁ := dist (γ s).fst (γ t).fst) (y₁ := dist (γ s).snd (γ t).snd)
    (x₂ := dist (γ t).fst (γ r).fst) (y₂ := dist (γ t).snd (γ r).snd)
    (a := dist (γ s).fst (γ r).fst) (f := dist (γ s).snd (γ r).snd) (l₁ := t - s) (l₂ := r - t)
    dist_nonneg dist_nonneg dist_nonneg dist_nonneg (by linarith)
    (by linarith) (by rw [h1]; ring) (by rw [h2]; ring) (by rw [h3]; ring)
    (dist_triangle _ _ _) (dist_triangle _ _ _)
  exact ⟨by linarith [this.2], this.1⟩

private theorem seg_sub {p q : ℝ} (hab : a < b) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b)
    (hpq : p < q) :
    dist (γ p).snd (γ q).snd * (b - a) = dist (γ a).snd (γ b).snd * (q - p) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have R1 : dist (γ p).snd (γ q).snd * (b - p) = dist (γ p).snd (γ b).snd * (q - p) := by
    rcases hq.2.eq_or_lt with h | h
    · subst h; ring
    · obtain ⟨x, y⟩ := seg_triple hγ hp hq hb hpq h
      rw [y]; linear_combination x
  have R2 : dist (γ p).snd (γ b).snd * (b - a) = dist (γ a).snd (γ b).snd * (b - p) := by
    rcases hp.1.eq_or_lt with h | h
    · subst h; ring
    · obtain ⟨x, y⟩ := seg_triple hγ ha hp hb h (hpq.trans_le hq.2)
      rw [y]; linear_combination (-1 : ℝ) * x
  have hMp : 0 < b - p := by linarith [hq.2]
  refine mul_right_cancel₀ hMp.ne' ?_
  linear_combination (b - a) * R1 + (q - p) * R2

/-- **E2 (`ℓ²` geodesic segments).** A unit-speed geodesic segment in `WithLp 2 (V × W)` has
constant-speed components: there is `c ∈ [0, 1]` with `d(γ s .2, γ t .2) = c |s - t|` and
`d(γ s .1, γ t .1) = √(1 - c²) |s - t|` for `s, t ∈ [a, b]`. -/
theorem exists_const_speed_of_isSegment (hab : a < b) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (γ s).snd (γ t).snd = c * |s - t| ∧
        dist (γ s).fst (γ t).fst = √(1 - c ^ 2) * |s - t| := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hba : 0 < b - a := by linarith
  set c := dist (γ a).snd (γ b).snd / (b - a) with hc
  have hc0 : 0 ≤ c := div_nonneg dist_nonneg hba.le
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hba]
    have := seg_sq hγ ha hb
    nlinarith [sq_nonneg (dist (γ a).fst (γ b).fst), abs_nonneg (a - b),
      dist_nonneg (x := (γ a).snd) (y := (γ b).snd)]
  have key : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p < q →
      dist (γ p).snd (γ q).snd = c * |p - q| := by
    intro p hp q hq hpq
    have := seg_sub hγ hab hp hq hpq
    rw [abs_of_neg (by linarith), hc]
    field_simp
    linarith
  refine ⟨c, hc0, hc1, fun s hs t ht ↦ ?_⟩
  have hsnd : dist (γ s).snd (γ t).snd = c * |s - t| := by
    rcases lt_trichotomy s t with h | h | h
    · exact key s hs t ht h
    · subst h; simp
    · rw [dist_comm, key t ht s hs h, abs_sub_comm]
  refine ⟨hsnd, ?_⟩
  have h2 := seg_sq hγ hs ht
  rw [hsnd] at h2
  have : dist (γ s).fst (γ t).fst ^ 2 = (√(1 - c ^ 2) * |s - t|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith), sq_abs]
    rw [mul_pow, sq_abs] at h2
    nlinarith
  exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 this

end Seg

end RicciGeometry
