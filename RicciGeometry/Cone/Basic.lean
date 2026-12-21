module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The metric cone over a metric space (lecture notes, Definition 18.2)

Lecture notes, Definition 18.2, p. 119: "Let `(X, d)` be a metric space. Set
`C(X) := ([0, +∞) × X)/({0} × X)`. For `a = (t, x)` and `b = (s, y)` in `C(X)`, define
`d_C(a, b) := √(t² + s² − 2ts cos(d(x, y)))` if `d(x, y) ≤ π`, `t + s` if `d(x, y) > π`.
Then `(C(X), d_C)` is a metric space, called the *metric cone over `X`*." The figure names the class
of `{0} × X` the *tip* `o`. Page 120 writes the same distance as `√(t² + s² − 2ts cos(d(x, y) ∧ π))`
(the two forms agree since `cos π = −1`).

No hypothesis on `X` (no completeness, no `diam X ≤ π`, no length structure): the notes define the
cone over every metric space, and "is a metric space" is a claim, proved here
(`MetricCone.instMetricSpace`; triangle inequality by a planar development, as in
Burago–Burago–Ivanov, Prop. 3.6.13).

## Convention for `X = ∅`

For `X = ∅` the literal quotient `([0, ∞) × ∅)/({0} × ∅)` is empty and has no tip. We adjoin the tip
as an extra point that is identified with every `(0, x)`:
`MetricCone X := (Option ([0, ∞) × X))/∼` where `∼` collapses `none` and all `(0, x)` to a single
class (`MetricCone.Rel`). For `X ≠ ∅` this is literally the notes' quotient:
`mk_surjective` (every point is some `(t, x)`), `mk_eq_mk_iff` (`(t, x) = (s, y)` iff `t = s` and
(`t = 0` or `x = y`)), `tip_eq_mk` (the tip is the class of `{0} × X`). For `X = ∅` the cone is the
single point `tip` (`eq_tip_of_isEmpty`). The alternative reading (restrict the statements to
`n ≥ 1`) remains expressible on top of this type: statements may add `n ≥ 1` or
`[Nonempty Z]`, under which the type is the literal quotient by `mk_surjective`.

## Main declarations

* `MetricCone X`, `MetricCone.mk t x` (`t : ℝ≥0`), `MetricCone.tip`.
* `MetricCone.dist_mk_mk` — the p. 120 formula `√(t² + s² − 2ts cos(min (d x y) π))`;
  `MetricCone.dist_mk_mk_eq_ite` — the printed two-case formula of p. 119, verbatim.
* `MetricCone.instMetricSpace` — the claim "`(C(X), d_C)` is a metric space".
* API: `dist_tip_mk` (`d(o, (t, x)) = t`), `mem_ball_tip_iff`, `dist_mk_mk_same`
  (`d((t, x), (s, x)) = |t − s|`), `eq_of_dist_tip_add_dist_eq` (uniqueness of geodesics from the
  tip), `dilate` and `dist_dilate` (dilations multiply distances).
-/

@[expose] public section

noncomputable section

open Real Metric
open scoped NNReal

universe u

namespace RicciGeometry

/-! ### The cone distance function of three reals -/

/-- `coneDistFormula t s θ = √(t² + s² − 2ts cos θ)`. -/
def coneDistFormula (t s θ : ℝ) : ℝ := √(t ^ 2 + s ^ 2 - 2 * t * s * Real.cos θ)

/-- The planar point with polar coordinates `(t, a)`. -/
def conePlanar (t a : ℝ) : ℂ := ⟨t * Real.cos a, t * Real.sin a⟩

theorem dist_conePlanar (t s a b : ℝ) :
    dist (conePlanar t a) (conePlanar s b) = coneDistFormula t s (a - b) := by
  rw [Complex.dist_eq_re_im, coneDistFormula, Real.cos_sub]
  congr 1
  simp only [conePlanar]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  linear_combination t ^ 2 * h1 + s ^ 2 * h2

theorem coneDistFormula_nonneg (t s θ : ℝ) : 0 ≤ coneDistFormula t s θ := Real.sqrt_nonneg _

theorem coneDistFormula_arg_nonneg (t s θ : ℝ) : 0 ≤ t ^ 2 + s ^ 2 - 2 * t * s * Real.cos θ := by
  nlinarith [sq_nonneg (t - s * Real.cos θ), sq_nonneg (s * Real.sin θ), Real.sin_sq_add_cos_sq θ]

theorem coneDistFormula_comm (t s θ : ℝ) : coneDistFormula t s θ = coneDistFormula s t θ := by
  simp only [coneDistFormula]; ring_nf

theorem coneDistFormula_neg (t s θ : ℝ) : coneDistFormula t s (-θ) = coneDistFormula t s θ := by
  simp only [coneDistFormula, Real.cos_neg]

theorem coneDistFormula_zero_left {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : coneDistFormula 0 s θ = s := by
  simp only [coneDistFormula]
  rw [show (0 : ℝ) ^ 2 + s ^ 2 - 2 * 0 * s * Real.cos θ = s ^ 2 by ring, Real.sqrt_sq hs]

theorem coneDistFormula_zero_right {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : coneDistFormula t 0 θ = t := by
  rw [coneDistFormula_comm, coneDistFormula_zero_left ht]

theorem coneDistFormula_angle_zero {t s : ℝ} : coneDistFormula t s 0 = |t - s| := by
  simp only [coneDistFormula, Real.cos_zero]
  rw [show t ^ 2 + s ^ 2 - 2 * t * s * 1 = (t - s) ^ 2 by ring, Real.sqrt_sq_eq_abs]

theorem coneDistFormula_pi {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    coneDistFormula t s π = t + s := by
  simp only [coneDistFormula, Real.cos_pi]
  rw [show t ^ 2 + s ^ 2 - 2 * t * s * (-1) = (t + s) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Monotonicity in the angle on `[0, π]`. -/
theorem coneDistFormula_mono {t s θ θ' : ℝ} (hts : 0 ≤ t * s) (hθ : 0 ≤ θ) (hθθ' : θ ≤ θ')
    (hθ' : θ' ≤ π) : coneDistFormula t s θ ≤ coneDistFormula t s θ' := by
  apply Real.sqrt_le_sqrt
  have := Real.cos_le_cos_of_nonneg_of_le_pi hθ hθ' hθθ'
  nlinarith [mul_le_mul_of_nonneg_left this hts]

/-- Planar triangle inequality (any real angles). -/
theorem coneDistFormula_add_le (t s u α β : ℝ) :
    coneDistFormula t u (α + β) ≤ coneDistFormula t s α + coneDistFormula s u β := by
  have h := dist_triangle (conePlanar t 0) (conePlanar s α) (conePlanar u (α + β))
  rw [dist_conePlanar, dist_conePlanar, dist_conePlanar] at h
  simpa only [zero_sub, coneDistFormula_neg, show α - (α + β) = -β by ring] using h

theorem coneDistFormula_le_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθπ : θ ≤ π) : coneDistFormula t s θ ≤ t + s :=
  (coneDistFormula_mono (mul_nonneg ht hs) hθ hθπ le_rfl).trans (coneDistFormula_pi ht hs).le

theorem abs_sub_le_coneDistFormula {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθπ : θ ≤ π) : |t - s| ≤ coneDistFormula t s θ := by
  rw [← coneDistFormula_angle_zero]
  exact coneDistFormula_mono (mul_nonneg ht hs) le_rfl hθ hθπ

/-- Triangle inequality of the cone formula with truncated angles in `[0, π]`. -/
theorem coneDistFormula_triangle {t s u α β γ : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hαπ : α ≤ π) (hβπ : β ≤ π) (hγ : 0 ≤ γ) (hγπ : γ ≤ π)
    (hγαβ : γ ≤ α + β) :
    coneDistFormula t u γ ≤ coneDistFormula t s α + coneDistFormula s u β := by
  rcases le_or_gt (α + β) π with h | h
  · exact (coneDistFormula_mono (mul_nonneg ht hu) hγ hγαβ h).trans (coneDistFormula_add_le ..)
  · calc coneDistFormula t u γ ≤ coneDistFormula t u (α + (π - α)) := by
          rw [add_sub_cancel]; exact coneDistFormula_mono (mul_nonneg ht hu) hγ hγπ le_rfl
      _ ≤ coneDistFormula t s α + coneDistFormula s u (π - α) := coneDistFormula_add_le ..
      _ ≤ coneDistFormula t s α + coneDistFormula s u β := by
          gcongr
          exact coneDistFormula_mono (mul_nonneg hs hu) (by linarith) (by linarith) hβπ

theorem coneDistFormula_eq_zero {t s θ : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hθ : 0 ≤ θ)
    (hθπ : θ ≤ π) (h : coneDistFormula t s θ = 0) : t = s ∧ (t = 0 ∨ θ = 0) := by
  have h0 := abs_sub_le_coneDistFormula ht hs hθ hθπ
  rw [h] at h0
  have hts : t = s := sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  refine ⟨hts, ?_⟩
  subst hts
  rcases eq_or_lt_of_le ht with h1 | h1
  · exact Or.inl h1.symm
  right
  have h2 := (Real.sqrt_eq_zero (coneDistFormula_arg_nonneg t t θ)).1 h
  have hc : Real.cos θ = 1 := by
    have : 2 * t * t * (1 - Real.cos θ) = 0 := by linear_combination h2
    have ht2 : 2 * t * t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h1.ne') h1.ne'
    have := (mul_eq_zero.1 this).resolve_left ht2
    linarith
  exact Real.injOn_cos ⟨hθ, hθπ⟩ ⟨le_rfl, Real.pi_pos.le⟩ (by rw [hc, Real.cos_zero])

/-! ### The truncated angle -/

/-- The truncated angle `d(x, y) ∧ π`. -/
def coneAngle {X : Type u} [MetricSpace X] (x y : X) : ℝ := min (dist x y) π

theorem coneAngle_nonneg {X : Type u} [MetricSpace X] (x y : X) : 0 ≤ coneAngle x y :=
  le_min dist_nonneg Real.pi_pos.le

theorem coneAngle_le_pi {X : Type u} [MetricSpace X] (x y : X) : coneAngle x y ≤ π :=
  min_le_right _ _

theorem coneAngle_comm {X : Type u} [MetricSpace X] (x y : X) : coneAngle x y = coneAngle y x := by
  simp only [coneAngle, dist_comm]

theorem coneAngle_triangle {X : Type u} [MetricSpace X] (x y z : X) :
    coneAngle x z ≤ coneAngle x y + coneAngle y z := by
  have h0 := coneAngle_nonneg x y
  have h0' := coneAngle_nonneg y z
  have hπ := coneAngle_le_pi x z
  unfold coneAngle at *
  rcases le_total π (dist x y) with h1 | h1
  · rw [min_eq_right h1]; linarith
  rcases le_total π (dist y z) with h2 | h2
  · rw [min_eq_right h2]; linarith
  rw [min_eq_left h1, min_eq_left h2]
  exact (min_le_left _ _).trans (dist_triangle x y z)

theorem coneAngle_eq_zero {X : Type u} [MetricSpace X] {x y : X} (h : coneAngle x y = 0) :
    x = y := by
  simp only [coneAngle] at h
  rcases min_choice (dist x y) π with h' | h'
  · rw [h'] at h; exact dist_eq_zero.1 h
  · rw [h'] at h; exact absurd h Real.pi_pos.ne'

/-! ### The cone -/

namespace MetricCone

variable (X : Type u) [MetricSpace X]

/-- Representatives: `none` is the adjoined tip, `some (t, x)` the pair `(t, x) ∈ [0, ∞) × X`. -/
abbrev Raw : Type u := Option (ℝ≥0 × X)

variable {X}

/-- The radial coordinate of a representative (`0` for the adjoined tip). -/
def Raw.rad : Raw X → ℝ≥0
  | none => 0
  | some p => p.1

/-- The identification: equal, or both of radius `0` (the class `{0} × X` together with the
adjoined tip). -/
def Rel (a b : Raw X) : Prop := a = b ∨ (Raw.rad a = 0 ∧ Raw.rad b = 0)

omit [MetricSpace X] in
theorem rel_equivalence : Equivalence (Rel (X := X)) where
  refl a := Or.inl rfl
  symm := by
    rintro a b (h | h)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2, h.1⟩
  trans := by
    rintro a b c (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr ⟨h.1, h'.2⟩

variable (X) in
/-- The setoid of the identification `{0} × X ∼ tip`. -/
def setoid : Setoid (Raw X) := ⟨Rel, rel_equivalence⟩

end MetricCone

/-- **Metric cone over `X`** (lecture notes, Definition 18.2, p. 119):
`C(X) = ([0, ∞) × X)/({0} × X)`, with an adjoined tip identified with `{0} × X` so that every cone
has a tip (for `X ≠ ∅` this is the literal quotient, `mk_surjective`). -/
def MetricCone (X : Type u) [MetricSpace X] : Type u := Quotient (MetricCone.setoid X)

namespace MetricCone

variable {X : Type u} [MetricSpace X]

/-- The point `(t, x)` of `C(X)`, `t ∈ [0, ∞)`. -/
def mk (t : ℝ≥0) (x : X) : MetricCone X := Quotient.mk (setoid X) (some (t, x))

/-- The tip `o` of `C(X)` (the class of `{0} × X`). -/
def tip : MetricCone X := Quotient.mk (setoid X) none

theorem tip_eq_mk (x : X) : (tip : MetricCone X) = mk 0 x :=
  Quotient.sound (Or.inr ⟨rfl, rfl⟩)

theorem mk_zero (x : X) : mk 0 x = (tip : MetricCone X) := (tip_eq_mk x).symm

theorem mk_eq_mk_iff {t s : ℝ≥0} {x y : X} : mk t x = mk s y ↔ t = s ∧ (t = 0 ∨ x = y) := by
  constructor
  · intro h
    rcases Quotient.exact h with h | h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1, Or.inr h.2⟩
    · exact ⟨h.1.trans h.2.symm, Or.inl h.1⟩
  · rintro ⟨rfl, h | rfl⟩
    · subst h; rw [mk_zero, mk_zero]
    · rfl

/-- For `X ≠ ∅` every point of the cone is a pair `(t, x)`: the type is the literal quotient. -/
theorem mk_surjective [Nonempty X] : Function.Surjective (fun p : ℝ≥0 × X ↦ mk p.1 p.2) := by
  intro a
  induction a using Quotient.inductionOn with
  | h a =>
    rcases a with _ | p
    · exact ⟨(0, Classical.arbitrary X), (tip_eq_mk _).symm⟩
    · exact ⟨p, rfl⟩

/-- Every point is the tip or a pair `(t, x)`. -/
theorem eq_tip_or_exists_mk (a : MetricCone X) : a = tip ∨ ∃ t x, a = mk t x := by
  induction a using Quotient.inductionOn with
  | h a =>
    rcases a with _ | ⟨t, x⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, x, rfl⟩

/-- For `X = ∅` the cone is the single point `tip`. -/
theorem eq_tip_of_isEmpty [IsEmpty X] (a : MetricCone X) : a = tip := by
  rcases eq_tip_or_exists_mk a with h | ⟨_, x, _⟩
  · exact h
  · exact isEmptyElim x

/-! ### The distance -/

/-- Truncated angle of representatives (`0` when one of them is the adjoined tip, where it does not
matter since the radius is `0`). -/
def Raw.angle : Raw X → Raw X → ℝ
  | some p, some q => coneAngle p.2 q.2
  | _, _ => 0

theorem Raw.angle_nonneg (a b : Raw X) : 0 ≤ Raw.angle a b := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [Raw.angle, le_refl]
  exact coneAngle_nonneg _ _

theorem Raw.angle_le_pi (a b : Raw X) : Raw.angle a b ≤ π := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [Raw.angle, Real.pi_pos.le]
  exact coneAngle_le_pi _ _

/-- The cone distance of representatives. -/
def Raw.dist (a b : Raw X) : ℝ :=
  coneDistFormula (Raw.rad a : ℝ) (Raw.rad b) (Raw.angle a b)

theorem Raw.dist_of_rad_eq_zero_left {a : Raw X} (ha : Raw.rad a = 0) (b : Raw X) :
    Raw.dist a b = Raw.rad b := by
  rw [Raw.dist, ha, NNReal.coe_zero, coneDistFormula_zero_left (Raw.rad b).coe_nonneg]

theorem Raw.dist_comm (a b : Raw X) : Raw.dist a b = Raw.dist b a := by
  unfold Raw.dist
  rw [coneDistFormula_comm]
  congr 1
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [Raw.angle]
  exact coneAngle_comm _ _

theorem Raw.dist_congr_left {a a' : Raw X} (h : Rel a a') (b : Raw X) :
    Raw.dist a b = Raw.dist a' b := by
  rcases h with rfl | ⟨h, h'⟩
  · rfl
  · rw [Raw.dist_of_rad_eq_zero_left h, Raw.dist_of_rad_eq_zero_left h']

theorem Raw.dist_congr {a a' b b' : Raw X} (h : Rel a a') (h' : Rel b b') :
    Raw.dist a b = Raw.dist a' b' := by
  rw [Raw.dist_congr_left h, Raw.dist_comm, Raw.dist_congr_left h', Raw.dist_comm]

theorem Raw.dist_triangle (a b c : Raw X) : Raw.dist a c ≤ Raw.dist a b + Raw.dist b c := by
  have key : ∀ a b : Raw X, |(Raw.rad a : ℝ) - Raw.rad b| ≤ Raw.dist a b := fun a b ↦
    abs_sub_le_coneDistFormula (Raw.rad a).coe_nonneg (Raw.rad b).coe_nonneg (Raw.angle_nonneg a b)
      (Raw.angle_le_pi a b)
  have up : ∀ a b : Raw X, Raw.dist a b ≤ Raw.rad a + Raw.rad b := fun a b ↦
    coneDistFormula_le_add (Raw.rad a).coe_nonneg (Raw.rad b).coe_nonneg (Raw.angle_nonneg a b)
      (Raw.angle_le_pi a b)
  have e2 : ∀ a : Raw X, Raw.dist none a = Raw.rad a := fun a ↦
    Raw.dist_of_rad_eq_zero_left rfl a
  have e1 : ∀ a : Raw X, Raw.dist a none = Raw.rad a := fun a ↦ by
    rw [Raw.dist_comm]; exact e2 a
  rcases b with _ | ⟨s, y⟩
  · rw [e1, e2]; exact up a c
  rcases a with _ | ⟨t, x⟩
  · rw [e2, e2]; linarith [(abs_le.1 (key (some (s, y)) c)).1]
  rcases c with _ | ⟨u, z⟩
  · rw [e1, e1]; linarith [(abs_le.1 (key (some (t, x)) (some (s, y)))).2]
  exact coneDistFormula_triangle t.coe_nonneg s.coe_nonneg u.coe_nonneg (coneAngle_le_pi x y)
    (coneAngle_le_pi y z) (coneAngle_nonneg x z) (coneAngle_le_pi x z) (coneAngle_triangle x y z)

theorem Raw.rel_of_dist_eq_zero {a b : Raw X} (h : Raw.dist a b = 0) : Rel a b := by
  obtain ⟨h1, h2⟩ := coneDistFormula_eq_zero (Raw.rad a).coe_nonneg (Raw.rad b).coe_nonneg
    (Raw.angle_nonneg a b)
    (Raw.angle_le_pi a b) h
  have h1' : Raw.rad a = Raw.rad b := NNReal.eq h1
  rcases h2 with h2 | h2
  · have h2' : Raw.rad a = 0 := by exact_mod_cast h2
    exact Or.inr ⟨h2', h1' ▸ h2'⟩
  · rcases a with _ | ⟨t, x⟩ <;> rcases b with _ | ⟨s, y⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, h1'.symm⟩
    · exact Or.inr ⟨h1', rfl⟩
    · have : x = y := coneAngle_eq_zero h2
      subst this
      simp only [Raw.rad] at h1'
      subst h1'
      exact Or.inl rfl

/-- The cone distance `d_C` on `C(X)`. -/
def dist' : MetricCone X → MetricCone X → ℝ :=
  Quotient.lift₂ Raw.dist fun _ _ _ _ h h' ↦ Raw.dist_congr h h'

/-- **Definition 18.2, "`(C(X), d_C)` is a metric space"** (proved). -/
instance instMetricSpace : MetricSpace (MetricCone X) where
  dist := dist'
  dist_self a := by
    induction a using Quotient.inductionOn with
    | h a =>
      show Raw.dist a a = 0
      rcases a with _ | ⟨t, x⟩
      · exact Raw.dist_of_rad_eq_zero_left rfl _
      · simp only [Raw.dist, Raw.angle, Raw.rad, coneAngle, dist_self, min_eq_left Real.pi_pos.le,
          coneDistFormula_angle_zero, sub_self, abs_zero]
  dist_comm a b := by
    induction a using Quotient.inductionOn with
    | h a => induction b using Quotient.inductionOn with
      | h b => exact Raw.dist_comm a b
  dist_triangle a b c := by
    induction a using Quotient.inductionOn with
    | h a => induction b using Quotient.inductionOn with
      | h b => induction c using Quotient.inductionOn with
        | h c => exact Raw.dist_triangle a b c
  eq_of_dist_eq_zero := by
    intro a b
    induction a using Quotient.inductionOn with
    | h a => induction b using Quotient.inductionOn with
      | h b => exact fun h ↦ Quotient.sound (Raw.rel_of_dist_eq_zero h)

/-- The distance formula of p. 120: `d_C((t, x), (s, y)) = √(t² + s² − 2ts cos(d(x, y) ∧ π))`. -/
theorem dist_mk_mk (t s : ℝ≥0) (x y : X) :
    dist (mk t x) (mk s y) =
      √((t : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * t * s * Real.cos (min (dist x y) π)) := rfl

/-- **The printed two-case formula of Definition 18.2** (p. 119), verbatim. -/
theorem dist_mk_mk_eq_ite (t s : ℝ≥0) (x y : X) :
    dist (mk t x) (mk s y) =
      if dist x y ≤ π then √((t : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * t * s * Real.cos (dist x y))
      else (t : ℝ) + s := by
  rw [dist_mk_mk]
  split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_lt (not_le.1 h))]
    exact coneDistFormula_pi t.coe_nonneg s.coe_nonneg

/-- The distance from the tip: `d(o, (t, x)) = t`. -/
@[simp] theorem dist_tip_mk (t : ℝ≥0) (x : X) : dist (tip : MetricCone X) (mk t x) = t :=
  Raw.dist_of_rad_eq_zero_left rfl _

@[simp] theorem dist_mk_tip (t : ℝ≥0) (x : X) : dist (mk t x) (tip : MetricCone X) = t := by
  rw [dist_comm, dist_tip_mk]

/-- Balls at the tip: `(t, x) ∈ B_r(o) ↔ t < r`. -/
theorem mem_ball_tip_iff {t : ℝ≥0} {x : X} {r : ℝ} :
    mk t x ∈ ball (tip : MetricCone X) r ↔ t < r := by
  rw [mem_ball, dist_comm, dist_tip_mk]

/-- Radial segments are isometric: `d((t, x), (s, x)) = |t − s|`. -/
theorem dist_mk_mk_same (t s : ℝ≥0) (x : X) : dist (mk t x) (mk s x) = |(t : ℝ) - s| := by
  show coneDistFormula _ _ (coneAngle x x) = _
  simp only [coneAngle, dist_self, min_eq_left Real.pi_pos.le, coneDistFormula_angle_zero]
  rfl

/-- **Uniqueness of geodesics from the tip**: if `(t, x)` with `t > 0` lies on a shortest path from
`o` to `(s, y)`, i.e. `d(o, (t, x)) + d((t, x), (s, y)) = d(o, (s, y))`, then `x = y`. -/
theorem eq_of_dist_tip_add_dist_eq {t s : ℝ≥0} {x y : X} (ht : 0 < t)
    (h : dist (tip : MetricCone X) (mk t x) + dist (mk t x) (mk s y) = dist tip (mk s y)) :
    x = y := by
  rw [dist_tip_mk, dist_tip_mk] at h
  have hD : dist (mk t x) (mk s y) = (s : ℝ) - t := by linarith
  have hst : (t : ℝ) ≤ s := by linarith [dist_nonneg (x := mk t x) (y := mk s y)]
  have ht' : (0 : ℝ) < t := ht
  rw [dist_mk_mk] at hD
  have harg := coneDistFormula_arg_nonneg (t : ℝ) s (min (dist x y) π)
  have hsq : (√((t : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * t * s * Real.cos (min (dist x y) π))) ^ 2 =
      ((s : ℝ) - t) ^ 2 := by rw [hD]
  rw [Real.sq_sqrt harg] at hsq
  have hc : Real.cos (min (dist x y) π) = 1 := by
    have : 2 * (t : ℝ) * s * (1 - Real.cos (min (dist x y) π)) = 0 := by linear_combination hsq
    have hs' : (0 : ℝ) < s := by linarith
    have hne : 2 * (t : ℝ) * s ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ht'.ne') hs'.ne'
    have := (mul_eq_zero.1 this).resolve_left hne
    linarith
  apply coneAngle_eq_zero
  exact Real.injOn_cos ⟨coneAngle_nonneg x y, coneAngle_le_pi x y⟩
    ⟨le_rfl, Real.pi_pos.le⟩ (by rw [Real.cos_zero]; exact hc)

/-! ### Dilations -/

/-- The raw dilation `(t, x) ↦ (λt, x)`. -/
def Raw.dilate (c : ℝ≥0) : Raw X → Raw X
  | none => none
  | some p => some (c * p.1, p.2)

omit [MetricSpace X] in
theorem Raw.rad_dilate (c : ℝ≥0) (a : Raw X) : Raw.rad (Raw.dilate c a) = c * Raw.rad a := by
  rcases a with _ | a <;> simp [Raw.dilate, Raw.rad]

theorem Raw.angle_dilate (c : ℝ≥0) (a b : Raw X) :
    Raw.angle (Raw.dilate c a) (Raw.dilate c b) = Raw.angle a b := by
  rcases a with _ | a <;> rcases b with _ | b <;> rfl

/-- The dilation `(t, x) ↦ (λt, x)` of `C(X)`, `λ ≥ 0`. -/
def dilate (c : ℝ≥0) : MetricCone X → MetricCone X :=
  Quotient.map (Raw.dilate c) fun a b h ↦ by
    rcases h with rfl | ⟨h, h'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by rw [Raw.rad_dilate, h, mul_zero], by rw [Raw.rad_dilate, h', mul_zero]⟩

@[simp] theorem dilate_mk (c t : ℝ≥0) (x : X) : dilate c (mk t x) = mk (c * t) x := rfl

@[simp] theorem dilate_tip (c : ℝ≥0) : dilate c (tip : MetricCone X) = tip := rfl

/-- Dilations multiply distances: `d_C(λa, λb) = λ d_C(a, b)`. -/
theorem dist_dilate (c : ℝ≥0) (a b : MetricCone X) :
    dist (dilate c a) (dilate c b) = c * dist a b := by
  induction a using Quotient.inductionOn with
  | h a => induction b using Quotient.inductionOn with
    | h b =>
      show Raw.dist (Raw.dilate c a) (Raw.dilate c b) = c * Raw.dist a b
      simp only [Raw.dist, Raw.rad_dilate, Raw.angle_dilate, coneDistFormula, NNReal.coe_mul]
      rw [show ((c : ℝ) * Raw.rad a) ^ 2 + ((c : ℝ) * Raw.rad b) ^ 2 -
          2 * (c * Raw.rad a) * (c * Raw.rad b) * Real.cos (Raw.angle a b) =
          (c : ℝ) ^ 2 * ((Raw.rad a : ℝ) ^ 2 + (Raw.rad b : ℝ) ^ 2 -
          2 * Raw.rad a * Raw.rad b * Real.cos (Raw.angle a b)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c.coe_nonneg]

end MetricCone

end RicciGeometry
