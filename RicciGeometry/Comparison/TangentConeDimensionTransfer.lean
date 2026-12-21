module

public import RicciGeometry.Cone.TangentCone

/-!
# Transfer of separated sets and covers from a blow-up limit to `X`

Let `(X, r_j⁻¹ d, x) → (C, o)` weakly (`PointedGHCloseConverges`).  For fixed parameters and `j`
large:

* `eventually_exists_separated` — a `4ε`-separated finite set of `C` inside `B̄_R(o)` yields a finite
  set of `X` inside `B̄_{(R+1) r_j}(x)` of at least the same cardinality, `2 ε r_j`-separated;
* `eventually_exists_cover` — a finite `ε₁`-cover of `B̄_{R+1}(o)` yields a finite
  `3 ε₁ r_j`-cover of `B̄_{R r_j}(x)` of at most the same cardinality.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

universe v w

namespace RicciGeometry

variable {X : Type w} [MetricSpace X] {C : Type v} [MetricSpace C] {o : C} {x : X} {r : ℕ → ℝ}

theorem dist_ofRescaled {r : ℝ} (hr : 0 < r) (a b : Rescaled r X) :
    dist (ofRescaled a : X) (ofRescaled b) = r * dist a b := by
  rw [dist_rescaled hr]; field_simp

/-- Separated sets of the limit transfer to `X` at scale `r_j`. -/
theorem eventually_exists_separated (hr : ∀ j, 0 < r j)
    (h : PointedGHCloseConverges (X := fun j ↦ Rescaled (r j) X) (fun j ↦ toRescaled (r j) x) o)
    {R ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (P : Finset C) (hP : ↑P ⊆ closedBall o R)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4 * ε < dist p q) :
    ∀ᶠ j in atTop, ∃ F : Finset X, ↑F ⊆ closedBall x ((R + 1) * r j) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * ε * r j < dist a b) ∧ P.card ≤ F.card := by
  classical
  filter_upwards [h.eventually_isCloseApprox (R + 1) (η := ε / 2) (by positivity)] with j hj
  obtain ⟨f, h1, h2, h3⟩ := hj
  have hrj := hr j
  have hmem : ∀ p ∈ P, ∃ a' ∈ closedBall (toRescaled (r j) x) (R + 1), dist (f a') p ≤ ε / 2 :=
    fun p hp ↦ h3 p (by
      have := mem_closedBall.1 (hP hp)
      rw [mem_closedBall]; linarith)
  have : Nonempty (Rescaled (r j) X) := ⟨toRescaled (r j) x⟩
  choose! g hg1 hg2 using hmem
  have hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ε * r j < dist (ofRescaled (g p) : X) (ofRescaled (g q)) := by
    intro p hp q hq hpq
    have e1 := h2.dist_map_le (hg1 p hp) (hg1 q hq)
    have e2 := hsep p hp q hq hpq
    have e3 := dist_triangle4 p (f (g p)) (f (g q)) q
    have e4 := hg2 p hp
    have e5 := hg2 q hq
    rw [dist_comm p] at e3
    have : 2 * ε < dist (g p) (g q) := by linarith [dist_comm (f (g q)) q, dist_comm p (f (g p)), dist_comm p q]
    rw [dist_ofRescaled hrj]
    nlinarith
  have hinj : Set.InjOn (fun p ↦ (ofRescaled (g p) : X)) ↑P := fun p hp q hq hpq ↦ by
    by_contra hne
    have := hd p hp q hq hne
    simp only at hpq
    rw [hpq, dist_self] at this
    nlinarith
  refine ⟨P.image fun p ↦ (ofRescaled (g p) : X), ?_, ?_, (Finset.card_image_of_injOn hinj).ge⟩
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have := mem_closedBall.1 (hg1 p hp)
    have e : dist x (ofRescaled (g p) : X) = r j * dist (toRescaled (r j) x) (g p) := by
      rw [← dist_ofRescaled hrj]; rfl
    rw [mem_closedBall, dist_comm, e]
    rw [dist_comm] at this
    nlinarith
  · intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    exact hd p hp q hq (fun e ↦ hab (by rw [e]))

/-- Covers of the limit transfer to covers of `X` at scale `r_j` of no larger cardinality. -/
theorem eventually_exists_cover (hr : ∀ j, 0 < r j)
    (h : PointedGHCloseConverges (X := fun j ↦ Rescaled (r j) X) (fun j ↦ toRescaled (r j) x) o)
    {R ε₁ : ℝ} (hR : 0 ≤ R) (hε₁ : 0 < ε₁) (S : Finset C)
    (hcov : closedBall o (R + 1) ⊆ ⋃ s ∈ S, closedBall s ε₁) :
    ∀ᶠ j in atTop, ∃ S' : Finset X, closedBall x (R * r j) ⊆ ⋃ y ∈ S', closedBall y (3 * ε₁ * r j) ∧
      S'.card ≤ S.card := by
  classical
  have hη : 0 < min ε₁ (1 / 2) := lt_min hε₁ (by norm_num)
  filter_upwards [h.eventually_isCloseApprox R hη] with j hj
  obtain ⟨f, h1, h2, -⟩ := hj
  have hrj := hr j
  set η := min ε₁ (1 / 2) with hηdef
  have hη1 : η ≤ ε₁ := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hball : ∀ z : X, z ∈ closedBall x (R * r j) → toRescaled (r j) z ∈
      closedBall (toRescaled (r j) x) R := fun z hz ↦ by
    rw [mem_closedBall, dist_toRescaled hrj, ← div_eq_inv_mul, div_le_iff₀ hrj]
    exact mem_closedBall.1 hz
  let c : C → X := fun s ↦
    if hs : ∃ z : Rescaled (r j) X, z ∈ closedBall (toRescaled (r j) x) R ∧ dist (f z) s ≤ ε₁
    then ofRescaled hs.choose else x
  refine ⟨S.image c, fun z hz ↦ ?_, Finset.card_image_le⟩
  have hz' := hball z hz
  have hfz : dist (f (toRescaled (r j) z)) o ≤ R + 1 := by
    have e1 := h2.dist_map_le hz' (mem_closedBall_self hR)
    have e2 := mem_closedBall.1 hz'
    have := dist_triangle (f (toRescaled (r j) z)) (f (toRescaled (r j) x)) o
    linarith
  obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hcov (mem_closedBall.2 hfz))
  have hex : ∃ z : Rescaled (r j) X, z ∈ closedBall (toRescaled (r j) x) R ∧ dist (f z) s ≤ ε₁ :=
    ⟨_, hz', mem_closedBall.1 hzs⟩
  refine mem_iUnion₂.2 ⟨c s, Finset.mem_image_of_mem c hs, ?_⟩
  simp only [c, hex, ↓reduceDIte]
  obtain ⟨hw1, hw2⟩ := hex.choose_spec
  have e1 := h2.dist_le hz' hw1
  have e2 := dist_triangle (f (toRescaled (r j) z)) s (f hex.choose)
  rw [dist_comm s] at e2
  have : dist (toRescaled (r j) z) hex.choose ≤ 3 * ε₁ := by
    linarith [mem_closedBall.1 hzs]
  have e : dist z (ofRescaled hex.choose : X) = r j * dist (toRescaled (r j) z) hex.choose := by
    rw [← dist_ofRescaled hrj]; rfl
  rw [mem_closedBall, e]
  nlinarith

end RicciGeometry
